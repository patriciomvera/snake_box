import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16510632114) (lf 286739) (lf 286739)) (lf 96218878664867) (lf 15235375299) (lf 14967070927)) (node (node (lf 99516339658901) (lf 3178773) (lf 99516339658901) (lf 99516339658901)) (lf 11216124835161333661736) (lf 128107668971721) (lf 1062977070778040516)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 14966972619) (lf 495455339820105802)) (node (node (lf 55528357437477) (lf 125357211287616) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808193998979228) (lf 1777865) (lf 69826438324327))) (node (node (node (lf 368669) (lf 1153060608667254972) (lf 368669) (lf 368669)) (lf 7315234859) (lf 125907571876035) (lf 17248788697)) (node (node (lf 3246879176145877778452) (lf 3309863) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3557187619) (lf 129206509478091) (lf 131407143526599)) (node (node (lf 4228112407) (lf 138548666662936) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 14027432137) (lf 68727060930667)) (node (node (lf 810742502202319010) (lf 128657088397396) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551866543) (lf 122610379350219) (lf 140203907735727))) (node (node (node (lf 1204243) (lf 141304359002353) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 1468216364308684866) (lf 7181492323)) (node (node (lf 7969822190145161576584) (lf 3277119) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286629) (lf 5436448837) (lf 7047274537)) (node (node (lf 35736342732825) (lf 105565196386356) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860077) (lf 414379549934633028) (lf 110016824881924623630434348)) (node (node (lf 126455112851618) (lf 131957099724906) (lf 126455112851618) (lf 126455112851618)) (lf 106115691421873) (lf 12839352759550854397980) (lf 62129856716849))) (node (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 44535120453701) (lf 59930162520101)) (node (node (lf 120409073868947) (lf 3342667) (lf 120409073868947) (lf 120409073868947)) (lf 846776247694688404) (lf 8707854109071898132676) (lf 132506789404841)) (node (node (lf 6644080675) (lf 1917034) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 14966907031) (lf 139104127590573)) (node (lf 128104447402121) (lf 9445602264933327044768) (lf 139103053717709) (lf 141303419314385)))) (node (node (node (node (lf 1335443) (lf 2072701) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 810733705035423890) (lf 3162395) (lf 810733705035423890) (lf 810733705035423890)) (lf 106114751783081) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (lf 105565532782744) (lf 16040845519) (lf 495454789460115498)) (node (node (lf 10773348923201055662114) (lf 138551351017536) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823350956091) (lf 14564368537) (lf 69826438324271))) (node (node (node (lf 1417373) (lf 8523726910) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 117111747322053) (lf 17248788641)) (node (node (lf 88520954929301) (lf 3244331) (lf 88520954929301) (lf 88520954929301)) (lf 11289668610479358230546) (lf 120410416439491) (lf 8781695141208057757862)) (node (node (lf 10805829783) (lf 102265856147496) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 1080978823360118984) (lf 59930565189709)) (node (node (lf 1026919682631073957) (lf 125358956118106) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019871287689374) (lf 122060556427418) (lf 140203773485263))) (node (node (node (lf 5570207763) (lf 141304358904001) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 113812943986883) (lf 7181459491)) (node (node (lf 50031738740763) (lf 3195205) (lf 50031738740763) (lf 50031738740763)) (lf 270246767524986900) (lf 7315497029) (lf 62129454227497)) (node (node (lf 106113677910169) (lf 126455917625396) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 414379549934518292) (lf 132507057873069)) (node (node (lf 26940786663461) (lf 139654083887216) (lf 26940786663461) (lf 26940786663461)) (lf 106115691323553) (lf 16980353243) (lf 508966138500743216))) (node (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 3837319128084159971396) (lf 486445941139456036)) (node (node (lf 981886983952621714) (lf 3277139) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953542169) (lf 7449747535) (lf 128108474212521)) (node (node (lf 11208532131) (lf 105565599039546) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 135254830153878) (lf 9298240007368015970476)) (node (lf 128105521160357) (lf 5033730115) (lf 69825364451407) (lf 9445818464107210014896)))) (node (node (node (node (lf 1122313) (lf 8389361724) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 55530505183301) (lf 17248805085)) (node (node (lf 87421443301523) (lf 3211553) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 1663051) (lf 468430992672604198)) (node (node (lf 14832607389) (lf 102264782405656) (lf 14832607389) (lf 14832607389)) (lf 34638576115755) (lf 62127843418185) (lf 129207851638955)) (node (node (lf 125905424130211) (lf 126457259802696) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 52233044189259) (lf 132507192090855))) (node (node (node (lf 385055) (lf 141304358756543) (lf 385055) (lf 385055)) (lf 11611234469) (lf 954875284611965122) (lf 1153043565163184288)) (node (node (lf 88520954912905) (lf 3211569) (lf 88520954912905) (lf 88520954912905)) (lf 12550824099) (lf 981897982156300482) (lf 1908841)) (node (node (lf 12819095707) (lf 125355600674856) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 6107586627) (lf 68727060930661)) (node (node (lf 56628003266595) (lf 128658162139236) (lf 56628003266595) (lf 56628003266595)) (lf 1581121) (lf 1810525) (lf 9372026984762366017742))) (node (node (node (lf 10134659219) (lf 17249050817) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 127007486189767) (lf 15369789603)) (node (node (lf 102815008792731) (lf 3211591) (lf 102815008792731) (lf 102815008792731)) (lf 103915996995749) (lf 14832738507) (lf 7584161865)) (node (node (lf 10805813401) (lf 139650057355316) (lf 10805813401) (lf 10805813401)) (lf 68723570810909) (lf 121510330671253) (lf 139104127639757)) (node (lf 3837174995301750325256) (lf 106115557105825) (lf 121510733455517) (lf 132507192074449))) (node (node (node (lf 10182981046451145187346) (lf 3293453) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62126769446959) (lf 114912455614661) (lf 128108474425541)) (node (node (lf 6241361947) (lf 3277151) (lf 6241361947) (lf 6241361947)) (lf 3825639449) (lf 6375989319) (lf 1049465172316979368)) (node (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 1777753) (lf 62129856929895)) (node (lf 8560081976655523119240) (lf 5570617411) (lf 14967070927) (lf 9445818463007429755056)))) (node (node (node (node (lf 110512261243017) (lf 140754468831420) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 11953940561512800755778) (lf 17248805073)) (node (node (lf 86871620378770) (lf 3227941) (lf 86871620378770) (lf 86871620378770)) (lf 1080961229026328744) (lf 12175328513094859710530) (lf 135805726957799)) (node (node (lf 4228128799) (lf 125354526933016) (lf 4228128799) (lf 4228128799)) (lf 270248416591036442) (lf 14027448525) (lf 1062978719843958954)) (node (node (lf 99517413531813) (lf 139651399532616) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 423388948615282762) (lf 140203907735783))) (node (node (node (lf 1433759) (lf 1153061708850118846) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 1026937276964864197) (lf 6913040483)) (node (node (lf 6789122479188201341064) (lf 3277117) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286643) (lf 1679437) (lf 57731273498665)) (node (node (lf 14966841503) (lf 138549740404776) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 51132995625029) (lf 68727060930605)) (node (node (lf 127004935774371) (lf 128658296356966) (lf 127004935774371) (lf 127004935774371)) (lf 292768064666533920) (lf 68725718605901) (lf 9372026984762097385646))) (node (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 15503777987) (lf 15772442819)) (node (node (lf 120409073885339) (lf 3162443) (lf 120409073885339) (lf 120409073885339)) (lf 103915996881045) (lf 15906513101) (lf 132506789404901)) (node (node (lf 1335331) (lf 1736788) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 118761551593620) (lf 132507057823917)) (node (lf 128104447402149) (lf 7121298999747529801888) (lf 16980353237) (lf 132507191877809))) (node (node (node (lf 117108257235091) (lf 3244303) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446953) (lf 128107668906183) (lf 130307766132933)) (node (node (lf 4093878293) (lf 3244397) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 14027448519) (lf 61030211084363)) (node (node (lf 29139809902627) (lf 139650460008506) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697964) (lf 5973286937) (lf 62129856897103)) (node (lf 1400875) (lf 13624713411) (lf 2089183) (lf 6577340466))))) (node (node (node (node (node (lf 548883) (lf 17114783975) (lf 548883) (lf 548883)) (lf 102816082665643) (lf 1017924579749298371) (lf 17114587355)) (node (node (lf 117108525703317) (lf 3195157) (lf 117108525703317) (lf 117108525703317)) (lf 97318524526761) (lf 128107132035209) (lf 1062977070778040484)) (node (node (lf 12684861595) (lf 3309935) (lf 12684861595) (lf 12684861595)) (lf 105565532881064) (lf 16040714443) (lf 495455339820105770)) (node (node (lf 55528894308389) (lf 126456722931776) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 1777817) (lf 61030076833871))) (node (node (node (lf 630813) (lf 2089087) (lf 630813) (lf 630813)) (lf 3288703013) (lf 117111747289283) (lf 14832836769)) (node (node (lf 3246879172297385738248) (lf 3326247) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3557187603) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 6375596055) (lf 139648178307096) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 132505178579145) (lf 62129722712141)) (node (node (lf 1026915284316102818) (lf 131955623329876) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200551866527) (lf 121510733373595) (lf 140203773485287))) (node (node (node (lf 1543675923) (lf 17249067261) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 12027736546106405347394) (lf 6913024067)) (node (node (lf 7969822190145161560200) (lf 3309887) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538930286613) (lf 6241787981) (lf 57731273269289)) (node (node (lf 1297054836638056472) (lf 109963242962996) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 68723570860061) (lf 414379549934632980) (lf 132507057873125)) (node (node (lf 126455515512999) (lf 138554169589866) (lf 126455515512999) (lf 126455515512999)) (lf 141300197744829) (lf 12839492372788972978204) (lf 508967238281003088))) (node (node (node (lf 46730922074131) (lf 3178761) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 48933703852103) (lf 55531981545509)) (node (node (lf 837756402579759250) (lf 3178833) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 1695823) (lf 128108608430249)) (node (node (lf 2886000675) (lf 1966192) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 16577716375) (lf 9298240007368016167116)) (node (lf 97318121808009) (lf 9445602263833815416992) (lf 139103053717661) (lf 141303419314353)))) (node (node (node (node (lf 1597587) (lf 68726792364093) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 55530505150531) (lf 17114587343)) (node (node (lf 954848893111279762) (lf 3195163) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030849705) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 14832378013) (lf 92369177608216) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 8781650092566125297862) (lf 131407546245323)) (node (node (lf 10773348927599370608674) (lf 139650862661696) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 69823350956079) (lf 119311307448473) (lf 69826438291535))) (node (node (node (lf 1679517) (lf 8523595838) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 125907840344261) (lf 1153043565163249872)) (node (node (lf 84122774184073) (lf 3309867) (lf 84122774184073) (lf 84122774184073)) (lf 12550840499) (lf 129206509461699) (lf 9076843046387410583718)) (node (node (lf 12819112095) (lf 105564391079976) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 6107603027) (lf 59930565189677)) (node (node (lf 1368103) (lf 128657491050586) (lf 1368103) (lf 1368103)) (lf 9371810785588751483038) (lf 999920078253801626) (lf 140203773485231))) (node (node (node (lf 3422740499) (lf 17249067201) (lf 3422740499) (lf 3422740499)) (lf 7449485359) (lf 13490512067) (lf 15504023779)) (node (node (lf 50031738707987) (lf 3227973) (lf 50031738707987) (lf 50031738707987)) (lf 252230719546621972) (lf 7315628109) (lf 7047258185)) (node (node (lf 10805829785) (lf 128654940913716) (lf 10805829785) (lf 10805829785)) (lf 68723839311917) (lf 121510599237829) (lf 139104127639781)) (node (node (lf 26940786647049) (lf 139654889193596) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744801) (lf 14832853149) (lf 141303419363565))) (node (node (node (lf 46732801155093) (lf 3195149) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 3837319124235667931144) (lf 468429893160960036)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (lf 4362543157) (lf 5302214727) (lf 132506789159081)) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 135254427353238) (lf 9298226494919463764140)) (node (lf 128105521225897) (lf 5570601027) (lf 69825364451359) (lf 8892402629997261095088)))) (node (node (node (node (lf 40134926082057) (lf 141304224653533) (lf 40134926082057) (lf 40134926082057)) (lf 129205167022243) (lf 55531042054213) (lf 14967087265)) (node (node (lf 10268893331) (lf 3244321) (lf 10268893331) (lf 10268893331)) (lf 132504104607917) (lf 58829979623499) (lf 495453140528185382)) (node (node (lf 8117414157133615939732) (lf 105563317338136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279256166205636650) (lf 1513254010252525640) (lf 1071986469458690250)) (node (node (lf 99517413499043) (lf 128656283091016) (lf 99517413499043) (lf 99517413499043)) (lf 11732417495893935505438) (lf 52233044189211) (lf 140203907735787))) (node (node (node (lf 647199) (lf 140204310257855) (lf 647199) (lf 647199)) (lf 12684992683) (lf 1026932878649893058) (lf 1153043564894748832)) (node (node (lf 101715631349909) (lf 3309873) (lf 101715631349909) (lf 101715631349909)) (lf 12550824083) (lf 1053955576194228418) (lf 62129454243941)) (node (node (lf 14966579355) (lf 126455112319016) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 6107586579) (lf 62129722662989)) (node (node (lf 1324083581899038754) (lf 131956697071716) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356260897) (lf 51133398294605) (lf 9372026984762366017710))) (node (node (node (lf 10403094675) (lf 17248952513) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 15503794375) (lf 15772475619)) (node (node (lf 120407194837147) (lf 3227975) (lf 120407194837147) (lf 120407194837147)) (lf 103915996995733) (lf 15906480331) (lf 7584161833)) (node (node (lf 12953329821) (lf 1523770) (lf 12953329821) (lf 12953329821)) (lf 95507501207548606221221916) (lf 120960776315076) (lf 139104127639725)) (node (lf 3837174995301750308872) (lf 141300197728433) (lf 139103053766861) (lf 132507192074417))) (node (node (node (lf 10182981059645553156114) (lf 3326221) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737416605737) (lf 128106595147973) (lf 128108474425509)) (node (node (lf 2214830101) (lf 3293535) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 7449731143) (lf 1080992019110232232)) (node (node (lf 12013854883) (lf 128655343566906) (lf 12013854883) (lf 12013854883)) (lf 139100905971885) (lf 5973385289) (lf 69826572574827)) (node (lf 8560118005452542083208) (lf 6644359235) (lf 17114587355) (lf 811091)))) (node (node (node (node (lf 11275534473) (lf 140754468700348) (lf 11275534473) (lf 11275534473)) (lf 3288703019) (lf 11953940565911115702338) (lf 14966988961)) (node (node (lf 1253401) (lf 3309861) (lf 1253401) (lf 1253401)) (lf 1080969475564863656) (lf 12175328519692063703115) (lf 131407277777063)) (node (node (lf 6375612447) (lf 126454038577176) (lf 6375612447) (lf 6375612447)) (lf 279255615845777434) (lf 14027448521) (lf 1071985919098699946)) (node (node (lf 125905692598437) (lf 119860995244116) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 423388948615282714) (lf 132507192058063))) (node (node (node (lf 1695903) (lf 1153061708849987774) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 1630279) (lf 7181475939)) (node (node (lf 7969714099905612644488) (lf 3309885) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834789) (lf 5167996997) (lf 7584161895)) (node (node (lf 8191210140627843104918) (lf 139649252048936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 51132995624981) (lf 68726792429645)) (node (node (lf 127005338443943) (lf 131956831289446) (lf 127005338443943) (lf 127005338443943)) (lf 292768064398032928) (lf 68725718605853) (lf 9372022478413690945710))) (node (node (node (lf 12013756563) (lf 3195139) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 15503843527) (lf 15772442787)) (node (node (lf 102815008776339) (lf 3195211) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571364) (lf 14832738501) (lf 128108608659657)) (node (node (lf 2617548835) (lf 1785946) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 120960574849172) (lf 139104396091597)) (node (lf 128104984289447) (lf 9445602264933595545776) (lf 14832803997) (lf 141303419347177))) (node (node (node (lf 99516339626131) (lf 3260687) (lf 99516339626131) (lf 99516339626131)) (lf 11215908654132681343016) (lf 128107132035269) (lf 130307766132901)) (node (node (lf 6241361941) (lf 3309933) (lf 6241361941) (lf 6241361941)) (lf 106115288703145) (lf 14966989007) (lf 61030211084331)) (node (node (lf 55528088969251) (lf 109964048269376) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401697948) (lf 1777877) (lf 62129856897071)) (node (lf 58827831861283) (lf 15235326147) (lf 1826975) (lf 2023651))))) (node (node (node (node (node (lf 548899) (lf 2089207) (lf 548899) (lf 548899)) (lf 129204361732267) (lf 1613893) (lf 14967070879)) (node (node (lf 117110136316053) (lf 3227925) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783085) (lf 8560262142083443769540) (lf 1044961022799544484)) (node (node (lf 14832345243) (lf 3252619) (lf 14832345243) (lf 14832345243)) (lf 105565532881048) (lf 14966972615) (lf 495455339819909162)) (node (node (lf 55528894341157) (lf 128655746220096) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244527) (lf 14564270233) (lf 61030076833839))) (node (node (node (lf 630829) (lf 69826438225983) (lf 630829) (lf 630829)) (lf 4094042157) (lf 125907840311491) (lf 17248788689)) (node (node (lf 3246879176145877778440) (lf 3162411) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3959840803) (lf 129206375243971) (lf 9076870068535266394310)) (node (node (lf 6375858207) (lf 98967321215016) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 16174948557) (lf 62129722712109)) (node (node (lf 1026919682362613922) (lf 138552693194836) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 864796144299262110) (lf 122610245001371) (lf 131407411994831))) (node (node (node (lf 1812111379) (lf 141304359002305) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 1468229558850879559) (lf 6913024035)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (lf 33538661720085) (lf 7315529805) (lf 7584161893)) (node (node (lf 1297071879269629980) (lf 116560312827956) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 35738221977645) (lf 396363501956268052) (lf 139104396091627)) (node (node (lf 126455515504802) (lf 139653681234026) (lf 126455515504802) (lf 126455515504802)) (lf 106115691389089) (lf 14832853205) (lf 508967238281003056))) (node (node (node (lf 46731190509587) (lf 3211529) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 44535120453641) (lf 59930430971973)) (node (node (lf 981871590655615122) (lf 3211601) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 5436465223) (lf 132506789388489)) (node (node (lf 3422871587) (lf 2064508) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 135254830153926) (lf 9298240007368016167084)) (node (lf 128104984289445) (lf 1597507) (lf 9298154428528259072156) (lf 132506789224625)))) (node (node (node (node (lf 1597603) (lf 8389492828) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 55531042021443) (lf 17114587295)) (node (node (lf 954862087519248530) (lf 3244315) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607919) (lf 8560262142083443769480) (lf 495453140528414790)) (node (node (lf 12684861589) (lf 98966247473176) (lf 12684861589) (lf 12684861589)) (lf 34638710399019) (lf 1712209) (lf 130307900137643)) (node (node (lf 95119098552483) (lf 116561655005256) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956063) (lf 14564270233) (lf 69826438291503))) (node (node (node (lf 1679533) (lf 69826371108926) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 125908377215173) (lf 999920078052524192)) (node (node (lf 101715094462613) (lf 3326251) (lf 101715094462613) (lf 101715094462613)) (lf 12148170915) (lf 129207314800843) (lf 9076870068535266164902)) (node (node (lf 14966595743) (lf 109962437656616) (lf 14966595743) (lf 14966595743)) (lf 855787295844221082) (lf 5704933443) (lf 68726792478797)) (node (node (lf 56627600613411) (lf 131956025983066) (lf 56627600613411) (lf 56627600613411)) (lf 1144019871287591070) (lf 120960977551514) (lf 140203773452495))) (node (node (node (lf 5570256915) (lf 17249050865) (lf 5570256915) (lf 5570256915)) (lf 3154468903) (lf 127007083520195) (lf 15772459235)) (node (node (lf 10404224882845128286226) (lf 3342661) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270245118056103956) (lf 14027432139) (lf 7047258153)) (node (node (lf 12953329823) (lf 131953475846196) (lf 12953329823) (lf 12953329823)) (lf 68723839311901) (lf 121510599237781) (lf 130307900350669)) (node (lf 3837174995301750325284) (lf 106115557171377) (lf 121510733455565) (lf 132507192107217))) (node (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 3837319128084159971336) (lf 486445941139210276)) (node (node (lf 1946378261) (lf 3342685) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 6375989323) (lf 1080992019110461640)) (node (node (lf 12013838499) (lf 116560715481146) (lf 12013838499) (lf 12013838499)) (lf 139101174472885) (lf 1108007568620961942) (lf 9298240007367613317292)) (node (lf 6789194545579406164104) (lf 6644342851) (lf 1576312102422429726) (lf 9445818464107209818288)))) (node (node (node (node (lf 145138219417609) (lf 141304224653501) (lf 145138219417609) (lf 145138219417609)) (lf 837765199746654370) (lf 55531042086981) (lf 14967054545)) (node (node (lf 10671562903) (lf 3277089) (lf 10671562903) (lf 10671562903)) (lf 132504104607913) (lf 58829979607107) (lf 495452590436827174)) (node (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (lf 279256166205636634) (lf 1513271052884099148) (lf 1071986469458690218)) (node (node (lf 125905692565667) (lf 131954818023496) (lf 125905692565667) (lf 125905692565667)) (lf 11732696719620923932702) (lf 51133398278219) (lf 132507192090831))) (node (node (node (lf 647215) (lf 140203773386943) (lf 647215) (lf 647215)) (lf 15906218155) (lf 1026937276696404162) (lf 1153042465383121056)) (node (node (lf 119307817394325) (lf 3162419) (lf 119307817394325) (lf 119307817394325)) (lf 837768498751226002) (lf 1053962173398221003) (lf 7047274597)) (node (node (lf 12819095703) (lf 128654135607336) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 12470404363979179180050) (lf 62129722662957)) (node (node (lf 1324114368627269666) (lf 138553766936676) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738221944865) (lf 68725718605909) (lf 8855513644349823500462))) (node (node (node (lf 12013707411) (lf 1157564759124345024) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 13893165251) (lf 15504007363)) (node (node (lf 102814874558611) (lf 3293511) (lf 102814874558611) (lf 102814874558611)) (lf 99517816152213) (lf 14027432133) (lf 62129453998121)) (node (node (lf 12953329817) (lf 1572928) (lf 12953329817) (lf 12953329817)) (lf 95509714830349899919622172) (lf 990910679573102740) (lf 139104396091621)) (node (lf 97318121824421) (lf 141300197728417) (lf 139103053766813) (lf 141303419363537))) (node (node (node (lf 86321931657363) (lf 3162383) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 110514274869385) (lf 130307497681093)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (lf 4362543145) (lf 7449862223) (lf 1080992018976014504)) (node (node (lf 8338730055520019054755) (lf 131953878499386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 48933972287513) (lf 62129856929871)) (node (lf 8560118009301034123400) (lf 3615931174303144902723) (lf 14967070879) (lf 811059)))) (node (node (node (node (lf 13423018121) (lf 1153060608667254972) (lf 13423018121) (lf 13423018121)) (lf 3020251173) (lf 112713432342723) (lf 17248805025)) (node (node (lf 18143619751945) (lf 3211559) (lf 18143619751945) (lf 18143619751945)) (lf 1466419) (lf 113813212455107) (lf 135805324288167)) (node (node (lf 4228112411) (lf 128653061865496) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 132505178595529) (lf 1941613)) (node (node (lf 125906229469349) (lf 125358553464916) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117039) (lf 414381199000682522) (lf 132507192058031))) (node (node (node (lf 1695919) (lf 1153061708313116862) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 56629748359235) (lf 6778806339)) (node (node (lf 7969822190145161576596) (lf 3162431) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661834773) (lf 6241755211) (lf 62129454243881)) (node (node (lf 1318945) (lf 1474612) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 46734814781461) (lf 68726792429613)) (node (node (lf 127005338427555) (lf 138553901154406) (lf 127005338427555) (lf 127005338427555)) (lf 292766964886405152) (lf 68725718556749) (lf 1974385))) (node (node (node (lf 801725406134829203) (lf 3219847) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819243183) (lf 1035941177416278210) (lf 1876069)) (node (node (lf 120407194820755) (lf 3244363) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571348) (lf 15906480325) (lf 128108608659625)) (node (node (lf 2885984291) (lf 1867876) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 990910679573102740) (lf 139104396091565)) (node (lf 101716168335497) (lf 9445602264933595545760) (lf 16980353229) (lf 132507057856721))) (node (node (node (lf 117108525670547) (lf 3293455) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914795126824) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 6241624093) (lf 3342701) (lf 6241624093) (lf 6241624093)) (lf 106115288703129) (lf 16040730831) (lf 59930565173323)) (node (node (lf 55528894275619) (lf 116561118134336) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401632412) (lf 14564368585) (lf 69826572574799)) (node (lf 10994520702001000833058) (lf 13624729795) (lf 17114587343) (lf 2023603))))) (node (node (node (node (node (lf 141841429446674) (lf 2023655) (lf 141841429446674) (lf 141841429446674)) (lf 102815948431523) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 117110136348821) (lf 3277077) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849709) (lf 7969930299079227113608) (lf 1062975421309026468)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 101716906541208) (lf 16040714439) (lf 486447590205374506)) (node (node (lf 10773132750418941878306) (lf 131954281152576) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738356244511) (lf 14564368585) (lf 69826438324303))) (node (node (node (lf 147339658756124) (lf 8523726942) (lf 147339658756124) (lf 147339658756124)) (lf 7315267629) (lf 125908377182403) (lf 14832771233)) (node (node (lf 3246879176145877762056) (lf 3195179) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3959840787) (lf 129207314784459) (lf 9076870068535266394278)) (node (node (lf 10805829787) (lf 1376296) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 16174948553) (lf 68726792478821)) (node (node (lf 1026919682631049378) (lf 139652204838996) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1144019871287689390) (lf 122060556427466) (lf 131407411994799))) (node (node (node (lf 3422724115) (lf 17249067249) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 1468229558850871362) (lf 7181459523)) (node (node (lf 50031738724379) (lf 3178821) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524986916) (lf 6241755205) (lf 62129454227529)) (node (node (lf 106113677910173) (lf 125356405981236) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977629) (lf 414377900465750036) (lf 132507057873101)) (node (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 14832853197) (lf 508967238012370992))) (node (node (node (lf 46732801122323) (lf 3227913) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 44535120437257) (lf 486445941139456068)) (node (node (lf 981886983818403986) (lf 3342673) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953542185) (lf 6376005711) (lf 132506789388457)) (node (node (lf 6644129827) (lf 2080894) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 122060287819926) (lf 8855504637150434525356)) (node (lf 101716168319113) (lf 4765294659) (lf 1826911) (lf 9445818464107210014928)))) (node (node (node (node (lf 13020446866) (lf 8389492796) (lf 13020446866) (lf 13020446866)) (lf 129204361715875) (lf 46734412161093) (lf 14967087313)) (node (node (lf 1237015) (lf 3277083) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 8560262142083443753096) (lf 495453140528414758)) (node (node (lf 14832345237) (lf 1245208) (lf 14832345237) (lf 14832345237)) (lf 34638710399003) (lf 62127843434569) (lf 131407411765419)) (node (node (lf 99517145063587) (lf 125357748158536) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 1794139) (lf 110620845065368920025317422))) (node (node (node (lf 13691617436) (lf 141304358953151) (lf 13691617436) (lf 13691617436)) (lf 11879686315) (lf 125908377247941) (lf 1153043565163249824)) (node (node (lf 101715631349911) (lf 3178801) (lf 101715631349911) (lf 101715631349911)) (lf 12148170899) (lf 129207314768067) (lf 9076870067985174806694)) (node (node (lf 10671579287) (lf 116559507521576) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 5704933395) (lf 68726792478765)) (node (node (lf 56628003282983) (lf 126459138850916) (lf 56628003282983) (lf 56628003282983)) (lf 1144019321196232862) (lf 122060489179290) (lf 140203773452463))) (node (node (node (lf 3025491222364862709779) (lf 141304224686273) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243499) (lf 13893181639) (lf 15369789635)) (node (node (lf 10404368998033204142098) (lf 3162439) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270246767524872212) (lf 13758980293) (lf 57731139051561)) (node (node (lf 106113677893785) (lf 138550545711156) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 119311307415701) (lf 130307900350637)) (node (lf 3837174991453258285064) (lf 141300197728441) (lf 139103053766869) (lf 141303419363561))) (node (node (node (lf 10182836931263069331474) (lf 3260685) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1450033) (lf 3837319128084159954952) (lf 130307766132963)) (node (node (lf 4093878299) (lf 3211615) (lf 4093878299) (lf 4093878299)) (lf 3825639465) (lf 7449731147) (lf 1080992019110461608)) (node (node (lf 15235063971) (lf 125356808634426) (lf 15235063971) (lf 15235063971)) (lf 139101174472877) (lf 135254830006422) (lf 1957999)) (node (lf 8560118009301034123428) (lf 5033746499) (lf 1827035) (lf 9445818464106941382832)))) (node (node (node (node (lf 145140366901257) (lf 140754468831452) (lf 145140366901257) (lf 145140366901257)) (lf 1053937981860438178) (lf 11953868503918762827842) (lf 17248805081)) (node (node (lf 10671546515) (lf 3178789) (lf 10671546515) (lf 10671546515)) (lf 864788446912544936) (lf 12175256455500821782594) (lf 128108608643271)) (node (node (lf 2214846487) (lf 116558433779736) (lf 2214846487) (lf 2214846487)) (lf 279256166205571098) (lf 114912858317001) (lf 1071986469458493610)) (node (node (lf 125906229436579) (lf 138551887888456) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 51133398278171) (lf 132507192090799))) (node (node (node (lf 148439304618014) (lf 1153061708850118878) (lf 148439304618014) (lf 148439304618014)) (lf 11879686309) (lf 1026937276964839618) (lf 1859683)) (node (node (lf 119309428007061) (lf 3195187) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 1053962173398212802) (lf 57731273498697)) (node (node (lf 14966579351) (lf 131952670539816) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 1744981) (lf 68727060930637)) (node (node (lf 96218610196643) (lf 139653278580836) (lf 96218610196643) (lf 96218610196643)) (lf 292768064666533936) (lf 51133398294557) (lf 9372026984762365821102))) (node (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 127007486173379) (lf 15504007331)) (node (node (lf 120407060603027) (lf 3342663) (lf 120407060603027) (lf 120407060603027)) (lf 101716973625493) (lf 14832771277) (lf 7047028777)) (node (node (lf 864779649745649816) (lf 1638472) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557187765) (lf 120960776315028) (lf 132507057823949)) (node (lf 92919941079177) (lf 106115288670369) (lf 14832804045) (lf 141303419363505))) (node (node (node (lf 99516071190675) (lf 3211535) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446957) (lf 128107132035271) (lf 125909316706469)) (node (node (lf 6241394717) (lf 3178861) (lf 6241394717) (lf 6241394717)) (lf 4362543129) (lf 14027448523) (lf 1925227)) (node (node (lf 1351717) (lf 138550948364346) (lf 1351717) (lf 1351717)) (lf 7084401006900703232156) (lf 5973385241) (lf 69826572574823)) (node (lf 8560118009301034107016) (lf 13356277955) (lf 1827023) (lf 679987)))) (node (node (node (node (lf 13423149193) (lf 139104060407996) (lf 13423149193) (lf 13423149193)) (lf 4094009387) (lf 117111478853827) (lf 14832836817)) (node (node (lf 48930482233365) (lf 3227943) (lf 48930482233365) (lf 48930482233365)) (lf 3959857203) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 6375596059) (lf 131951596797976) (lf 6375596059) (lf 6375596059)) (lf 103916399648939) (lf 16174948559) (lf 62129722712165)) (node (node (lf 125906229502117) (lf 126458065109076) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117023) (lf 423388398255423514) (lf 140203907735759))) (node (node (node (lf 13825851550) (lf 1148553160883421374) (lf 13825851550) (lf 13825851550)) (lf 15906218149) (lf 56630151028807) (lf 6778806307)) (node (node (lf 7969822186296669536392) (lf 3211583) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 29140480991253) (lf 7315497035) (lf 7047274569)) (node (node (lf 35736342749209) (lf 102266661453876) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 51132995510293) (lf 110016382146554406048989228)) (node (node (lf 95668787273890) (lf 139653412798566) (lf 95668787273890) (lf 95668787273890)) (lf 106115691421881) (lf 68725718556701) (lf 62129856946225))) (node (node (node (lf 1220629) (lf 3227907) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 1646665) (lf 59930162520133)) (node (node (lf 120409073901723) (lf 3293515) (lf 120409073901723) (lf 120409073901723)) (lf 828761849185206420) (lf 15906611405) (lf 132506789404873)) (node (node (lf 3422855203) (lf 1884262) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 14967054535) (lf 139104127590605)) (node (lf 128105521160359) (lf 9445602264933595480224) (lf 16980353181) (lf 141303419347153))) (node (node (node (lf 117110136283283) (lf 3326223) (lf 117110136283283) (lf 117110136283283)) (lf 11216124835161333678124) (lf 128106595131529) (lf 130307497435301)) (node (node (lf 10805813403) (lf 3162479) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 13893198023) (lf 59930565173291)) (node (node (lf 29140078370853) (lf 119859653066816) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 14564368537) (lf 69826572574767)) (node (lf 10994736874783114616866) (lf 15235342531) (lf 17114587295) (lf 1859763))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc25dfc57d177d2f2e20984689793201c0058459013215ba5e3c7a317492f1618083d897870e0c4144bc1940e20025dfc80713c12ef60c182ca973321043cc8b98856b0ad44004bbb83721a9a507c807141d2ee600981ce976f15e45dac01308d519ce3398800976715cc2a04bb188ce074a5d7c2af10012a863728aa0975b20142b24bab8c96067436e8684975310142a04ba7871220a25d2c805106d2dde5bb868697471b943f84ba18c7619a25cfc6dd0d0121e643c8036973b1b643404b9b8c921fe25ccc803106d2d1e3aa8b46972f1dbc3f64b958f02209a5c9c2ab10012d2600580e116912e4638e8b8f8b6220325c6c2dd05c206741844b8b8e62199a5c4c8050ad12e1e19a8b858b6220425c1c7b90e252e0604280c296ff1cc44064b7d8ee22dee320868c945b196c5164b79870620e25acc43b16b12dde0ce86f296eb0c0c042830896e710142ac4b71830619aa5b7cac90fd92db6564871296d71c743334b6980d60b2a5b3c183058d2c6e2bb8b1a96cb194c3894b63866e0c525b0c183059d2cae31d8b2a96bf09e43e24b5d882615025adc5b10c612d663b7868c96af1dcc4134b558c761c7c3344b538d9628ea5a8c335103d2d3e4028800969b172440d4b4b8a56150a5a4c4b30b5d2d1e420881894af201452b4b459082205a5a1c7810d192d063c0868e967f1dbc3474b3d8822199a59dc5e70b4d2ce615387f8966f21344104b35880a156a599c727101d2cc6296852f13e5283631d8729082a199a4ffc63b0e3e1b14333485b9212216a42ec85d081a2832456c9ff006d2186456849710c22382597c7090e0612fc24b4b2d85d60a7c19b82c696571c7c5904b298bce16a2434c869004d2c9e19a8810964b0cfc4084b238e4e2c863658b10963f09440fe48598546215e42c8856963b1c9c4064b1b80d6150a58cc71d10192c5e1a48810962b01ac1644b138e422032588c4130ccd240e01b878f10fa23d448148d9920e23621bdc3f9099e10da1bcc37b00520de2533c84f161e297c3ad8a66961f206c40c85e315152a7e2928a9e961b016404c4a5f86e2297a585c4d909aa1a02584c79d037a1a9a582cb05160f17743af8816960b29b45804b0382a6177c3174b01902e20642ef8a5e95ff28742584afd906e20ec1cf8a309597116c5654afb89be00bc2ef876a95f3136c2184af7900e003422c86a50d561e740df4af589b610da579c79d0fdd2bb6575875f0ec22bb2578c64b0d092bbe575875d0eb62bb62e9802f06e2206a575c81710320dbc2e94ae985da2b9e00980a695cb04a409a83de8ba717542e94ae388aa100a570c30102aa030256fc58d0c652b761b682dc95b711443524ad98bee18aa514c79d14512b5e229856a95ab10843424ad3851e07da568c1b703e52b3e2c180c0959b1dbc4144acb8f361a92564c76f104d15762ec842d0ab92b1e11e802e918300dc1c9887b12022302562c7fb15870674373868295830e244154abf866a0b3a55ec64d10012aee0ce86e70c9a1d0c3414a8f89ce2a3a55cc2fb14f1298e17d8a62956f0aac5074ab585560d5c16d4ab385f60a541ec487f806e218443f4ab1867e0c52557c7ff0e292ab607085ae95571fdc2a24aa987ee1172553c35d10352a963ab802e95471e2c4134aa1885a1a0254fc7570fe12a2e3ad8a8a953b1ddc54dc6390d192a663d68836952f114c3524a958f1a20a2549c267007d2a4621d868c951f13a44134a8d8bde15a2545c75d005d1a563c086949513175c543c4290aa522264838888950b179c4154a8385560cb2540c139075929fe41584f5105121de01b80cf10ee222e484888a94fb0e0c4154a7b86da206a53cc29507c129de320868e94eb10bc0174a7386722042538c601095a16ba537c4230aa529b63b0802e94b7201452d4a6b8bce209a534c7991071299e2f0881693cf0e6c4f34a5b8af6296a532c6050add298e14a83e294c317142d44a5f86de00ba52ec84d0eaa206252dc5f90ad129663bb882894af180c2b74a55887e1a3244fc905113d294e2298a4494a31d2c40c4a4f88a61aaa469c90511a5293632087f894971e044144a498eaa291e4268816948b15f42b54a43909616042fc86329483211451fc36d103128f614f833f058d28ee209866a947318e43344a378a561fe250ec4d1143928d6342868309ba1d640174a338d0a1a0c26e84309463141c5104a2f8f5e141c01f4a2d84261c6a515c63b0e3e1c0a514c79b007d289e3c8871a944b05dc1704a238c761c9c3804a2184d600fa50fc63b0e112876269881694370c842d44a198e3e199a50bc05f0a8528560bb82c6942720141d1860d107d284607085a8941f194c4004a0d90b6001a505c0670a8527c6003818513e1174e2e9802e94130d9c4f64a0785622816159800e94071c5438d82411403134c01749ff90ee27f6013886b90ba21aa4fdc7710d1d27e642c806710af215c00349f78cb212bc38c49f580da27ce00389f1804e215c483886893df1b1433449ed8ea61d4401749eb895a27a630385a693cf0aac1ab832c93cb1cc44f1c349101d2786229856488931124254840293bf001c01b885b121221da4eec877006d276e1fd83f90e2527660ce868493af0bac4aa49d592aa274e17a892693a3267c35d89a2939f2554175893c939b27344d786bb1365273635a86c51375) (ReplayFast.packedGroup 6 0x19c29d886910da001c3fc888910f6191c0678d4383fe0c626a0c63b129534fe4a68777129134f64a58773129934ee40d88190ec2174a69cc6df152d217669b87f90cd60a9442e4d378c7e18f442d4d358a5a14bc42d4d338c9a1a0a698c17104292ea62d88ba895af161456b4d2f88261512696c0c50b5134ae20986cf0a821fcc51d4255849609540e643ed87da1fe2505c52f141534a606283149a4f0cd440d4d25882619b2691c777130534864d987731361347e4c28773130d3476576895c9a37196c10487149a330a7c19e8d1780da0b2268ac12d07bd344e38184bf0e11342e32587431a153446326874f0d0d343e009846e9a1b192c685c6d90d05342622c86ae9a0f18ec394870299ab18ec3c48cd49a0b060c5e94d03830619b243bc25110ed2fce40d8bf3102d3406560897c99ff14045eb4cfd8bd617a4675864910b633f44ee4cd18a5615042cd85991056209c06484bb09de334267ec38f19f71e244144cf98f221a9267bc2ef19bf0a7c66f4cf5859614f63f9853d0cd533ce296852f10ad14ce299800699e32614677c8191036178c4f64ced8dae263a675c6470a621fe24efc1af035a277a674c3370591339e2bf855299cb1a14340823f0341338e13c83b699c3154c410842f14bd337e19d8cdd82fe0b1a66dc1d303a2056c0da4cd984f20b9c1db4cd7910a223266ac66913ba1ca44fe4cd3872233461c788ac999f18ec3fc4ccd819627ca665c88510d92c0666485e30bc227b4580444387e613942a1854100ce118426084429993205c40d8cc786e227b2221c419118e233c42b86450885331620a8540998718e43fc4cc199820bd41758924998324ac1778940997f249c177893c91eb0cdc47a4cbd840a1c5a552c213154932ee043836b05b932e649382f9121d32de4b0872712b932d617c801303a532ce4db86cd127532c63b2802f085e1a1a657c26504d205d2656c21318a21c52655cc510e2532a601e8501194f1c6c4798214994b14142808402968319045a04ca392a632865fb882a992b325464fc9c50e4e26da64ec96316ae258264dc9c5139226fc64cc7710e01325e09980e2992b271464889b699272f643938666992318ec3334c839906270439389b2991f196c646c2ad1001322e3e787db0e25322632c8800990f10a42434c858caa1a92641c7210e6226c25b3c0e30b592c162ac810f0aa52bde1fc8423121111e635386af08f21bd254ec02b01c5242638988f30ed9241e38a868711d305ac47449058d6624ca480c2df05ba08f40d148f5853e0b9c5b348f38e2608d438d48e98462068246fc1811471236e32a8af691ab214458248c58d662a72013c8c5004d228e46288a2806f23d401b48bd91ea237a45bc8f511a922d647a88f290df2404437485f9202217a003c905000d22664828898910b24144424867920a219a154c9090551229e48488da914b242445348839212220a439c90710e521f648388bc90f7241c452453591d214d2154c8b7055121ce45a82a8806f21f401b486f90f600da013c873004d21b6436802690bf21bc013400790be001a588c63b146d1ade35b8b1095df213c5774beb8c722faa62cc64d18b11a56320869497fb1acc5fe4a69900629a2584c65716112c0e4288b02944f194c5134c1785f6305a529c80714a52f5e2678bd6990319343a6868298ff1dcc4144c7d895a169a63dc4ad0e3131e628b848698ef18042d34c75829e0f8a639c50909f61fba638c7e909fa1fc2637c6cb131931b625686530f4a1c4a635c6b5133931a60a683e0980f114c6034c37986e268a633c80708a615ba632c0190185318e0cd802e9597201c5654a97900e2a5a630c70d0b59317e403880098bb080c1364c5b88561a2262cc74d0e26133c3404c5782660cb262ac5250c61314e105802e98a31d1c3a4802e989f27b440c4c4d84160caa43ac875006d312e11a82169893136c343441b88da11bc1f3841a988f0d444084c4586a22044621c0fb0591310601f8c3d940e30f261fc583018530f606d832c90e3009c47a887098771fcc33340db81b6003a61cc71d0d0d30de4d08c358e42203a619c2950dd6300a42dc85b000d30c64028838985f09ec435c02710d622c2557caaf0655232e48288ca985b084419548c992122322615c71f134130a63e284e90f91309e0b98171065530963ff864d0ca2085c1954c2384620caa610c7a3107d307e290862c981f20146074c1d84260caa60dc4d9090d30662108680982f067455a4c1588961592609c77714d53046402884b181f17e441d4c0d8c0620fa605c5b116253026398880e980f16042424c058956100a601c8530a4e1fba600c42b0d012a96199832b0206280a3b2c75915491d8e3b1802d0ec9233e48388ce97ff19a4336863d082d2ff631c87770d1d2fee3648b5e97f320a45fbc38912a92fd601580290ecd2fce2d485a70482287608183a9943a00ba1d3c3a900720e9a5f8c5e30bc200ba5f7c5dd0bbe00ba5f6c02b005a0dda5f5c6b50d212fa616f82db021a022a5f3c97306722612588c63916212f960c8868297c71e841d0883897c30a2c3d087ee97bf08e41bb4bdd853e254a5edc1350add0ad6005800d05692f6631c863b137121d6483887497af0fe42594bd5821a2a2a47fc90711fd2f4e14f82c697a309e43e44bcf8d66199a5e6c6390d72)) (q (ReplayFast.packedGroup 6 0x18e46ab433d909a0c3c19d833d07122dbc2f38a5d130234745778b03151626a4410852b0bd216c46e74ddf85260f7a5b7c84d061e0e241c1881b0b6217246ee89a90eaa2dba6eec52b0b352dbe5b7897e9bb701440444dcd99be256417783891b9a34146ed89649b9b0cd46e64b6f909a20845f7829307be189c5b74ddb909a176440b8a670eaa26026e6cdcd12c9376614987ec9b9b21346e64dd182aa0f726c3c5ef1ba1355e0da827f0399350e426881a99bf005c493421d82ba08740ff48eb8d8a24c20bcc1610311005e00b8cdf02f2355a2c9c7310f8505e619f829f05de2c944078daf058e36f462187370e4205e42c983131b0e20a22c9cc43053e0cfc43488eb10f6164c6a14d57867e0a7c1778d0519ee2c944078c43099621c447d873f1aae1bee18986fb1051355e592833f101e132c1778c4307220e3c66985e91a8a355a66fc01712c620ac17788270efa337c19f8b25101e310c39b8cd29baf16e42dd8cd29bab310c5924dc385de0cfc14f82c900be155c2d88b249b7305543174db385d22c526bec47307ee10ca693c5c50aad34764fc89b099e3177c40d4ce183062d52664c82716ae1ddc4dc4017802e249a650c8e30a2527e666485df1ba911a62fd85f7007d005e65080171b66258c4b28d2719c211a43b9882912ba0bbc682830d145511a617786d319c236f467889f91a3a20a41c8895919ee0bbc2b98d1911e22a3c27884690826257268ec2ef19e21b4c6de8cf709ea34742f58dd705de1b4c67b899d1a0a277419e89fd0e6610446814d1d99e20bbc2f38d1d0ae635f46dc89a89afb179c6e84d1d9ba2266a4fcc29f131e27e44c64cf185de33c2670c2ef1b7a33dc32e8d7d0ee620a41c88ce112ae370c68e895a9b8717a41778dbd19ee375c4ac4ce18bce33826bec5e719c2370c6be8993134217a42f58dd78ae634644784dbd871e36ee3bf882899c315ec6708b0314db1d7c5364db9830634142098d2b066a340c2d8871d103935f66e18aed13553546083863499c317646704d279056209c3be8c9d1b862c0467b82ef0da6256468c895d1b8a334a678c5d91a4d0bb62ec8556802f36cc00b82ef05da271c6a8898885db0bbc17682ef1b7635443698cf71056209c5ab876f0eee1df44c289831afa26046828335067a33c46698dc512f9005e6d98db91b7a005a5a1c641168536f66de89649b97201c2b24dbd85de0a7c3698dbd1b9625744fcc1831b8a0b2c29e87f90c7a18fc4fc4dd59992313c6e9c36f17dd37462e48bf29b9f334c249859c9b7b0bbc36985e71b7a060c68283351b9a16045818c4f16aa26826e6c5d9103536f66e585e71b7a26726e5c5e71b9936f62c385d90c5614846de40178bce271c17783b108be0a7c67b8dcb134637344d981830d9a0b2c035853d00ce217443288b1002e073e0e981cf048e09fa6e6c581160623526e5c5d90aba364c5df89b3080a2f344dd4db99b66258c6dc89649b9317242f7862e9b8f144c01388e693f30a7c66f8d19059627e44344dc5882a1ccc6814db9853e0bbc369882b104e2d5c3b787770efa36e44ac8dc512ba060c165853d00ce21746ad4dc59ade26e46e1ca5106e223526deca5f103536e62c385d91a9a349e6dc8d271a0936e658089b09adf192c6b74db39b6632861778ca11b7236f2478c86f13ba23c42f6852b13fa37062078dbf8b6615026dec2ef053e261c1c4833719be2cb41648315062629fc4148179023e01140768251006e21bc4ee885b1156223c0ff8ceb019d35461c48d509b772b044c342ed85da36e65fb89551aa30cdc671455d8b0217646a642ed853e261c1778389066e0bb41648315062629fc41483b901e6047c1288d5085db0bbc4c383371a0a26cc14f82c905da017c4d185870ab936de03585449b6b161c2e28d4c93c316044f04db390a225926d8c343102136be1a08dad8e72203a6d5c22b101d36a61a0880e9b4f1cbc4074da58b622d426d1c645035a1a3a6bec6530e961b6c6be87149b43154c6cfc3f91b3b133c21948c9919227f40c08bfe98931934624864d0d0e1a0c3e786e513b610c26cdc52b0a8136663fc8647000d365e1648d9580be156a6c9c57d0aa5364632586f29b1f18e44df4d8d8afe155a0e8c24903a1360e2e785569aef15f46a64d519aee050a0b3c1671aa123ae43888ab067e0a7c47542ed85da2c52475ca3d11d6360a6c5c42d0ab1362613a87390f89361e3bf81ff1b0b21c44554d83863205e40ff4d818026343c2368407088d336619b8cd8992f325c2d64d7f89fe12ca6bccd790b4d35f647486829af7144439187c29af304cc2d64d7790de22526bac10100a602226b9c9ed103d35c6001844698870a7c6214d6f8db62a5a43bc29f05920c541898067023e21da6b6c3911ad721bc47885ec9ad31d2c40f4c43867a310a6b3c4cb13f935960bc82ca9ac71d2c3434d6183f21c526afc2ef1a3135761a0880f04420c4a6adc391071e27726acc73d11bd0c5e1898317054e033a6a3c5b5164923ae08e8d468b83170442f88ea9aaf132c2e088ed19be009a6aac1750072070a665cccb00e1354e14987f09aa31bfc0ff4d4f885a1a226a6c42d0aa5352e5e98cdf02f227ca6a4c4270aa5351e14f8cdf0592217c022888f019d14d600080050a693516177829f067e2c944078cf717a6346416484cb02f2) (ReplayFast.packedGroup 6 0x1ff41968333022208cc0174ef584d60ebc01d87b69de71944343453389be044401745318a6214ca2b6c5270dbe201c2298581180e3bd477b8ef31df210dc1bd84dd1df63bfc01f85fb0c5a04a42b64eff8f363bf62fb850a9df71e74356825b0fd53be636f84530b023bcc77b880714a62efc09b85f7007e2c2400780510aad3bde77a86df08a616042938c071de6136c57a85db14a62efc01781370c2217dc01f828715e53bd636f84530b02149c779848d100e192c6b78acb0d561e7401f85fb0ada025404b801b0372003a779c807190a15943ce84689de30a943fc4eef9dde177c5f78a8b06ca2062777c81b102e0d9c5454eed93da0dd440d4eeb8ab619fc1704ee98a4e161c3154ee78dc23b960dd86a6967b1cec59e4ee3867e0d3c1c9887d10d13b861cf883a9dbf0e7441c4edd8c9e19440074edb909e0a543f84ed98b8a383276bc82914fe3a1412589dc9dab0abc32987fd055a003c1558ca709a60fe41fe86a50d5e06fc5d58ed38dc21db273ac5731ce93b4604282dc9d9f149c42986349d9b009c47e873e9d9719846f74ec988fa2be2763c27711593b160888105065d3b0e26e84329d83133c2584ebf8e6228e275ec23104293aee1b6810b10351d763ae88189a8f139c6a34eb99086206a75bc65310061aba75ac8070d5d3ac6421881693e3105420689f09caf094c72b4eaf8c723ac47578eb31d693abe51c88df1d5d3ad64ef89dd039a089c4fe4eb3835e095434749f990a227e2758c1811d5f05ec4f94ead82fa0a841654eab853e333a754c6530f4e38c2753c7a3107139e60098e791a1d3a9639e8e978696203a3e6c7cd0c6138a63298e288d9f1b3c74b4ea3868a06141674e8f80263a3a750c34d1d3f16ec4084e9d8bd620aa74dc25b07c13a662da85409d2f060c5de87f514753a56204863d0cd53a4e2f785a69d23147c3f34e8f887a11aa746c38d11593a2e3ca87129d13169c743c5090e253a1608c811b10553a0e15187f8987318dc61c4e81829a18b273ec2531cf939fe0b2815b058d39f612383b69ac719346b14e7b88de39e623584e50a2939de20389f29ceb104c59087f30a8939ce1b182e09ce316d44084e6f8a5616d42a14cdd868a3372736c3a1065539ae11183b69cd315fc2ac4e6791320622732c4f10d19398e13583ac9cc308441d083329cbf16d458b4e5d86920eda68bc3471a2d396e4218c0e9cb320ac53f8d6a9caf216c6ab4e558af61552729c4ff0add39463c388749c9f1cec6818e4d898e2032725c045019939261a78dac9c8f19343434e458b7a203245cc3e9092d0d4e42f88b906a533863648ce09c8718341cf884b107539061ab832a9c7f0bc458a4afd908a2bf25a6c851169938f642188369c671ff47194e3b80da150a71cc52b163538de428881a9c6b0cfc4074e119c2216a2719c5830ad138c610887149c5f179c6514e279c4e2032716c6630a8938ae29f82ca9c531e4469c4e278ff2197c2a04e2582aa0f82711c15507c5388636681830cd1387e09c8133065d387609a80b89c3733cc44b81869c3318f431f88569b9f1ff42fc8dce9c2f1ddc3e24e15882a10344f94e138f4a329a708c5010b59383e12f83e09c1b15ec2ab4ba1830a2e82705c74f0e9a00ba704c02b00521daa703c37306ea00ba702c819102e1a0c0888ac69c070d941b38bf1005e137440b4e01820a0cc26ffc235066137f61968233066537ee093862c849b09340b181fc9bf32a0c1988263189537de0ce86829beb09e436987c69043208433348c98a2623244724141869a05041de4df3901e20341a6834b0986371a6f8c6691bdf1fd4163412d825a055a6f6c10d005d27c60be89f099f3194c67c4deb869e37a639e880e9bc718fc15087f89bc318e435987770d1a1ddc41384f11bc620a46f081250d6618e4398887f11ae199c2788de787ce11026f2c9fd1aad378e3bb86b30c721cc43e184610ccd37861298bfc9b9f2bf42b24dcd85fa2ad26e1c12f0131357e32a8657001d355e2788d47824a27726a2c06105460b2268ec5570ab2044453a4d058dd200642454cfd938a26fc4fdc64113f5334633d867d09c1329e3ff8ca696df10a46c94aff8bd22a8a19dcaff06760e3c1c88d471a892bfe57f857b12b12c0e1778d0495ff0cec6e1895895b3147c56c485d851a00fa410c4050aa50cee66f829f0676208419a885d05de15ec4d28b150b062482524c42f1739217619a829f05de3414164885d00d629242c1891894930bbc14f83350592217403583891492160c4894a498eaa21341b78bef102d217619a82ef1a0a21742bd899c90bb0e2442e8a4894bb17a4413485d8bb2177452f897c9043259442e83890ae233dc6af829f109a0e0c6a185b10c4617242ef8a0b104225fc2958cd1189e1fe467e898490432134410485d909a0e2442e8b0f12f9217642683831a86188c410c3df05262fba19ec1830d9a2e8219dccdf1b9a0cec4b2829f05de0cd458a8d0507120cf4426898112320dbc52f815517de14f62928634867b213414f82ef066a0e241858755149217742e4811114be25fc1bb852b046608f419e87f9130a18dc68887190e2a140c1fc8afe86770bbc19d8d0512ca29744ae433d8ff20b1c32081771a1a260a19dc9650f7a0e3c1c4833b067a0bbc14f81830d9a0b2c033853d10ba1fe444e88b10c7e))) (q (q (ReplayFast.packedGroup 6 0x1b4c499507b821e022a83cc02f085e154a83bc02b020e14a43164be997d2022c01481a297730be45dc5075846e0a62839c6e30d5141c62c48ffb0aad41be2d88a728f5f1eb43d7803ea0db113c2b34feb8bea3faa835c28b0fd541a615782ad001d39463c48e50a0cf020416e50658b6a1672831c7e30fb6090a72ec36b06d200ba6b3c5a90b4e0364253802e844f0d2472e83b913c62c5c1138ed701ee359a830c36518993ae62ec8eb8a0bf243c82ec2f712a904b631a812d0c55416e53d823f09be1d9a82cc1910d09415e2ed8c50a0ab063c16d4f5f9036205c3ad8e069baf36f47af8dd720a71df452e4dd7872236bc6eb88751df13d7e6de8daf105629fc2f5887513ba3d7c77c5051867230d2107c20f007d413e3d78838a09b29b440f504b8fc218ba824c1570c59411e1ad8359005d411640f904386ce41061b2802ea07f0d945f84b7585b62dd41704eef909a3bba79bc22d1e6d39ae1148e6a9feb0c9c7fa503d8f2a40ee3cb803e9f0b01e47c25039a07224c436089aea0731ad43668932a06f26d43668938a06b08b41a950338d6a061451c822d058d40c631c86b50ccd40be2e885cd005d40b616f902b831e003a795c63b1e5540a611e81a6a04f0ba46a25025908e303a811c23f05c1408642d89fd0542337280fc4dd09be156a80ec19d1bee1a1477fc4dd1dfd406e3fd8ff2a03318bc31984d70a51405e11e901582220df2809c241047e0b8a808c8831121403e4f68714a01b15942b7858501311f363e587cca017140c804c5af14ae169c803c1051f5d40162b4900380a2026262bc13918ad40063fe87ff0d5632147ffc269037d3ff62ab855b0b0e10ca7fdc5d70bb600ba7fcc7190e26099410a4ff78e261c5c32d8ff584c60852776ceed102d3fce2168d4d0d021a1458284df1fe308fc0174fef89fe0ff42584fed801a12ac10b4feb894e00bc2e580d30b51293e3718a4e9fd30ac40074fe78f5e20fa7f2c62f0c6216042944faf825e3eba3efc62f0fbe18b27f1c10702ad3f8609c8fd49fbf1b643534bcb8ae61b2c5e54fdd8db61a9a7edc38315093f6622785649faf1e044a54f0f8dd63c3a7eac1310b513f4e4298f149fa30ce47384fcf8c821c027e6c1550c6536166c2824c9c9716742cc811f1c953f2e37587f09f930e7c1ce803e9f8f0a4c1f14fc58c762c827e1cc911295025e04b800e9f8302440074fbf829a00fa7decde112993eee30d815318a21fb27dcc1b903e53ede2828a929f6b13442594fb38b5e169c08280e29f6325d4398896e9f5f015c0714fa790763e9c41b4bcf8c722f3a7d6c60b0f5220da7d5c26b0f693ea6245848d09aa10da7d3c13514613c6600c81f69e1f00640fa4ee384d200fa221c7f308853afe1a48ee286770adc19d4017838e005a24ec6590939324e37b8c9297431acc75f47b38e562e82356c101005d1aa635686a88f631ec401e87b29dc70d44771433b838e0cea6c0c5751b012aae2bb8aaa99bf0adc66f4c498e86312224ec49d1e312bde1fd8af69dcf18ec7874cdd85ce3372524c757149137163648dc491bf1ae446f4ca98a1232a265ac6d71969356635c8d588f3b1e747734ad7900e2b5a783c65b1e0d3ade3d18eb69ed715ec17641678442059a698c2611a613c7e27f8f6a8ceb19d478f4ebd82d63af26e1c0571b852b6e56d803e9f4b06843434fa38012065c5f44fa180be15227cfc2b11001018603082ca9ecb36ec7b24f9d97ae169a179c01305e6074a044c00901113e6e00580e29f3302147cbc2ff05bd3e5617d82da9f27200c40041cb9a4a072c2374f9182d6068a7c7c363103d2a4654884869f1b05dc7c5c54900be0b8a7c4c2130e293e1e04282e09f0b162c2ab4f83801202327c0c2ab169d3dfe1dc83bd049209f27bec84514f53dee4678440987730ec2a04f678c7e3d9a7bcc71f0f852d563628b549eef1e3441482531edd37a61a08de89eeb002c0444f73844a09f27b8c38d10553dbe31c868e9edb1cd44344f6b87fa11727b4c745102d3d9e0ad86689ecb1dfc3e34f6381ee0ee27b0c5910e013d7e2dd85b913f92bde2138af69ebb0d347adc5bf10213d661a5880f044e0ef27abc5bd081e1502763c0c301820144046427184e23b1a7aac73904ee1f127a9c5f90c593d462cc880d09221c7438944199c4e10626d6c34b1b593d3e39c880f044a1f127a6c19705c12a561c58a949e971cc47934f4982ca1fe27a3c339101d3d1604582e09e87139c27a87c29e8338b45b44f3f895e169a79ec27907793cee24885a6962b0b7c0288be895570bc458a806b15553ce61ff845c9e6f089c1db4f358af6154a799c13f07713cc607083309e5f017c7374f2d8b722032795c7270cd13ca630b87ec8df3166437c88269e4f16d44064f2587f610da791c0e10b593c861fd84329e3f0fec7614d6585423592356c7fb0d59028e17c801301452ef61778bbc9e3b02142ab4f1b8cd61fd41654f198e9a1094389850708053c5e19c89529e2b0a543f44ed38dba3b4a789c3631e230aac1954ea790063a9a787c71f0e013c362b98b5c9b3b276c6ce4f0b821e2be4784c00b01153c1e10987189dff0b7c16d810d1dfd3c1615582db1e070d7c1b0802e9e030ab432882df05b61a0c342810d09ba3bfe120802e9df71fec38a4dbb849236ea77cc80d10221cdc1a188689def) (ReplayFast.packedGroup 6 0xb72845c3bf1533430409890ff0b4e133c1fc9114877f0efc1bd908b22522a64883912f8c0200fa5b8c9b7138a18ec5b8508ba11644a61df837b07060e842d685a7063a207c20291238bce3f6a1dfc37b220e325c20283bf2116448c1d5803f0b4e179c2849119109e44b41e0881ca2470dec8838a9ca1170dec8838383080a1ac484590eb0b4d422e1bd8a9d93d200fa1dfcc9716ce0dec417803904d6099c12e85ad153a11f423f9123225244b484586ef225e29ec40e9029077e07b2897c3c3103d44b642787eca2530dec89185a722520e9a895c1031f5d44a64188816a2470dec2d391230be6179c20291198706446287fc05321fd422e86c880700ae422a891c25d04d6325c20291230fd9448602b91211b85448e3588383106243aa890d0ff018528664da89c31432271a641cc83101d443e4c98573134123d647a8938953b10d421c800b1539325e23d84d5087120b60bb882d192d0df6015802d06f92d9e23983f7086920be4178fe1007e2d9c8909123221d4486328867d2241449e0c98242a21f2d9c860831d103e20bc5eb85a70bce3f8401f83a1070610147ed4b67905e3f8401f826304d62d9c328871517ae443a886c5e72219449613c8980a237320c88d89b496cf2d9c891c65b22212d9e01c8b67001a002486080e321fe00ac88ad10308652d9e417800d16ce4454328867d223a448401f80df027216ac5eb84a7042610c438a86db0dca1ee2890c2b104ce447e1068174a23b0e841d1803ea22b2d9c417840506f644542d3511b93861c7c4e35115827200fc1d0911b222920b6868866b21ea20b288dc81f063a16b288cc82b222f26dc4e289ff1391445635883831e0e43aa64bc9b721c227125b3c00d00122d9c338843706f600ac64b85a696cf20bc5b3847308fa443c5eb9111007e04e4888803f222704d42b3511184d6098c38a510f8706169c2f38603221b20ac4b350f7a1a243da885c8530fd944267a3898aa1ef19ac87b89b696cf0034218802b099e2d9c883c139026216aa5b3c00916cd43fe08080e2905f20bc87f91058076440601e83ae9fb71ac47ed50ffa1fe20bc01d80090c0e169c708849f09fe038c0809101220711f42ab4ab1853e2ac2880c00d086619442ab8a57169e15fc58650ff905e00f401d800d21fe127c27f8501086211f45d683aea1ff20bc01d803d13d20eba87dca5f103d43e623e84730ac943ae2f38fdb905643ea417c03d056220bc70883271fb6194433e86e70db2070c0ba50e78cd6324c4a5818312693f6e708831d103e439c2808f070d6210148758fdb21f53b4617e8ed0a1cf20bc8738e11063a43ac193800d0d62169c24f84ff095a10cc23e86df0dd60034219881f0562101487c50fd949626f287dcc95139543e6868803d007600241c18fd90ace155c3fd8099038602140ba8c9f02ee43de86888290cd643d64d88781135d43ae006860713d2127c27f843308fa2eb2873c60121d6439a5b8cb7112a1327e64f89ca96e324ec5b889b6993f24ec4db8c9f1c422542878c9b5137a24e45e6894ea1d327244dd8b41138143465ec89b10c8226ba417c82f056200ec87486510cfa43c4708842d085e0c9c18e80d9100205d4017869d21a2090c879c28f0de543c630090eb21d143be78387b10a1543ae33e8651056200f400688010b4e16a4403849f064e10c40ba86e9038543a641790e71c220c9c18e90e90b4a003424f843301b243ac01750ed938224dc4d9833d129943ae01e803b177e1bbc1d6818d051e090a874ce11063a207c41784051e0e169c86f85e707061ac44158c94a1cf0dec63b50e585b60b8417f808aa1c318ec3354a998b560c7440f482f85624384328867d105e3844216842f064e0c7406c8f930de605d401781db048520be870867d0ca2181c158803d105e2a6487286e9038605d419385a8a1cb003421884cf0b4d20be32882b1105e2002870c60721c22a6437690e388f611f43154a9990062a62870c607001a20bc2d3849f09fe0dec21985870ac9437e4e389c313fe26d286ec94d129627fc4a350db89aa10c286cc8070ad5435e26185c0a1ab29ac2d34cab805e129c65550d3826a04bc19950d184ce0eb2867c8531f99433635a8f6ea197067417d82e2a1931dc432086bb0d1933c615682b112a20cfc4bc48d590a233c446a50c78c9615ac2b485051e7143160d787858f0a1a3a29ec8530a79430e26a84db0c691d761b9875c9ce70aac73950c19c222f5c2d65067805e39748334fb9831e3ee285fc4db1cb92b7e2938adea17b1b9c80e50bba0d2200285cc2af001d42de3ff82dea123192c0dc9090a16b192c35286af0dba06fa859c64b0dba064451950b1855e0ab484b50af8afe3c72856c57f214602142ab84db17e2381c855c19905c542a604a803ea14f1abc354864b0de942964aa82eb20be429449e4ccd8c961b7435340c7818e3332671c2f519c54296202841312b2428e0428e68a0e7114c83950a184ce06fa5ccc5f91731427e02f8e0c9fb315f47ec509d8c2e18442a94e3d8bfa38f284dc28903d9426639089e2a12f116400750958aee15cc48a509386920ee2848c6dd0d55423e12e87eca11b1c7c5fd4a218a1204e4510508b9abe1aba844c7a70f4a00fa843c7ef0fce08ec14b5085913221b2841c799109220f2840c45b007d41fe39087c4a0fb)) (q (ReplayFast.packedGroup 6 0x16bc1928b4ea29f261487bc721130d43ae7ed867d075620d47ea882d07ee0fe402d84db0b9600bc8a785af064e0c7412187e522e53f6e1d588351faa016c2d8840521ee3f6c2e790ea9fab0fec1fc87192222276c19385af02723f527edc05b0b923f6a8abc6010a153f6e1d58835105a016c26d843908fa43dc1fb85b1080a1ac47ed8dcb22ad3f6e7ed916d8742181c01f50f780b6171441a83fb07f20eac02d916f0ba643dc8b2c20b0e3143de8b783ab00b6174c26d84390dbe11f464b883507ee0fe42028aef06ca45b435891650706098c12e90f7048545be02d84db08721b7c1d5883507f20fdc64b916d07061014358916f0b5e172c06f8327063a00bc4fb917321ef05dc87b5173a0c6090c84787d322e3142c01f516f875620d41fc83f7192e45b41fd840502723f6c88889db0f2a00fa8b6c3a1074600fc303879f0a1520d602d85c510692e2e4db89c91716272a8b5c6e70dd610ca416c13910592f064038bc0a2d31cb43c488aca2cf370c2b341a5856206928b2c3ad026a04e42b351638c0645445188ba4a2af434450c51518c062eb27c2c2ab1f0920d602d8ec90756136c2028af515f219c433e847f08f61b6c37486e522a2172c01788351d8f444410587150e3212b43dc48358b92172c2d88383106a25948ab914b101a451c89a882b0bce0f148b181551d8d458e8b185490aee243a8b1c06b121d20d62e482ab1e063c142f782e1078a215441a8308a2c304d401f515f905225848aec78112bd456e18383e2a2b325843908962a2af452c4068b17211644d28aac5d306ca34ea8a8c3c700b532a6105824298f72c4c4c34b5f8ee22d7a41ac0b30c650f1e30191508757016c1d58671078e444441a800d1952288241ac05b0b8a016c41a83c7075619c48888af90db61b9463d85a10e2614243dc4ec98a963b2263dcaf91d9211cc88983ae906b0f1c1d5867100b631ec2d088350e25454e16d82e3055e022a85cc801191e42e263dc3c7075619c4888805b100a200451091510a9640bc2b4813500b231ec0074a21801612bc510515195f23b242398baca29f17c4308860f211e00fa1e3c5ef078d45362e5802ea28f26848a389a6a2972534589894a9b3b2a4c35743c7878e0fe46ce805aa29320444bb89a5129e248414f8e3ea28f292c4cf512d821e04441704fe19cba432a1e3c05b0b8a016c57c8ec908e62eb47f043c5878a0f1c3194fe18b963f8288cc175001d3f364258fcc98f7082401f865b18f5441e19f83391281440e02e800e877f25bc53989808757016c26d8d7d07562014301856508fa440a1d5c3ab00b6441c09c85a1077e0eba883c3ab00b6136c6be910308fa15942b387fb026a44441d7510389b610e46cf85d10a9620c2880ce5d05b943ae88d880d21bd423e135908e9fc320c42b38bd7026a4402418c5671f5e16ba417c6370d5e43421d5c3ab0b8a016a416c03b02622f5c2d743ab80b6136c202837b16ce325c57a8f25001620bc41885af0c0604e42f385d3105a00fc1d5850922320a4c896482d8ba61ac42f3826b04ce3ad412e826307060e9c52f882d048520c602d84db1e4a2bd464b8b6706f60e0c20286b1106243ac7f04fdb8bce0e0c7ed4fe180b62bd41bd8d9d8016288641785ae9067446c4064831801620bc2d886b10b5e04e441888351066181c549803f0d5e097486887ed1433446c4068a18905f041409880e280b720bc02d8d9d144219c48889103084e3f848919143001d440e02d8a210ce244446ce882f220e04e48a19103227310840075103a20e04e46ce805b144219c4888913f22053e1678182e0944328847f08d9d220e3e148a1805b105e451c7f08d9f2207440c7eac509007d3e165108fe11b3a016c417826b22223f5488187fb1b3e11f42398f850aae400c52251239422003a883c82f00b636745088f3f001d28866ce805b06f6169c51091038e2e0c9c2d64fd584d6276c0074d9d80b636743389111105e3f54654cca91fef04e401f4fd580b6367433891111faa31f663e803e9c2344fc89184309b3b44e4417805b220e3f848a28ff7001600fc708850921fe440c6ce4ff7905e016c8838fe11fee451e20f800e9fef367c2d680e3005600a47908ff89b3b36747fb8432a28b169c2d48d9f21fe440a89cc82f00b6441c1359111077e276c6ce87fb001e11f4239855700a22912883c37b220e0efc01f85a7195214247928ff7805a3fda891c02d1ff10efe1358cbd1fed016e41783bf0cfa016c89c9123225e450289cc03d04c609745eb8f230b5a003c18e80d9084a44e28a1c03f0a023c8a8a0ca111532169a886ca4d12e1016e02d9123075e00f45eb8383221a169a69ecd3d12a144fe26783f9086144f64bb89cb1272005c4a7405b877e20bc338880500b544ee72e82e080b7180c02d5139848600ba87ec9c321fa272a89bc9730e4225d289ac9c50e422722891c03b17ae441a5b1c29f16c5422e4c28a4b13052a7601e83a480b720042d485a700b62a621dfc3bf105e43040708a990b4e0c7440f8fe10706101489183a115392a661fc800e877f0efc7f08a99103e430440b90ff0786360c23e8d9f0b4e20c41d34fd79fae252254cd08b077e0e0c202912315313ca687f90c08c2b1854794433d8e4e0cf2899c9c322631e044de508b8c06422a894c97312de27fc4ba511585fe) (q (ReplayFast.packedGroup 6 0x2e0c2ab8dd5179a367c7494bcd8aae01fc04382ab08522f326eac07f010e0aac2178bcd9e0600bc5e6832a970702bc02d8b8309b62bd457c8f03150603846ea51b9a3a209b28d4d0f5104d44f64e589bf139224ec4c589c5226a2d7a88fd11f007d2e0e057805b17063a4a7a2c2ab06ae37347a24ec99e0e003a744c713234e1ee26eac67d055610ac7818f8506562a0c3568bcd840e003a5c1c2ab099e0dec781867d06562a0c7c280e10d5a081c54c483592de24a45e68970878f00ec87f437da34e3a245c140af86fa172441a80af06fa1b6c6ea40af86fa20d405786e51ba902be1e3837d106a02bc6eac5c515f102be76484db0b6219f4239842d0dd202bc6ea85ef1cba46a487c8567021e1ff402882db015a022a6ead13d12a62c946ea8950a353136c2f7913b0ffa43e2057c47b08e63b242d88855235217bc0578567021e014404580a90c6546a67ce913c815f11ec2398ec90bde43e42b387fd05be0c240578632878f016c1be8ec9106a0f1c216880522a23034283845ca2570b847cec8111e53441c8dc893e9b0720444068be70e42157e4ba8a73130d0df62af837d103e472c8d48d830b4e2f5c27f912a8abf157c41a86dd0db23e741be881f239619c479451d18d322002794c81f066a205c4288f29085e381c4b3903ba076254c66f8941124a0e246714f29a27e1c4c3b789671bf72fe44a9455f906a3e741be881f239619c42af86e71bf6207c74491d09db32b0469188268abf205c40f91cb109a1bca1bec37d0abe3b6441a8f290dca46a28f0c78116862d0441391c584a646ee27881251ad546d64b5838912f5438e07b83bc9e53157c1be8f9d21c63b667948ed8a1c7438c8d4d13f1d25464e61a89629f2b39747ca50e3a1c645ee23d847308fa17bc316856702a63ebc2d450d59fc618ba853c31d21a940ee4ba8cdf1299384602b800e996325c41c489828abf0df42af461592f2272c4c591351e8d157e01d8bd71af10df665888350ce2157c1be867d0c2932c641a855f085e1e541be46159d1240ec74491810e2a00fc00791a904b208142ab8615196233c606b85a88f2b17d42d4917b024e1f3c3e886308abf20d41be86e50ce244fc70887130e321e546bc820e86fb3e7441a867d0ce20df48dd86db18da46d42178cf118be1b7463686db0a52464c3fe91e10e2a460401f8261238a46a485385a90abe155a8f0c7a7007d47168db802f23b200fa678c8350ce23e748dd86dd18da1b6c8da842f0a6e163c2fa85a922f6037434c800f100242e489e8cbf19e247064a98dd599be24f2678c97912a237546785193a38a464a8ddcf9d106a19c48e08dfb085e46748dd91df8bde16a28e7c33f127933c64e58cf1239d47760418556a3b7020c838519390aa464c2c4862a9d1312b474451d9840a475e1428242a38317bc8e051d59b1e209a8e0cc77106a3e74215919d08e611f433e86710b5243e42b387fd00ae47028e2c5e723893a1e2568e86a3a72544175898a9a47348c4c3519390aa16a431880ff23250df67ce88350ce20df48e986db0dba31b48da8537085e397489e8cbf066a20445ee858f239e03ec164893ca36b44fc6bc91b4a3a73e7441a8671239637ec63b91d188ba44aa8e7c80f1022132c2e0873912c5473662185c0a25717bc2bd912a9bf744fc2188e110e261c648d3802b001237ec01d87b8a39711f423991c98bde44aa1bec8350ce20de41be91c7a0d2317a8e2cca312cd470e838830886fb0df47ce88350cfa19c48e1843106f20df463b919d20d2470403f8ed8a3873e74871c85521c544ae2d4912b0acd438e2f790e2a33b31dc2fa919d0b5131de2568c76a3834464107800ea2331c5477191188c0f16a42d6860717ad46fe189811d019d46f64c18f3d126546ce18c8315049e07fa7ced1bd0c1216a402d88351f3a04bc610803b236610b422e8a569f3b182401d8f9ca37b46cc2f985a9237743fc76c51b9869225a28dbc0d7001d46d689f91a7007d46ce30188050b4e43e489f51b1a10a061a8d7c54501f61502892d125126146b6028800e9b07360c30b8816a357327488b514585f60b7a6fdc0e3041e14242d54835906a45142fa90f30b5211f423d8dfaa28b17bc8a251a9a34e129c8c08715040a45fa8d3c71304ca1c628a2c8350b4e45141bd51a585e2243a6c7c95f0eee258a5c5c9b71b1e2e2a8d1c1b702e946868c0800ea33f06340ba519d80721ee48bd519b80721ee28ccc82d0dd930864018c20a1bf446c40790dea32f066416d51958bde15928c9c8550c62049c0ab519192ba463e6f08962a31b37844c3518ba20e203a8c4c5e7222e461e18e8826a30b05347675183867e0c628c0c65b041e1c528bdc0d301ba45ec017517f805e01f603e800ea2fb367c378879116c945ee68d800e97bb2f7449e51798306249a6c1d0c11b0645de09990fea26344c44135175959209b28b9c95d12c232dc648516f8af62a328b6c96f07122602879cd9f0866136c2d350eb92ee0e244c44fdb92e60e244c24fd58306253a41ac5c515e920b623e847322a10eae1df8811163a2f9a18ec31d0eee1dcc4dc431d93761e044e041a58556069202dc8351fb6108433e83ab1faa20b41fd83f900b6136c87585cb005e45b418e432784c60974121431d8bde16bc193831d064a090c400825d100e43cc1d6516da2da) (ReplayFast.packedGroup 6 0x2c0d4810501c600ec820842107ee19f4338805b07ca1bcc74484db020a038c093802f1f5e16c42b3856f0b0618843fe8f0b0fa60a3c1ef913b066a45223e9cd8312c90f9605b80af07f217bc2d7800b0352041407181272082136c017842107ee19f402d83e51892276c4fb87d10fa608cc31983df020a3ebc2d8856f0b061ff4785912b12c90f962d7810501c600e401d87bb09b604140178faf0b62159c2b786210c3e160c3fe8dd90fda3c2c4b28239225502de05b882d016e41040d484db00b610c41fb8c0f0c42454205bc1a90b9217bc0d484db00b602dc01780d902220cb415882b3153216ba05bc3e50ce217bc0d4805b016e11cc23d8421140a1ec446e850b0b4644ba46ec05b035219c405b8421140a17bc26d85b11692108487c800f0ffa3fa44b240b780b606a42f7904109b600a489f843107ca1bcc33891650f6244bc06f8b7100160fdc05b85b111b92dc61fb802909b6411c5b8828f007e142c3128c5d8c4e0f7a46ec9650fc32044406914b0fca0d2487b43e58cfa41042f781a909b61b9489f843100160fdc2d7810501be00bc05b83e506ca34ec3f087cf2282418a05bc67d1f0a3c1404580b7015a159a1f2d0410352136c372913f0bde10c42d781050ce200bc8b280df07ee0034373867d0b62016c20286b10b1e070488c82870ede1f4c4b28811066a090c1f28983162e25221f2c21907ca07e410188dd09c600fa46ec8110fca1904689868d0e12125c46e88d911a6256422085730a9203e443447e592962c5c4c242878b5e037c14387e518ba00fa88cc8530526411c1ef83db02aa0c1a3f2c51f22ad0a1e3f2828722e12e0e7c282ab04622e0a7f4c207223128168b285a31fd228146fe5143979a25828a0c20322e144f619c8978a25f16bc7f48dfd05662a6288ccb27065543c614990470485437e1198718a09f411c1974a1b84ca286a825c9910ae6267a820c5c503513fa61588207066517c62f885f5007d3f0e7e18c911a0624d25b8c67d084a411c5b8802e9c070a341ef4d79a09618b267ec803209d327e4a28183125d307640f842320812f368ae8826834b06948314b839e060caa0d2c1a506552dc610191d6835306a41fc8e929437098475a49e99fae1e044de834913051f8e10191e304851a661588c1c886b1a642d28607140a0ccc1058211005e0434007843522851a7674485a5140a0cb20d4c5ef03511a662d683230e31181e1588bcc886b04dc02e41a9835202bc02d8a110b4e16a46b384ad041610d410580df1422286c11e91190cb6003a21acfe9065506a64f486990d3a02bc02d8cfd19fe16b46bc8c9f03521bac21a881f1c060c8c3e787e3225e06dc13641a999fa179c0d486070d3a2e0c20286b116e2434441391a91fae19ac0c189330f0224d264fc0af19fa33fc6bc86990562016c64f832b041a44ba64fc9e9193e45ac016869d0c0e2e0c0578cfd19fe16b406c8d790bce06a434c805b080a1ac41918381052a437c300803f036e45d286fc9b7138a324c4e54c9f8c0e1a745c18cfd03521ac48688c9f0bce101486f4cfd93d206a4057869905621a745c1805b080a1ac4879913d0dd6081c195836519f9437e86891a921ce3f543354cfd92ba31b68788c9312c127a60d4869d0c0e02bc34c805b080a462463646078d321a74057805b0c0e037c67e90df0dd6367c4f4803f0f4208340db828b04d9437e34e81a9105a1bc267ec69d03524662636c2b1080a437c89e469d835219c433e86990d3a1b9c0578c6d19fe3a4a636c2b10b4e44f45eb91e7007a070a34ec0af0d3206a45c1805b0d3a31b440f83650bde44f2636c671056219f46368cfd227a33fc6bc91410c02447a8a0c1b7225d44f62d385a9099e03640174cfd85621ac410391e7065606ac1ac913d21d2332467e513d939e44f418e895f14ee258289ec9bf12a227144e591d114ed31b633882b10cfa1ac4379842b18da179c67f85ad01b200bc103832b06b2461c89e4c6d8562169c2d48bd701b200f401781c323cd1a7605786710d320ac45a74699815e450467f91b8835302bc02d81a918da3aa434e917d0d320ac4109803f01be0cca8bec6df0dc245f234cc69d015e1a643718d9f23711a660d4869d015e194c02d86f508fa448c8f287fd0d3246e438a84cf06f61694105802f0aae043419651e5801e0acc400469d8352194c057805b0d3a0ac455286991579440e2f78d668d3b06a40578ea918da016c34e91b9099e16948f287fd065a0ccc119802f021a00fc09b9102a3cb281455e51b99e46003a34ed123015d06a634e80af23721b7c8798d9f1af22e0c3708f23001e10cc01681a923d546e634e80af00b647b486080df01c2003c8f786e321e606e432b82b10be200fc8f2820d03ca46e28f7c2b12182036420286f5085200bc86fc20706560cd41b290dea3db1a740578b83086e10d41bd802d0dc63c8c6bc85a70352003c8f5c60123d30ac48f2c657223e06f401f469d815e19c433e91e5218210bc07080d9005e3fa4400869d001e479e1038174a3cb1b6c0578671227e3c8c7f48c5ea3c707641364fd59faa24e28e8d1d1139242644c551d18ee6209411389869847260c84c89ba979b084c1994b83815e016c1558b83179a136c2a8902f1e06308c7c251cb85560d5c7684bcd970615ec5e64dd5885e3e125e6c05b015e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b12556c2b301c230b450885af1d8e444425384ad005e2ab401f4c9b815e003c5e4c4af08061c4c2838e88835301940d489cb1792193c328800f137e2714320913513922c4c64d85b109223c8a5e4c30b064a254405786b10d0e067449d89c5137e27243b88641226a2c4c61a8c9b0e063624347867181fa12f46c24325938a26fc4e487710c8244d43588b13186a392464d870301fa12f443888ab049a27ea0ecc9bf138a190489a89c91626312464d41a980ca06a4192850b05560762192c0650a1606a4057868700ca0c745e1819d032e0aac616819f064a0ca62d485a701b219c2192c2ab185a0c942d186f316e2003a0d4c0650352142c3ff81d9863a3b745e18c2c8353019418e850b178606a403280af17921a1c0cd81e503b20ca4571c8f10b510ca615982b10f62036406f8329005e09b400784a315c600fa69dc5a90b4e0364251802e979306a469d8bc9032220046168da71c0716a42d784d11ded369e06c802f001e128c47885a69a7706a4057819b0d0d31b63908b130e0a31262d88f3a835301945bd81a90ffe3b742858c2d81c228446fe88f0835301940d4850b8bce461a0d4c06516f602bc0d480df0d0e23a428582b106652dee18e8bc283532f2405780650de630b40d082b111d20cac1998103035200bc0d0816911d21bcc3d88b7b007e09b41e983d1105b23c44164c2d91d20c743d88237047a0654224cbc306560acc0e0826d007e11240074bc9815e1a1a1eac62b07aa18b25bdc517093e113c8774b718896100a416c631090218ba032c06512cd142e474850b0341019641680650c0a19345328831007d2d2617e9066955b04d4556482d80ca1934057882d0d0e067c50c4aad821e0172416c82d00c92a663b78d1a94cb1e5c7184a1991e2359a4f4d111185923c62e3914c91bb160c86748b581be00fa416c6e7015e20b2418c4ad1d1520b6326868711d21c5438c876f0a061e5c4148383007e037c2858fea8fc70e5c70147d38b8a154a33ec34f1b4d01962f780648ce7067c7c2406580ca02bc1e2c5c51e690e0666087d2864b16bc2688f03050f2a0c1988263042d0196143806514221b9437380af0d623a4c2d480d90fca0c94155867d0ce63d12192ce931e3e163c3f1856f0aca023c2b88325078a20b41c08948905b478452543c5932624d44d083c512951f8e3fd87fd0d0e1f8c4b347e58b0605546bc47e38b52037c06c8e9310a625943f18383072e20a43b7803f0a3e127c6ec802e8fc723a42d480df1d261244185858f06560cd411e9047101e0684266849f02d218c401f83d104da1dbc4148827024a257c4b0864116822d0c384872f09e209342f688b511551f4e84588291fae1f4c525822713791f4e11389c2850f019450880af1d2616a406c8287055619f476e88008cfb1fec343819f032e19c601784a3001d0a1e03285a901be03643728e931e3e284437380af050e15bc311c5650b060262192c9a7127626644a8832512450f16192891c870324cc4c8899f12360c9603580a2850f1fec3fe868711d206a4195838312ce259414389cf1052422c7eb8f3713c50a1e4b389cf1052451c8458a7f1fae3d74849896113c63a148b441a9847a0e02032c1a900c90a0e28f83c48353171c2e5802f0dce02bc0d482830556067c89d8f4501c22d240288e530b5d0a0e2e385cb005e1b9437382830aca3c7c2d780e11dba200419291188507171c2e5802f0526214c82386230b06456a0d4c5c7208e172c01787fb0ffa1a1c0ca819f11d24464198839701c2168c0078671080501962e385cb005e08642d886e50dce1ac40d489a5137a270c49c89cb132e26243208781226215cc5a190c51b46292c21e843f1aae0e3442d8d3511e201942a141a9815e1b9c37285c70b9600bc14181a91e060aac0cf880105c2193c32891ad0ade3c7c556800e83531ac405786e70dca171c2e5802f050616c41438f1f10221f9433e8383035119f633e843b10220cd43f285af01c20cac3ff82b10d0e003c0e0823708aa0694136876f0fa62dec4df47d39686257a33ec5af01c2081c101800f0ce311540d242878b8e172c01786e7015e15942b786210c3e160c1438135211e0eb2143c2870ffe1a1c6e188e90a1708f419742879b8637f2141c5b10ff61ff4343819f11d208f4195838321fa0e0c40887e5035306a44a88b17131506a64f48828834b00fc06f85ae815f06a426d80af1afa016c2f781a50a96372a0d2c0af0352136c6be805b0bde10e423e8dca815f016c33881a5084e2f0405741a580b61b6c2f781a909b644fc218800b07ee16bc08281a51f5e038c4038a64834b16bc06f80b79b96160c5e4405ba08202dc0d484db087211f46be9151208202dc1bd81a909b617bc14385d5087211f46be8831208202dc1bd81a909b617bc14385af0ba6325c7928d7d00b60d948b280df034a1bbc3d8850b007e0a0c3f141a5a08202dc1bd81a909b617bc14385af01be174c1b28439192e35f402d86eb10321f3c8a081a4850f06a426d9041016e17bc2e5837b087211f46be88310352136c82080b71e4a0dec21b85ef0b9600bc8b290d1087211f46be85b100b610143588567143216bc6e1800d0d621bac0e0895d050e1f3c56f80a9170631b205bc1a90b9202da1f2cbf712cd02de05b80af07ee0fe42f79009016e02bc1fc85ef0b5e) (ReplayFast.packedGroup 6 0x31841c68abe98c30bbc43a88f70e82008481982a31d5d2afe79b874111ee23ec43a88711d0a0d1c1dc478783060bbc335840d1d66368c346868f104e20a427881251aae277c69a8e828e5301741c090d10de21ac43948933129226bc710818305de1c7439580af0f12267c577894912660bbc4d781830f0d1e262e7855b103e017c55f4787930631843c3878910560e3466a806d068e0b3a3c4c7870f12163c4128d6b1d0a0ee419a85c9166d318663088269937049c636c0ff02ad31862f385c9109a2fe629385810c551ca61c08aef0e512fde4138bc3968613c45a087b3141a292c09282531bca218601b8d1911860e4a394c7810702017437886b1104e179c39485cf17e616a43ed80af0aa6156c2c58d748e532d0452582530f02209c5a184f1198243442c7895d0e5224944a089451aae368c1c48a0d114a229c69a87f905530aa400184970e021c24395824c8e53094c09284f10f661ca44978875006e283443488a100da3ab40d947298f66094c278833b1c42060c394438180ba1ac41c083b110c226f44da89c3127244cc4a78827219a06bc5e18b4290c30e0402e86f10d6221825e4c5c51dd12f0e52584f1024a0cec4604861a1a221844d889b9129624d41778e2103061c747598b7b8b1e2ca43b78aec9653214c29385810bde3764478862a95db209c34691bb105121864308933129226bc571c1831e5521863c088270bce21844ae47299aae19ac39488a5114e0f9c1268497143d218658e8c4914450e0602e86b10b1e0e02386c53f059d0e061c090d112ba450c5fb896112be25948738f771e5620943938b4116862c7459983e7098e08a40ad8a230e0613c443081fc8cf7425448b857913190a6e4b5857312d9040e17a82f71215017602e896680cb01fc2ad405d85360174386874b0c9a1a1c032867b0322066c7fc85d31ad2129c01781030ba6477a33dc29b00ba1c343a5864d0d0e19ec03289f90e961a7419a903b047a1d2c32681971c0e129c7fc4aad92da2e9c4be4a47863a37ea502c963124e338c4aa470d8cf60c74032805d1bf62144576406580ba019453685d501b219ec3a5831d1652209a33dc05d0eaa1724523405d80ba259a2b1c5bf0b7a21a20ecc5ef0b02159a02ec56303b2017414d86b10cf61ba43868952916b0204171470d8e1a25946c78829104e249c4b1895f071e36246d188b5101e20343e18f430686130c66948b592be258c326871d0e6e2f24343819f032e3fe400784a7008200bc075886d1bca001c321868c8e1b25944a9831d230e16944b0896312be45643208c351e861c3233dc56303b2017414d86f3116a254c4b2819d1a221934343874d0e3a20342d88d8f104e2fe42f3867b1fc122d645a915912c922d64b28953063a17bc40785a5061a258463689628ac7076402e85630dd247022b1c05d0de6158c14d88b50c9a25944b1895f127a1ddc71a8b25104e1c742d885e717921a1c2d385a90322066c253800f01ae00ba45ac1d912a5158e0ec805d0ac516862d88e928ac7254c4b291cf2326258202ec967053622d42d087430c9a1a1c0cf81d9032e3fe425384af005e003c15780d700f6200402e856315c511b643f88e708d922d60ec85a10e861b9c14d88b4920f0cfc14f831283a306bc0e848b592a6193445a8829124e0cec49e48b58ede241a236c46b08da130428a45a18b42259a3f0c5c5215d16860ec86e50dce1ac42d0470d86820d0c1868d1319a519ee35685a88b43163c4a9892712be25843c086411686292c4ab8827218a10fc6b6429b8cf2016a0ecc0650cf607643a68e0b053603641558f03225a3184198429b80ca0764705874f0e9a168406c829b208e23c46b385ad0e1a12b48278e1f072e00fa14dc71d053623c48ea85e71acd11263bb895e83b307642d080650fc21da426984df0892259a3f0c2ab06be08d419583830cdf16944b344498b4e0c962f38c9c83b3019433c832503b219bc2d086e90891142e1ac8235065511263d8896716f60c74224876909a6137c8534449805a0d6411d82350656112482743258b421f842f38325230e272a192c30b0a160c923f0c5a100ca1f843b484d309be169a3f0c96500ca08d40ec85a10e3a0c2c1928359171e0c742d385a91e3e037c5e1832b0ffa15bc2b285831619076603285a10e3a0c2c0ec85e7193a272c192c32512a1169618e882883b325943f085b10b4e12440ec831d12c23f3c4af444981be0ac422445a180ca1c743b285ef01b216a42d8880d12c90a6e4e5898b13c625420d4c79f0fd9019605780650536193434381a90b4216945e488b50ba635a41b3802f094e3c8c76448b58c9a08f47638a051ad1169632686e70f9e23a438a45a1a2aa205a14dc9670536169403285c9063a22d476e429b80ca02bc34385a5063a0a6c0c8819b0ba6205c40f8367005e168400788b594d628422d0cd3b09461864668429b80ca02bc34381a90b4a0c743d886f311d222d40ca81690ba6205c40f885106ce0a6c017852109c2127c5e185a0916b1a1c0d481a1047a1a762e4881e8b4b3bbc03245a185620ccc13688b4886b0acc79841a99f1e067c2e94065835219340328aad1d0e10d48888ff6886b3a1c74484af0b4a16842538607086a1a72556c0af00ca06a4723864d17922ab47648c9b094e12b410981950e2a359c01787b92222)) (q (ReplayFast.packedGroup 6 0x476463e41e98bce3cfc35881df001e196c10482ad1a36467c3b781ab10523dbc65841df83320a442d48c7700a6037401f903d040a1c5485b81df074e09b208fc21903d61bdc13e86eb038e1ef435885b1023e07a4296c9bd132e26944a786390ae6104c5a9854102fa14bc296800719e630ec47c88630a921d040358e528c3f005423741e98b620a442f38f9d1022214c19a81e90cb212bc5108831234e3efc1ef41e98b623e741488e23052216c47ce885310220cd42f386eb07be0f8c1c181e9105247641d791050ede2b9422e910b0c3e159a711c14d0c4e40f48854e1b8602388a689c659095e23ca08fc58f0d6209f40e386eb03d6086415b811f03320a445938d130486196410288311c61047e4de8997134a25dc31c857308262d4c2a087f71c36056c0ae8f6f104a13d43c6831b023e35aa689c1990522179c2c78b2704860824102800f1a2616bc2568e31807e04547268e3112e229cc4c14e4d90a605345314e319eee35ac42c8a7e9a270abc68941eb8bce017413e86eb03d61c743a48cd110e610d44da48738e3a21ca21ac9bd132e1adc4d241eb80ba38c413e85e7015e07ac4a389b51a0e2864726820b086a16c450885a918ee3a0a21acb171022260419a843521e107ae2f381ea9d1b043c0174e319c62179c72685c514c231dc5088e8381be3a0c0074e8b90523a1e1c183329c9b1964257883114ca0692718c95f015e179c13e86eb0d6207ac50c86391a0e179c105829113ee38c47268a11001e196c0c682b11a3605d43b781ab21993a0e32d8a65007d393610589f70b623932718d0471c6139367268219038e265c4d28989129e15cc5a984131c620bac0be8541066a1fdc6798c3b1a2e38fc43188691ca70054262846e9c9b2c9c718c243086b10d40c6800e83d702bc0f58d078a4a341a0f5ce3103ca07ac7824e1f86be0a4470f4e478c421592718cf031432387e1058199048530b6703881a94e3234c220460581c20acc6168a7106661814108803e954b196c1588aa49b630acc6164da7844e2dee1c58b7a99a340bc6b34b718412449a154c659095e2dc213ec2a904fa017437885ef0b0e17145308ee91af231dc79f87db0f9e214c07f8127015e055c8c0855500f301e4007427d84fa257a386c70d0cd509f61548cd104f9368e3a2881e9b1f13943464abf9c0e207a13ec05d04fa2572416c2cf00d6050a13ec27d00ba0aa43788abf1272363c49585270f0e209c3b785ef1059363e49788270f161e347528d19105536265518cd31055344e02982e099c7334c594c5bf1b612afe13e805d05521bc455f82f50bde149c3c388270ede20b44aa4abf8bde2afa564c797051a0e5c7dd83de957f017415486f10a4e1e1c13e8abf165225f4564882c9653149c3c388270ede20b44c4882b07062a8c35885270f0e117c6718ca312822bbe78182ab065a0cac06c8c52957f25641d886b10c72149c3c386f70f7a2ca46ac8abf15dd2ca635885270f0e1ef41d88d130c721bdc551882b1a322afe5948abf129d34665768b7a84fb0aa4668827d12bd092612a88290492094c0e647878e8e02bc683427d8f0e249a08dcf7715da3d74752885910e227f453f88b313ba09f408d83ba90e720342d88d668f0f01743788cd50c720aa402d8787056e21cc4b24d13835e1e347b74b29870643ac1558f0306561a64196820b03461ab41704a1f8996199a439c5271a0e256457686b11eee179c2c78859105229fc3b78d6b1d0a20b443982f512a921ce2f38873143d20b62938853105a1d246ec482d805e054c4164a1f8bce2ca44aa48739ab21ac431c845f1eba0eec1dc89fd10d20ce44688a1f19e61fe443980410006110434881c90cd21c744a98a190416346c4fb800e9a0f1d1c25385c709c133de1a68f6310212bb639d8e4d20611e1e35886390bce1bdc3de8aed129e26943c38abf0ede2ca44c44aed8d62163c42c88290ede179c5948cc115d9338e31c88c31ab2060c5b5866b13fa21a4436840d11a2287c6798e83000d2bb67bb863915da2554113893c90b318e47bb885899ab01744ae4cd18b9221347b44c93894e13825b5c3511eb52ca642985270b022ca4315874911e11f4e2c387d280b71ac42028b6b00b531861188f9095db17bc5764b7b9eba3a32154c2a912c12bbe79b88de95db214c2938b7b0b021c745c7862a943f00140d684410d21230e20a873b0ccd21664128aec8e532e9c4b742a98552257a1c0c4ed11710aa61c0805d21a21bc422f86b10f021ca4154882710b22bbc49583f18f0243345a18a4b09e20e2c092803710f2228446981b307e23d2242cc93906233cac6498b1d16662d0c7bb8a4b0452131c07e8de48553434422f8781056e163c86688271686292c09284f1035a06bc3c08d5710f20c4445288d3174e0fc415487f88623049427881af006e21e446188d307260fc418887f885530aa401281fd1a0d0fc627883f108810c46153831113be0fbc50f42a9914e2294154472980ba24c4358858f0e511e26429815515bd1ca63c090d1104e2d0c86291bb14950e0602e90d10f7a1ac41c088090e5226c44dc894b126a38840c182ef0e3a02bc3358789099226842068abf130a213c42c821919ee174c4b9835d10392166177874111ee23ec438806d1aca21641654abf83060bbc335840d1c42132475987870f16) (q (ReplayFast.packedGroup 6 0x23c60cc818f11e234ec89148fb8b8e148431548f7934637844d2487397aa205a432cb170b62155242cc84f103a0f8c0a78a8a8f2b162c78e478f99e62ce442b47878b0218ca152c40d0a721fe415382a510ad046e08d89668e830ac419846b78272345230fc2630659181614687971f7517c6101832a89e73ebc2b744e998a21e5c65e449ba08e0e5c1ef443599ea1fe21e2c009011509f617d819903d907a643d824c823717bc0f4811a83d7219430f41e98b9221345f9416381ee3dfa08dc163023609f4375805d0d6207a402e81ea858b1cf43348229101d07a68d483c521a20b140f4899113722c8c4cf41e9a1a2163c413882b15461dbc3c0878d0706264c4d081e91642252c749871d0e7a34644c282950fb6133488542c58b620f141628b1d13710f168998826858b16c4868882710562a8c3c0878d0706264c4d086b70e7a346416289850f2a23c20b1c16300ba09f437581eb8b8a3a4c6cf83c483d3104c31c8a3b118637ac5b5817d10d221b446c8cf309361fe41518007087a0fd20b1c6f70236017413e86eb038e1ef4358816309d207ac4ae86f709d218e42798997134a10d44bb894f16a608ac0f444f38dee13cc55185f112da251414f833f15da2c946f4882b1ab6334c45280fb01e20b340be91b28be318e4551857308262d4c5768b2110561cf442c8ce3127d13ce4b5898d12862bb46f48b6b1b1113a64c889af133e26f44a485731bd62dac413882b04ae14b443488ff0f1e13cc2748bca8a5b2cf43f98f5683d707ac4da882710561dbc1c18aa50c0a003c32c84af11e61c4c38d82110be221ca0f5c6f70dd6071c3de86b10c721e1c4cb89a5086a253c2b9841316a606140be852d09961d0447b88fb19e607aa3c3c6eb0d621e1c7bb8aa3104e20ac4ab876f12b20e0c57686390ae6104c5a98b2104561c7468c885912820a54823885322162abc1ef851f04223efa42ccb6b02fa21a467987f90fbb0afc2a24163823609f40b187dd10560e0c42c90ea8fbb058c08d805d04fa2a643ee882b070621646584a9990560e0c8b688598f0e1f6a3eec7dd02c6046c13e8787153200bc0758aa3104e20ac3c683830fb62164680896c90b318e45768b210e7a334c42c4a9984322a8c413882b0f1a0e0c3ca8859158225f45768ce290b325b468c89688f2b0a443ca47dd82c6046c13e86eb12d61e1c560882b12f60e0c3edc29505f6214c72e83da8f0f14943c3479585f60da442983da82c709f408f811b104e20ac3b78383154a2bbc0158cab0cb2181400741598a9215040368b30823f1d2470f411b80ba09f437581c70d62163c08f90d1023626bc87a898f13622d045a18a4b04a613c46ab843d024a21e4453889f165e058c0d9411b8236047c02e81588e4f052c87f43ab86be066415582da82b3434402d83c48237047c02e86b10b1e046c4d78a991361046e02e811f21a209f437586b10b1e1e5408d8159137a270c4cb89a512ee10d45a08b4314962d4c2098a0d0ae61cac5e1431192f615cc4be4159a1a2071c3de8c7d02b20adc63e90d1038e0c447958b33163a08a442c431198fa43444c98b53164205dc11583aa8237047c02e90d104fa1bac0e387bd0d62046c4de89c3132e269421a8b411686292c5a98413141a15cc3958c76823731f408d8159858a0c444c9894b164237ac3ee411b98fa0adc185858f023616fc0ac83118e4e2c84188899082b3230c2f388f11422264c5a98b21045621b444c818702b20ca208dcb1d1022264c19a8b5302ee046a3cad0d10f7a08643ca87db137a270c4cb89a512ee2d4c2b98413141a2d045a18a4b1787094c0ad84f11bca30ec6ad47db843243440e387bd0b1e33c43ed82c50fba278c3348e35101e0b044b9896d178625c2678c2190b1e06641d5c2b721a2071c1d5885918fb267c18889a090b3216459089910622264a42cc5bf11861c9c40589b9132625cc434886d10b23ddc51d887b113208740c382a506250eae58e8b270756264c4d0910f05f6104c7c54c7784a6056c6f28d57187734d48d747958b1e1e544de89c315332d045a188f9a38a292a3cac21921a2071c2c78795058a1f6c3ee880f0cd2199c07e88318576131c3fc85390b811f76393873b1016264c4d0910f082616fc55589fd10ca239400a8e7a8fb725244a5885914950b1658e881113262684887894b1476104c16285488f2b0c2c01485e7038e163c155835f0332046c2d88a1121c9046e15b8b1d101a20444dc89931342443c39d84130a92017c07c82e3206a0b9408d411f823e31443a487dd0fb6179c478863101fe16a21d3c5831af107a614f817d0a5a1fe467984cb11ee1d0208fc11f03d107ae8d7887083d302bc2f38d0711e200bc67885e711e23cfc7498c771fd6003c01f87972301077e4298a62823f07ac2f3805d04fa047c4da896f04321bdc3de81e9133a077c4a38b251c6a2dac2de8ecc83bf25bc14887951e7e0e9c0ef89808f2b16c459383bf06f3214c7118a62823f07ac2f3805d023e07a601685c514c23cfc3ca90ff1ff9077e0ef8ba71532003a08fc11f03d609f40f480290bce1bac61d85e71e7e0a441bc8853001e196c68d88310fa21e5c7df863086f30de447c800e987716a42d38c771f5e037478f803f207a081438a87fb0add23e60c68209048507a62f381e9074f06640168e5d1c9a) (ReplayFast.packedGroup 6 0x260250fc4c7143d2f564c3833712992f3652689828f6b00ec01c87b4953b00ec54e4bc38c422a325c5c507201529ae3208c9891e712b447945a194d6360c24885a0969b04ac09a80c096770efc40688111f621cc419c898686fb0df413d4b0381f2150a577c2fb031e0b8a575c2fb22012aae14783d894d7203c5f387010ee228964ba8f47130d23ee87f855491f31e841ce883c914f0e8c6d8800e906316a42ad813121fd11ee256847a8fc3201460646ef86723d1c189871d1ac11a763d0803e8b870e0c41e44e7807600f43cf83a5107913964c08f4712dd130618083e089030e84552800e88ff0cfc58143f18ffa0b72152c7fd010244520ecc093001d046e3bd8f6f048e1f1202ec06713e1016e4b382a500ba046c376805b135e26cc3bb86b10b1e07644d88827168623e44fd41d987e20764577898083b317244d789b30eee2e9c4b781d90ea629ac6b343f1936626bc2e487770d3a26045d3896f07e21d4c88143f18b9202bc3f0904486fb22f445940d78c72035a154ca091035035e51c89f10ccd016e08d805d0d62163c154871d00b626ec06b90d1063a26e433387c30f8a3b9c5ab882909822a3c6dd88b9114e351a06bc6b101ae016c273811b1376017437682a5055227b4075894912361c74404858f06fa267c2c38d271aea17bc530437d85e201ac2bb837d0fe61fd47a0437d93de199c0c285c280b71ac402e811b0dde1bb422f82a501ae139c15485c90e3a071c02d831d16760fc418e837c87e31ac418e8b3b0c72117c24083f1218211f46ba855686fb0df401190310f86231427283e78a260f9c7bd88e280b7046c02e86ed054a035c27382a90e3a27b4075847f08be1ac402d837d8eee28e481887c3118a0614260837c80b718e440486b10b1e247c02d8a3920621f4c0c289a30aee170e20a89f1004e170c505447f929a34fc22f86b1106225142c387d308fe2d32418c6390cd240c43e287c3118a1054111837d89ca371a154c4e701ae0a9402e811b0dde071c37686b1015e0aa4868831d11f60df44dd8a2513710fc622f8d9309010df618e845f0fa62cec40f833506fa2144575437d890223145fe837d05e239fc6a283f1155610346648e570b49120618e883113460ec42404b3b929a28944a54481923e27041788bf687e325f41f889a086fb244c1f8891c83b3172457781d8855323ec05784e7054a017408d86ed055243ec2538c9306fa16b423b84810ff6370c2b54aef90a2361a154c05d02361bb447d84e703b302bc15487e10bde16048ce85a918da18b423b81d8952309840b881c4944b3b9c5ab8491167521de070800e89cf046c02e86ed054a139c34ec85102aa16346e444e78d62046c02e86ef038e1bb422f887721a220c418e858f0d3a26e438f84e68d3b017408d86ed0b1a1a7435886ef038e117c43b90d110620c7400c82a517861c7c4c28a91174e148482189728d3b1ac408d805d0dde071c376845f10ee4344418831d0b1e1a7438e8a251372139e4ff87c3104e130427385130e02238c46c88b8944b1c7402e811b0dda1ac437781c708be21dc8688bc310611a7634e82a490ef2bbc512833501ae0a9402e811b0dda163c2c68bcd0e3a27b45048b8b178621da5e6c05d02361bb42c68aef144a0cd447d80d7054a163c05787e120861f4c5e68877930625244cf8cb112e20bac14f82c900da2e9c4158a7f10ed2f36462843b23912bbe51288fb01ae0a9402e811b0dda26ec4a6863900b61634577881513da28240a889750c5e179c76c4aef930e0cd43f0904312ea0e2414f8ed9062a179c6964a2591f6035c152811b15de35cc0a8881f0e3a28945e18983129232c44b882eb066e0a7c164805f1a52044a5e1c05d02361bb42c686ef00322d325c5c0831a4d2d363bb86b10f861434548c6b10c721ddc02d8a90967b1ddc6fd4aef8b1e261c4a682eb1ae603ac512897507120cdc14f8ba71db229fc18a88770bce031453089a2944b00a488148fb8b920a9206bc2a501ae17561b68b4c8ba70bec1b685cf0ba617540cc915291e3163417f808102a231923f0c521192511ce40f9115010227b206bc2a500ba046c37686ef0d62172474985ef0b5211cc1bd88f101ae4342239c7e10fa611cc0eccdc303b123c62c085ef11fe17242d48e9308be071c1bd88fb11e2035e2c085ef11fe17242d48e930552129c7038abf0ea627b435680d720560b8247dc9bb130e23ec4e083f187e22e5247dc4a71c0e2afc38e87530cd21ab451248f1863a12447738960906326ec4c389c107e22f3223dc8f319a10a9602e8aef136e26fc31c89cb023627245d086b117161cc42c782a512a20614407880d06a220c2152c05d02361bb42f78aef139626dc4df89c9174218e43588b8b0e621bbc15b847b076223c44d388c3101e203411485bf06a60a94434447b80ba046c37685ef15de26dc4e589c90e621bbc4c588551e8e11ec4bc8b8f11f52ce615f866a9663428c598841f20d12cc68518795217e3b42577caef19a92cbe28687c6964726742bb891895df2bbc4af48f1964623c2592c1b721352bbe577896491db009c2e1c8ed0b852c8e21487d291e3161c2e288ff1f2a1f4c478917a95df046c8c74a99842605d223dc5870b8a1f846938553010e11ec09648fb94220aac2c088f10b5223ec06c8f0321c923fe3fe8c1520d1)))) (q (q (ReplayFast.packedGroup 6 0xd2c4564bc99dce264436589ae94c333844c049eb8dc6431223dd0fd13221b444dd40af88f602bc2f988471791173e1ef80b307b5038e77985ae815f17cc23d8a610b0e02bc0298d26815f02bc2f98a6108f636d42e785c513d63cfc071803f025e296a071c0390f56038c007865b225544be3668936a04714cc8114fb3936a2a6c4de42b3807612b47d940e380720acc071512b805600a4484876d095e468282cc6e920b11f4e8d2893c815f11ec2e285f30b0e29846da85cf0b4e1d8c3e98bd7015e00ec28d84ff0c5618b4246884b01fe055c0588d268fa71f4c23d5127855e0b72891c19b03dd3bce27f83fd1edd20fe3da8131107d39b60cb8ef2841b083473651218ff620ea7c9c64b1f25447e55f8e07204544664e1863b136944462268402a20725343628946a2030e743d5883c9a23067c6884f3996fe263a741cf3915521a02301c845160111ee301847b0b8a169c78f88051d0536e62c48db8a1fb1aec35f8994a1e70a440cc81f6832b19440ca86829dcf1ad435f898e945f29b4017881f047a1a0a47dc08505c520c617f901c88f728bc23d860311f617146108653100627ac2d4883102623b9c81748fb945e180c610847b1442200c87985c522de29842bd813511f511ee3d186530c06422c23d8a13007d23de301880311ed431e4da894f1c4224e2517c603100645bc5308e83025e116c22c8a2f218e44743f050f98da2263a87bc9c70d8a26d2773c679015d139688d8ee719062f9c51184e49dcf271c4e18ee71369173e42185ce96c72d8c4f18e3512d12d8e4bb8b63131143c632584271efe47925e2c149178943be36586cd125943ae0dd8ccca1cf411c19550c798da12cc7b7802b1f5d43160dd86a8a1830aac7c2835f04620cc247bc7ad11ed42fe3268ff2a1671cc44ae46759b3e19d438d50ad873a33f2772c7a71dc9429e7f583fd1fd92fa65f48900a12b1e9c38d508b8742373a83bcb09007d141628285090d49097e12f825b0d4d419e13082650d4d3fbe7f789a2a0cb104c0c1892ca0c7082c3a48714a00f3cac8035041932a1dcc4c9503b9a4226da819c207066140be7f68a9314621a9a805c26b0f6d40263b98ee6a00f34944c950018d561a9413487b69d6711347594fef8ee626827f6c6ab1dc61a927f5c50309fe1a927f4c42b20853f9e27c86329927324c4c84fdd9f6a2482611c6410e052846054862c8653252461189b8834f08fc0d3420d9422083410183289f9f25bc4b8897912ea37844bb4fbd850a126a7ddc64d0416382c38c4fa3803a07da500cfa314021a027dac91b123e378448c4f259e4a260a7d6ce8507713e8e342823f0d013e7e4b38f3b12bd2d7e5af89b29f3b0e6c41d4f9593921cc44db4f91929225444a78fbd128d3e2e01580290ed931de63b899e9eff19447cf461f8c3e0cc276ec5690aca024c2258edd1f3e003a14bc7f10fce097c14b428b851607d27bdc7650d013dbe2d78fb50b513d8e24583fb1f5134a6694894c9ebf25744b0871f12c53d6e0cd86889e93066c3414f4589ba10e25afc9af130224c44d886bd8d7a2d7a0d2c2b3034a00fa080c101133d3d063ab8c008ed300ac01487689cc300a40cf8a34914f0aac7818f0505ba067c040802e8c131824240c3a3107506961d181a48567120415980e11cc1069606f86070072182445384af034912063d5821109021964257871a9e7746444b241018202269a798cc5122153c968c689809e4706746b08d3583ee07cc12d81c4964f1fe45938d349e17132c7854f19930236cc48c4f0b90d221b442b889900ce0b2416682e703113c0639a818514713be66d78ef8814715e40514bb98dae2ee277bc2ff21593b66295906499eb1ef467a4b07900a3eb2131c805106e183401f82630e3644442698a931fde1aba3aec84d0eba2fbc7af48d590a223545838a5e82371acc08d40b788b202da143c2ab050d3b2609791209d1f043c83b4df98d6a3dda361c6c31d1d18761558df8802f0adc00b41b18c8a06c2302c61d0c093b1e42084e6970700b45c14ec58562447a760c00d21653aee32090c49d67003480044e9805213a2240c7ab090109f6147827c99eb1a2c67a4eaf853e460a741c57b232928865108f3e93c3201c4f04e578ff6431a729c64b1fb9373e4018fe6949f201c5274d6585de35921e5c3cb1d7532b64258dce982b196c65648f9909223e225dc65118290e0625d83809c9b00f47f648b9897622e2718c5511e1529263258a489c3f0fe47604533848214ca699c3011e311dee3a58d3283631dec0d8868e9b9301148d94d89a1a21fe26c3c4d30ecd359e6b0819d03ee07cc14481c49ac3065c7804d5b89b61a026abc197146534ee8d38ebd0e3123de54e883e820323dc4ce408b80a604040454d35853a1fdc50b82dc9a5b137c26b87f09a53251c38f894a97f7251c4928bfb1281346e11f901305b601540454d1984ce071268ac9c70eee272a683c03b2335340626f876c991b19446464cf5863a1dc44e24cf189ee338e266852899ab0ab47d14cd1a35a2402658c413133108e611b823905c132ae25385c70b4d326600580989927264c3c0899898fb43d44db4c7793421e044d34bf3846e08f41ef45cf8b9e2fca5e1ce93178631b62d390070b5d30ee0cd824280bb01b402e4c158ec206543434c0d833e1a1a5fbc98716aa) (ReplayFast.packedGroup 6 0x145e7f584b289171ffc201409180ee003a02dc58500b60064570405b860200642c2809109161ba402d8b31012602545b1851706da20fc007844b11e623fc8068add05b61fec054819903ca00bc1ec841d0f622c7424348f38b0a02445988b630a2e024c41f800f08960db404a801911e600fc14488511c3523ce01e84fb038a121c13e841d005d145e47985170f63025404980910916016c2c28b6301ca0c0400c87b116ce0a2413381ed04fa063c017800f083a12942258a8d08052d9e01f83af089e0d5c15583310416084c017800f083a31e23d8c39d007e113c5e1451791e6161424580910dd22cc404a80930dd60c0400c87631716003c28b818f192e2d9c1bd8b25007e1ec43058fcc8f631ec477e4bc38c162eb25c5c58516c62cc4048848b00b61ba400c800d08962a3458e8487083a3974017819904fa0c9c0e24b63860202040a78c64963b325c20184cd09ee12d2546c44b012a161400c87fb0ffe0fec773848709f62a4c13e8521169123ce04a80930b0a0c0400c88f30a2e112c24385210b0a0c045188c65029e20ca518c301010202a450c4517a0d2003c0c78b25007e113c24385171cba0b6a479c09501260244180801911e602a40a78a31007e20cc20e800f031e2c92518c03d1462003420e81c514af09f40174a31a0d240b2479cb3109161ba45b380950b0a0c0400c8c650102286420e91ad031e2c9401f85f711e5016e057805a91e714842438af50c5920fe0c782ad06da4392245c0950b0a122c41f88f3089e00fa479c585107e0a24699818f0126112c007448b812216141808019010a02040548a21235a23cc225848a944300340c78d6115a200fc2278fa891e746b420e8e5d005e0a3c47940918b0a0c0400c86e31f7223dc048803f08a220fc246848b010a46b427e84211ec62a5a048c6e3060200647dc8585012204d40a4800f18ca1134040848d0916135450cce5d155600ba47bc1bb051207d2244c4510a2e1222479c8f3038a07d2479c03d00720a240fa8a9307b120fe180801918ca1234245814f09aa20ce72e90ab005d018617882a300c11f86795817d0f6618ec58e8b33143e0aec1a887f910da14c42e046ef8c961b6c3404623902e136431a462189fa142431945dd8bba381a304d0a90ad117ce15582dd1e0a021c7f844e592a6085671a893c834b19347058687033e065c7fc84d1005d038e3258c5e818b269c65889b6815f03142f980af034a00f43d480e3042a20da0d2c0c5015e17cc5e381a4841b067c34141a58be6201460785a1007e04d40988a8d14ae16bc2c08f1e815f031405784ad01c617cc01e87a9042a17cc5e140e3895a1ea42f98a2d143216bc6898876815f0314057884b108606942f980e318da12bc4b2895512a6083401f87ab14e63d1c2d8871d0b524604708420d8be604bc10640e3900a17cc5468a570b02188479f845c815f211c4b180c5108e212c05781a50be6308451083830ca61e8c4f08cab08622d8c4aa895306721bbc7a38bdd140a1cc45d5895c81bb1b746fb40c58be6037407180c517162e92159c5b11b05031606e80c50be6303c159803e841b41bc2d440e381ba03142f98609181e28c45d240e18e5a1cbc43640dd92c2038c42588471b9e031407084e5130e0374106898281bb1c84057897d12d220142f989e111ee00fc09780dd14ae425c8628c8d2315139607188051096211c2f984e5107e23cc01f44e581c620144258847101217cc47b803f056604bc06e87e1151a295c3b78621212e3a4c24889630e42203c2728349191a36c2070c0e31096211c6e780c501c2037c01f862309fe3a4c2d88c7b100a031407180df007e038431184ff1d2616c422a800f1b9e211c4048c0b10662c5c646894c9817188c27f8c0b1d25391e49582f91225391639b8e449c0720244194df39be62f426e7c0c50be62d8c6078ba5056628c601f8a310a06458c52b85af1893160c6e146098be60e8c06f8e030c112d8e4218964818b17cc06285a1981e09ac5d2420d8e4217cc5898c4914d5038e40285f30b52038c72340c59086212c423820d12ca03144b189610e42257c32085a0818b25944028039007a17cc05789e11b9e02dc1c18f6f018a25644b189610e4230d45b18db117b23bcc19c91409b63441c49f4bd98c9642ea106c805015e210c4258847007217cc1d0908b1b621f843b786230876455c10689a1138226144dc86bb0d1a18dc3fa8bd90c8619147ae8f551726252c1a48b171e16278a106c847041a258a194c5831db908362f98039074236c4311843b2192211c42588430be6422c01c83a11b62188c21d915706520aac1065157938626f486489c68c4720142f9862314ad08362f98b13186a16c419a820c898305242604cd799ae01ba8aac7590fd523ce5c58a9d0fc10ace09a813101c6295a10ac4ad0ff623cc38d82b30012085277cc0cf02ba0c622b1cdaf0ac63be28a9c171037d45460678318a29b195c480514b833a1a228a4c231042d451e0ce82ff05b522de45b889a8e4b09dc39287c4a28343144c251338da21b4c496513183fa1c1a897c05f1ce544ae475912f136523ae36988eaa1fb43e44d986cb13293b9e0058ee69fbf192c7ef50f98d8a43e2862c97b16562602779c96b165625ba773c44b2019318e6318a349b6b0f6c1f090471cba0904084837e9a4f)) (q (ReplayFast.packedGroup 6 0x2d42b541db8376076c5e2803e8ceb01dc17d8675156a0b6c77a91050ffa425c75a854f152519d616a8c5e83ab051c33a81d48d3707941f1467586da3df426f8675021e432c5fa4675805e0a3c70d41d5828e0db417d81d50dba2fd433a82ab14f6137c419802f051e0f8c1ed80b102924414549827c8ceb075436e82fb06da416c16d46038ffe195432b809115b907560a381d5047e0674301876683ab0db417d82e3010229ec26f802f051e07dc05883e2828f21441b6806505f619d40ea86e10dba4574301814683ab201c428836d00ca0bec53d84df20f60b8c16e8aef10661ffc84b810b0d5607541f1467590a20db417d82af15ba0b6c03d823f005e180e26f8a7a8be7201c15690970ad5153e09c8bda8a9b194c01f90a71c2512d6325901c828f2fd468d876680cb051c1e584dd09be019425a865718bd13ce370829503dd12d60a383cb09ba134c00786550a990f2e17d8cbb1cba2e6a0a3c2fb055a0abc0a3800f079612d4279842709ba3824419808505aa17ca279c4b5028e0f2c15782ad0ffe003c17d8bab0ec60a5427984d309be44442ad808505aa3e8a279c4b5028e0f2c5d58763052a38243fe82af055a1ffc00782fb1cba20cc017808521e6007422691110d4a429c3e58602896b051c1e587fd055e0ab43ff800f05f6299c2798bab17ea19d43b38833047e02143b3828f03ee07bc00e81bb089a44443528feb0f6e02bc25a44f385f6109c26e8bf50ece20cc11f80850be5051e3fe82fb0dc21b8c36e84f309ba35f434d814717ea20cc042854f1715051e88381468d371b8c36e84dd08661b843b18ed315ee051c34d8085003a09f2279c4f30ceb134c15782ad0ba71ffc007854da12e100a279c6dd0dc61b8415782ab055a1ff417d8e5d0a9a1d8c5fa8767001e20cc1478085003a09f434f869b091619d435184b50bde174c27985a88d47441442883da8ceb1ff43ff80af108a12d465288368a9b397437182af055a1ff417d8147010e0214017801d051e09f40dd869f001e122c255803f0a9a3cd2301c3e3025636d22a6c54d029a0f6409c85648797051c16a82ad0ffa021c4f6808500fe194c17d800f0be60f2c017828f03ee007422691110e161a922f9c4dd083e00bc00e8ad287971ff43298ee5005a134c76a840322221a8c00e81f2828f194c1e586030ffa3b940a3901f0be5180e17d82dd15d614cc8be45f385f6404c7f08aeb0eda1e4476a414787960bec80986530e9627b4663875117e22b7417183f115de17cc157800f1d7a156c20f83f70cea1aac3d281d51dc6051c089813107b10f2e17d9013194e0f2c8c4860313da331c3a88bf105c6044c2f981e507b204c41d74ca78dba1b8417d90130f4e06ec68090130ca6331c3a88bf107e21abc6be855a87971b8436e918305f600fc3d2918913da331c1e58add01fe2bbc54182af001e12ac65351898dba1b8417d90131a0334048be876ca3070bec809814713da20cc680917d89ba156a8bdc80d13950a960158e07054945d62da89a6a2e31164201516fa08e0e641ef516d90a2297c1ee50ad909642b28b5c99d0d8a268a117c22f05310fee1fd800d005a13747fc5169810e00ba89cc9830d8224aa618c8471861344e689898096c7163400c8b629aa335440964f2382d206fa510c44b1441332e0be80011d5a0b1c07c8cca90630bfc00c86e9033a20c46b08f2315e20abc89c4257904e095c4154a79860229e28b1ca8d14da177c1b3881a9c0b136c7024db39b6625528aec81b0bbe313a8abca9d1072142441d514189ba154a89ec03d0759441e04389eca1cb258486fcb2b12b916862fc85a0985730ac4ce50c98b7a1cb440650c583020d4a236c01308d941be2da85ec93bf1fd415082a3000e277c43c878d0d1d41b64218eb10bba2062819c805157940b60be900d8a621fe2504ca09151916762dc859d097e20327ffc22f03e13fc63b787169edf20442d8853c96c7149c375848c941328245b14f6d8bb23da2643c521190d2d163aa8b449ec700a4105900e9d5714ac7554f5589aa136c3184f3f8b12352260fc5d7183d3c5e5458f0b810e3daa510c58500320bfc04a80931442003a77ec095012641dc0074ef3900e158409b8fec9dd701a42a14edd866a39c2605c2ad161a425c6054ed99ffe1aaa749cad71a7202545144dcf8ffa021c7754db18c5618cc085815691e714cc088865911e5282e29981110cb21a1c479c4db07f2437c01746fd884e156c299868687570bec1d544198a5639c44068541045a03e4264886910be009c44388cd11fa1bf420c806f057a282c47987f88833000c02384188dfb14ac2a084c90826101c39f8a0b00de011c02287f90dfa3b62505c5410992282c3d88856991b000c0228ed91bba2fa62768498834b2ebc6468b93001e109c0d28d48920324040288be89a6744f44c54d138c762612658c9551e2e2592655c331065604c47314c9787060cac1f2c3e512a531ee4cb8413136931e64c485b512f931b612f8af298cb17e431540ef901a204425f80ef2069302e09b8564971715ac2b2813717152f1e8218a0706592f0e15890329737465c0174b8ba00602642ab800b0bc210ca5b3c7331ed92d8e40d875317dd072651c87c51ece088c0e491b0963b17dc8364a8d9032205c1b28bee91e73864323873e8f63378c1508b9b0e7d) (q (ReplayFast.packedGroup 6 0x175c7fd86110c263ef2230c46108c615020e4c02503911de631c877896cb1b147bc46b3a0d233420bac5731b81039e3598f0081ab0ab40ba407f8f462d92007c07f001d023606a800e80eb01d4007405580aa003a02cc059001d014e029800e80830104007400b80160232072c00b01c9002600480e69fbb00240724099801202627e3c9391772265a7d4cc7912fd3e8e7948e709b6f15dc6db4dc18a56370255eca07157903fe08480ff0ce909b6108826c9e83042408382e082eb065c0ba4baf975e32240074d5f87c6357c1ee4adb9dca2b6a77fcd6100f60b7277ac19123453b660aa858d0c592b6e01f87a515b52c762c08b1c9dab1fcc40685390ccd3b4e26f83dd07b6042c11d802e9d7b424485a4d5f84ba41d257bcd9f15ee3b0c38940938126357a751cd5f0d2e024c86c4e81827240ba157c7ff055a0aba55fc02b17ea2afa73bc45919093876086823d05b20dda70bc3310c3e085a709c26703852e962fc8ba49c0b00ec0a685fb2031363e79289889afb04ac80c4c579fba248a5c5c7391c2d182e305879f17491eae3d487ab007d2c3e0688c5722260cb2527c1b9149d0abe1579097173521ce2b2856b171604dc801855885db2c3c2ec887305d9355e32a90a69a8335044a34d01873e0f7a663c979053e2542653ce05102d096e134825b0fd122f627681fd115622f401b85eb070132960aa885307c5306e3728f409817137c11f8c510eca1daa5edc28d073a0f825eccbef06de3f1a5e2c1550b1a18d25cec995132646d463f4b378bb22cda5cdced90d4922d617f88b48e830dd43a04b1588b22f62575c00d0ca2355a56ec68115a7109401748158c96067406e8a6d102a22d253dc651034129d63258b9c946328c41b9837514da2862518c8430ec128665f78eb08ec3206440d876117dd01ee03d800e88e311c486d460d8bfa1832039c3dd07c6097414c4043814a029c021807290b73a8c1658ead059e0a8c1a38e148ef31acc3bc8d8f0f85216601d913c8817216c20589fc907f0aac19847cd8a661f32281c7150a061c623e5cd7506591ebe13c86c9039907263598f010e6a07223b1c995132e263c6f089908ea70afc2a343ad86620cac09883ac8e832fd440c460d8c1a00fa351c64b15e23bfc341469f8a5615d473785411eae01a40318e768ceb084c3a046238f1a0e3c414461b885a41620c6c18d1ffe467a301c44d0be7107c24241bd807e06f410787a704d9174e2fd8e808a9b195c0de8caf0d4d12d632a84590957372c2fb8437a1b23bcc6e542d59ff641e20f3c1290c59076e3418681033e29d20ebc0870bb6155a0a3c8070c96038c5d7814681d3247c2bb89a280af2fbc3158eed102e13643b34051900e03a42b8856b1b9604dc2f785f9013219ec02b86e3100e15c4074856b1b9604dc005805105aa076c157800903ae201c2b5801b1b9604dc005805105aa0abc00481e30bce3344170830902ee31840d1802d046e10dc24384fb0c32186c01f84b10c1e0f7c133881d070609ac4158eb50e2e27244db8637223627ba0ebc8071b9615ac09b81e30bce201c0eb41dda1121c4c75484a1007d075e19a880119a2194c184836d193a320c4e540578ae203a4403867b1b9615ac09b800b00a20b5402b82af03c6179c0f28fa90ca6006c0ee81e703ae0b7483985090f5e00fc8058265066612ac72e84b483bb002c07488070cf615c46e5856b026e078c7d4801b03ca194c02882d500ae0abc2f38b15228a077483985090f5e00fc8058265066612d61f284b50aee256225ac82b124512ae2908c07080a46aa16ac1e30dbe28a40f28fa90d52006c0ee81d7216d076e403857101d215ac33d8dcb026e076c0f1c64b0db607920edc0090cf603a42b881e3047e122c0ed86e30ece137426c848483c7078c403857101d215ac02882af1b9604dc16a81db17ea1d8c0ab82e1102a14cc3118e0685ab0abc00483091201078e0058009100e15c4074856b1b9604dc33d81e300360b5436d848b0956137460d44ab80a20abc89d448b847e068a16ac1e50c963ea20f2c5051fd9078e15782fb0172076c3b181e18dba12d20edc8070ae203a42b58dcb026e194c8448eb5037611a20a3cc0b0be503a6229867a80ef0bec0a3807701d2003c156905481d311640a3807700ca016c05c80e91c163d1432982fb03b61e940f282a50d5e06e400784ab09160b6a0edc14700ee019402d80b901d2382c7a2865305f6078c0f282a50d4a1abc0dd81e103b600fc2c18b4c854b1ff416d41e5847e063c3b6800f09a6100a0f1c14700ee019402d80b901d2382c7a2865305f61c2c0f187fd080640ac16d41e38ca60bec0f182db091642e20f1c65305aa20020eac3990655051e17d80b901d220cc2698e0b00ca016c7a282fb224e0bec57785d305b9044e1cc803e81d300ac014836b0102432c3b640b985f60db40a386030cea07543a889ed0ea6053c152808116920b8c57782ab055e003c34f88451026044c05c83d91fea04c41d780e9095e425205cc28903ca078c2a6812f01711a7e1f183dd051207940f18e1d0a9919d61b682fb052a213c5458a63021621620eac2fb028e016c1b6806503aa404c86582dd15de361c7a282af20d2425c24541d580ca051c02d808114da3d1403b883f001e075442282fb0c060db433a8807212e100c2698a191462) (ReplayFast.packedGroup 6 0xb2429b8c351b9235145e6889b02f21b4c39889fd113a017c32183eb176a30c413c8cd9077a0e1404e8cda986326041f6897a979b1ec471a80af0dfa28f4115833f1022310c2658871113605e41f98d4a8dfb0cfc40885b110120bac1788fa91226162437e4b079d021fe24cdc5f9109644044cd49ab9096200c3d188388f632f343d8899b9096201458390da8f630cfc14f87b113360b2402f80af102216c470689aa979b212c2d04b7993461cc44ce499b90960adc1728cbf1022266c306839d05120f840aa91a4933716c442580af234a256c6dc897f9ce225623d8c5c3067e464a070c33f1c6a20442dd897f01c1170e057833f053e1ef471a88110e3a132c2e18efb0dee1cbc65b8b79147a0b2462180e1004e23f48d487b1053e25fc4cd853b00ce36623d8c72f09961ec44bf853b13352de642382b705ca32fc14a86e723361fa43d0803f073e31a24bfc4cb067e0a7c6758e1f0ff1170e2e18c31067e204471a84cb0f7a0a7c1758b2d0ff20b246218dab1d9605844368ecd0c8e1bfc18c8045000d170e618833f102238d4265871d108e02bc14f897f0ff218dc5e68ceb130a1c540fc8b790b860c4a5bcc29f067e211c71a871d18622f3440884cb015e25fc3fc8ceb130a2de44048fa90b6217f46cb4ceb8c921cbc6754bcd8f261e645e6898498630cfc40885b1108e02bc404829f23ee3ea44bf8597062a17e42bd8a5b070631943178c310a3e04a434e51f7867e204471a84cb053e0bac59682c9188608ac29d85c11c3e21b28d4c847210b17e4402857b235120e641c8837073a183277dc961108e1e4c6088383073a241c30681f91df620da675cceb0dfe421270fc5970a6205747574d979c3e275c6cb4b798e2e1c4c0fc87fb16f20c4a842c0c7063140b619f829f05d62cb4765902c9d0308ac84281788a0b141474051f58062033a8f9c6e11e29427e1758b170cc30b242d8909e82f319840bc43ed885a161c2ac43eb87d60fb2580c851160147c6146885302aa32941f08533211d47be01680290bc947b67258546a3d715dc49151e78d8224ea8f2cea9007d40fe177893a89d7110427584f10b3133be31f8ef085530aa481f8cee85530aa440b40f590be21b4447800707d2392a053c0f501f2029a8f1c0790ab12d0e3968b429bdb08f46f649ab935616d44d051e18c9a0b5c03d8e0b0d053ace290842b091d34767599068983b155c2a9808313da3072657c0851a3932ae0a6916e94070aac5d78213140619d23dcccaf0f7105c635581711735099e1958cab075a099c35351df805a137c14b51d9801e0b728ebc6550cae003a849c38d027e424a8e8c079017533d667a89be8ee326f44e387711385345668a89bca39f258c4b08b7d12bd47263c88714a38b10343354ec5807a06dc7624dab869e36ac6f750d586da357c16d4cfb871633ea52ecf7110ea394452e4d1d85be067c68e855905ba12ee213906885bf0b7c25d82e29b9301c40008dc88dfb3c744e744bb8ffe1bf4834437397e20dcc25d45e38ca2435225dc5e317e229b40cf84bb05c21ffc83491c1884e1a1a25dcbf1033e178c53685510d0e12ec86a4fe58bf23f927d2c02d0ebe3e920f1c80715ae161404a81e31b9546ee32b880089031834240803ea373066c0f851b58ca62f027f3c5bb10d92eb62fc8bad1fce40628d5c02f1ff618ac26a85529afb00ec6be51618b6a2562607c26b22c11f462fc87a10f3e1f4401f86330256303a1d0c839106e0e843064299829a0f741f0836905311a7e2da869e842b25344a38731042946a67d38a5a95a316d420c4a218896113c00c8571144202fc06080910296063c568803e8be7112c2f94fd98bee3f62283c5070f75468652589609f5b0e347d64fa79f4e15927e5c853052a3f2a5a1c72f172a292c6f28b42a33f3fec7744fcb8a4e3f2a623c5bb188d46765c286309bb337647fd519b8a3e06a2841c84717c6183441b4e65900e39922ffc5ff21053a6629584131d31466657a862a835321240d451958fd231c43dd519185263fea748c85314523a448c85083873e420a8c8ca29007e0a343f441e5831e13ca049c80721b2159404a809303c93bf622c845b100e3bf28c7c58d1d9d4636149802e907b183441e4f6d9eda04bc7ee4f6d9c2204bc0724e658af6116c2b24d01829a3402551c4db08651e2e551878b1cc9102e4268f6c83d7009426584c30816340c0f5518b88261b2c2b987f30cd62c840c1818502fa33cc4318869099613142a4846f00d600528c4ce850289460e3c58a54a2fb16242aa4f718bd63dc28a2c6390ff22e8415d880ea27b05544298a789c57198c71551278bce2efa889cc8f001d1b5636a8bd0a20f114c2f78dcaa1ab193c00744fb8a5200ec27d90d4886b05f421a8de2a1b7390c01f50a78dd62f8284bc4f5049621d2363c6c70e6a060469240338a56166c2cc8c8d019a00cc24c509183362fba83dc5fb012a319a83cc5bf1dd541d67ae90c910d22dec839ce511051416e5768df9115940ae39a8345030a37bc4f7501f8efe404e1c58828883310647374fff8546019c16544358fe61fdc21a440b9a6e19a4333817d08153fd636289629fe7195432b91ac9f7b382c0ed4f798afa3fca5e2c84b17893c060a686309b8301946fb4cd18b0212aa309c5890aae352403c44f98a5213e42fb856488c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff43ff82fd05321abc0df90a11d350a662c6815505fa188414c826b1c1d0a662c6815500b60bf401f829902722d34241863282cf41a42c5816699b70f8c11d807298e716340aa8c731d9d33668348167810a059a662c84b0bf218ba639c527219e47c423443f382aa016c17e885107e64352634c4531735310e0aa918e9863400c58682e08d6f1adc3194be38bee399247cc8f9007d2f6e8348efe97b3192c36d8f7897a7101479a4bcd8bf22782579c6e308a616140494ab38d0a1a243ff86510c9e1d9403d82e08163067417d82950dce35840fb81ef06d6432c4468d19003a02c4559436b85f61b9c0ce829503ee358472e836b0eae28d4344864f216e10ac048801c952f353c0cd8bf094d3194432791e2890b1b6c3258453152e121427e8436861f0c3c415425d8dbe2bcc12e8a6881b7160c7e640d18426082c06d80d1094a00ba5dbc03907592eb61e98b9783ea07dc0dc9028960f1a141fb8a3295ab16f46624ab1900622a251ec85307be1fbc0a68a3c83c7114c0f14a898afa10b45824a798a3e31cc3154a3d8a3e00fa4ebc5d70a7926b64258bac920f210c65386ee91fb1bac2938be10c1a30cc7e582950f3e00fc0a68d010a6618c2454c8470903420c5f1879f090122762f1855a91030a54440488d8dd2067416d87ff15aa41a2440c3011e1d1f36374901a8f630234017473f8b121bfe83886fd81060b5237dc3011ba1170e54286308b2f137c5cb88288aeb14944298bdb073e183401f863109be06a229dc6e7153d11fe0428f99033241c21f9cbd91d9d0e3e035857515d10e1676a87f88633107c2a942af8ffa0aba18accb710190c4e329874323910bbe209846e841b08cc5f74167883e15620b0cdbb04f503c6326820c81c341a41e540cf85f62ad204fc28f005d01362c38a88809300bc7fd8a8680631d943ac91da802f161c7674001813e259c000833f009a204415b8cc1002e0c4a000c33f009a20440e3800113ae310a000ce35067e2044265804904560a7c42f8e81111e1fe4067839101c200c40008ef8819f0cfc4088049120e2ac40ae8597006101361d8833f053e20440b382ef01e2310c18a8383044100c60248e3504560cfc40884cb10e222ac436889910be223c14f8189166646cc02680cf006204740b042ef809238d419f8811099608ac434816706320a7c15b885302aa005c74082ef0ff232fc53c8383120e2ac40ae859719e6170218cc33f1022005c8d2831398860bbe14f8049067e204471a84cb1d021fe411582c90a7603842e04017809238d4115833f1022132c00b829f08fe0cec1778c430df63b32070c0491c6a08ac19f8811099603847f342f19c2215ba166c155194a087628f8c710fde31cc3e64049853e0cfc1668bd3002e38d440884cb01f6087432e8049071e217c766888f110e0bc43fc86ff06260c6408e8045070a033a110c2b704410e3e14f833f1aba0e0c0b38bd3056e2cb4110ccbf12aa44f48d24049853e0cfc166881101f638d45e9853b00920e3c1108d5d063204742cb80cf111a22141f9438f809214ec07d84cb10be221c1f9421d853e0cfc166881101f62f4c10e853b00920e3c1f9c2f100e10e3e19f88111c6a132c04f829f1102221c444885f1bd608846ae89b706320e442cb80ce843b0cfc5e982f1053e38d465b86f7067e0b3410e895c870b39c4038421d867e204407d8e3509960a7c6f58de310be21c44478887115637248d985b5071d059e4b18017867e0a7c71a8811186a392426585c30a6e059c2dd801717a60b3442f8871110e22ac10e401782ce0cfc04f87bd186a39244088e35099616ec43888ab070a032c2cb889b10be221c2e185370e620a7c3fc8179038e005c81f89b70da6352c16483f307d6017c6e483ed176e26620b3c5c30a6e0cfc4088e35099639240b382ef2399059e0b38e350e620cfc4088e49186a1bf22e1c5c3013e1ef471a87311c920cfc61a881102ce1cfc4d380170dfb1bf40788eaf070a057473388a88dfb38d4398833f1022132c7248c35053e217c4388e81111e226c45587f903120e1402686fc8e7f059c71a8731067e20442658e49186a0a7c5b5856310e2222443d889b070a0e3c16482ef0312000437ec15d237d0e3e5b5833f102238d414f853b00ce1fe4067811d0df9059e19f809f102238d42658e49186a0a7c5e982cd05e203ec42f8871111e221c4558dc90a76019c3fc86fd12ce0e3c1c8816722a11bf64838ab123ea059a2e1c33f013e1ef44088e350996392461a829f1ce216ec4d3885f10e221b444388ab002e03845e982cd043b0bc46e440e1867e20442dd8e3509960a7c70f8b06813f0cfc404829f015e170c3d88e351022132c37e8a3d0592310c115885f10e2223c455809f1f52038461a8385008a08744bf80ce843b00c41c38161843a241a070c9ad1ce2268a04fc0af0b861ec437e833f1022310c71a84cb147a08ac01388fd10da14dc2e0809f130e0384816873e813f0cfc3d88811015e1bf4621829f1c6a132c51e822b0a6e170443888ab1136217c44382c900be30d43988dc9070a165c0b087f90af2027c0bc8f3d18610e1619f829f062a3abc127821c82c31ec471a80af0dfa28f4115833f1022310c14f84cb0a6e17042cb87f902c2031c19f80af0f621bf471a8a3d04562044621829f0996217c44388711156) (ReplayFast.packedGroup 6 0x27a089c39702252bee14a82fb07b520e6401884b215a390c41c87ad007d28fe42889f9147e17c411f8afa96832efc5298e0d0bf6400a47cc5d7005a23e42a984cf16813f86042907106d22412537ca6f1c3d2e0616c8556853305542c489d7170239740ef8299003d15d62ba8e5c9f8318e43c5905a89c316c42704e47852a3292418c19d04aa20c26e0c8470901369607c83529b471ba485f4d67974e2b0453f83b9076e3a141258d6a99fb1f1c3e2822b098a27f2662c0af12b52d461cd8c10935326a405789b6953315148d7806e85630ac454c4b35934a2c5c4be4aa194523f7a10bd067042d02e617d80b88c37194430d4137826e079a214c5530aae10a48bf4a638c963704707905e94af0a541ed8a631e2a04ac5144a2f99fa1832466d069175d1c366a485570aa601e4041842f0ca228ba35cc58b1541120640284808207040c723468589923b3208cc3b702320ef21fcc51f0a4a214c3ed8e5d14c604ac0a98a9314ad0f061a690e2873f050c1de42e78b06055466240b9833a37dc80e86850e3a13748348fe10842109c1fc808b003a38c46b385ad017225944ac8f2712b509566a590b681e7071c81c82550e3a03cc4d7818305ce16c41cf89bd0782267c426881d066a37bc38643c1903e0cd46f782cf0cd6017c59a439f89960b9c0c185b106921cf41638def059e0a84151866b00be03ec70a840510da267c2aa8007081215f44c8425581e616c44d7825503060b9c6f78e2084ab26bc19a8349137a38846d190d081e726bc0c182e7038e26ec35c827904aa130c81587af03a603cc07e8027119a0e7c7108d030fea18f42338e2b082d0e7e0e382e70306130c81587af01e627941cf40f3876203ca1cfc71d1b4a26f212ac9bb04f226bc0e386b90f921cc412a89bc81e739f4079425584f2060c17381c70b620ec43e38bd10e3a132c39a87af04aa2d44079d1bd059e39fc07981b5113e21b20d4c39d073e00fc1e085330351066e372842d0b0e149c6a6848f0336006a6a6c5871ff635327dec0811a9628d27dbd0431ad242443bd4c75860231d27d4c2951c35353e0cd8d4e9f430d2458b880f1f0216ec5e24f819ee22bfc43a4e87929601ac48e4e138cae1954048914c971709dc5c5426984223a1a0e1c03f0a3e17dc46e41c18382070c709826915493db624c8e4a9ea723dc01f4f4d880a3e82066c04501da03326a8c34319a513ee6a884d509f53d0670c866a9e7b105c3354f179ff61552130c26122a52a6e21d8a9a9e23193c7c042ad855a3d326adc7571ab5301645289dc93eb019c4fa44c1873e130247dc2fd11f5115622a8c0481730db405c881e954310b45348aa09e1f32dc4f14eff838a2a443cb87149df71cc48a24ef988a21474246412fa01a21b2093c127025e0302432c349059e37bc02f866b080a219212ec6df0f3209748434caba216147c2928cab007d3bce3be89dc9c830ff422a8e88989f0aac72045dd9dda17746274eaf90f2227c0d94e9b82963f0405d4e93825a055c7a988549a73425c434479b9a722efc52986df0f363bca59bcf17166d3a3e3ad881c9d0304e47db4e6791b221a254bc71f13012a263748d77151229b454b4e658c9a3ef271bc2ad2375241617f90aa8d2f201c34b89049c3f003c2ab4905a1622002409c81323ba27b22f8c36d1c6d0c9e19385f08d93195488846b98d721b2448246b9926e1ae44dd4e0f810a0bfc0ce82de9bb716c47064d45885e35126e8c5691d1e376a6e6c23b237108de0149155046e28d26c8c6871b221a22606c0870bc630340174ca190ea32826e4ce1d0d0d36ae3728d4e961b04dc5864b418cb61c62123c6bb048e1ddc7a18826848f2d5c35d824714b204944ee877714d6308c407880d01fa087c25e89fc848f1ddc3e28247168136663bb8dbb0f89365e4a18e3512d535766e5845b2031352e3278651012135163ab8688819f063c0674ced9e06187a675c0fd0b8133664db90cd137d330e8d282c6978b1cbc3968868969307642b44adb832e3732562c7fd158a06743b2912d1e8218c247ccffb228200ba446c35703a91abe8778ced126118964ce8573131d182e7fd91691ff917567fd8e0c8b371b8c3298ada8b330bec44645858d8226ea2b5c52b198502f60a480950179120e424860b11f110767b6856a87e702440ec80bc861f1614749845311b6436432b81d884b310142d29116845f096411742998b1617520dfc9a713923d2c4db40ef9e2209641ec407380e617bc03980af01de1e2424140ef8b1a23fa039c58d12b603bc47f807281df16340df896507e6204419a85d512b214ac15b83b10bce0a642cc859b12ce0c3c077407392b616340df896505fa0fcc40883350baa055402d86af23de01cc867896316fe10744ae40738a4e189403946af87e616340aa81bf12ca0bf4767862f1db2258c425852116fe259c4ae8dd7114e254a2eaccd91da10fce0df896507e6256c2da8b3112b10fce2c681550b623b3c05785ef11fe120a0dfc1bf0b1a0fca0dfc5d512b6059c4ac852b053a0db442889f90ec21d740df8d88890705542c684831cba0fcc883841d1f3d120e29085c70c5910762c6815505fa0b6c16e819f032e02445a4864f083a112c290840309a218b214cc84b05fa0554306839d07ba0cd472e8521170a2f120dfd069089a016c68e8155055a)) (q (ReplayFast.packedGroup 6 0x21da858c5c91f1d425e3f1803e9747149c5d14a9f8dce214c14a814d153e45ba6bfce5d0a4a23725cdc0d30b551e161fe8d7e856b210c3b08a19047a00b43c2864b10063d246c882b508612b0e3738ac28a2f201c5cd44d18b5e16a426885169c3f281c01f907720ce425a279c2951c3e13ca856c7eb08e21a02585c6e70fe246543f4826b04ca0cbc19580d90ffe2c2c5734be585224552127c65117c907f612781fca157193c21386809e93192c36e8f4896f72dec5254ac3833a2b0c33b8688a1430b7416d808b0d35425e43b8332a12b0f1415650938922169a848c0e512b6024234dc83f0c3e1a6a845c0390d3607527e3c5f50c0200fa753c5a722ee16b21e3ccff17ae0f1c2d44e7d8cae195403c4a878b162a1a5e0c657178138f6298886c952f261c54b89849b5744cc49b86d713293536421883a986f30ac4d14c218b6a202c61b4a559f8e2482517c7991749241e4018ee5184120ee4018a2f10751e1636d864b120d1e0e2fc8be31426422c01f40af8f46200c4218e3d015e3a9a3acc6411cfa1e1235cc6410f0629520cdc6b9033635343ac8daa957b20142fc857b0aca2af46a483fd0bca3fea843c6e90d113d462da852b1ea1420e34086870dd223a283cc7d3227a32fa4d6c1550b0626b282cccbf10960e741448e2585ca38943e94aa195262a82187c6df061d30163258c04a07f1f1426287c69fbb05442e5862c850317142d3416182c20a020e4c021039127ce32c89f299970a8466540578eba015a0d2c64d0349295e3708a56975b11645d64e2b8fea38aa522c57d1489298e36e8a62976f00a45db4fbb805a447a068c31701a1091e39082469d7b43ac75e4d09900e34222f2c0291f75163e2c785e48013163c004495b8b1e3f72072c58f01c912c62c784b0896f163c25b45ad8b5a256a2d4c5a912b521de43b895aa05746dc4ad44a98952256a2e6c5cd12b517462e8895a8b47168c4ad40d381a6256a06cc0d912b5037e06f895a8947128c4ad45f58bea256a2f7c5ef12b5172e2e5895a8b9317244ad45c78b8e256a2e2c5c512b512b6256895a8c0318044ad449f893e256a257c4af12b5129e253895a9c831954403800d08b22e6a2cbc7bd139900ce2da803289af135c2cb4a2185fe288252bc2fb14ad2eb632c8e40879f0f3c5d64c8d8b6a3232522c167148935461a08d50861f2bcc18742cd90a60b32174c2e92125346e175902a98c715dc83c41dd8ca60772176c84d05d92ede1208d1a8093161c0244b15900e2c52573c6e718c51f4617c8ae684430bac11041d583aa2eda3e7c7cf0fa140b626b91de9afb04e46be481585fe205277cc02d21810a6617e829888ab196422a4ef58dbe3be2684c6551a112236155888c91fb212447e4ec580723b12680c84b1a0117ce2be85f29da714cc76944cf8ca23bd21fdc4cf07f5307e2c38c1e90670bec4194c878b0e321a80ec65120b13b963298ee4a037194c84a483185fe20c23a7c5e116dd05e6115817881e31d3c07840d58ca20352527c657149d39de4038e7698172a2c60550198f26259a06ec64b01b911c61fb84709a0b108468245a78b4e256a2d5c5ab12b516be2d7895a8d731ae4216858b160a1d9280bc6bb0d1d40362a984052061387e0f8830100392c360c791a29547003c70f8aa30ab123d64bb88f51369098e58690ae815f02bc32982628f27211c3c98ba49f33270c4da89c7134a31ec4ff4f89a1a21c0c49a89b11c42252a068c71501a21c4a77bd081216930863068c209dbf211c31840698aee15042a180691c292c3685184db1dbe3e6477b8f03202d1a864c58d2310510ffe3fd8c0f0ade0ffc350845c89f7215427d4a45a0d223fc2258b0d1489384e6e58b0d21b130163ff8e128d3705ac8a446958d36357a0fecc0503f907a60f486949daf076472b4a61925629844c249f78a1213f4316441d84160cac19787ff140e45944fb83fd0839137e26f914093e71c4c4ed84a5160a00ba24ac7ab1cc50ac632d82b08927125424989f286332fc418c48b99172155a6eac9e90759362e0c18e21177a0b1c07c8b66862f196c7c4421b87123b5c1da888b13fa086c18b44478c7a111a33bc5e30cee375244ec58b1b150dce1b9842f11393b8636981d29c5b1fcc7164edf810a44526d4c64f23811e8642084808e230a8c00344ff86ae0aac17082dd05f6068a178c65b0cb21c4428084ff05e220fa397c72f1b51120e4028849090618343d08ede890721244028ee109053ff615580e281ef15cc1758021068e345c03682cf0fee0a8415185450a86104c20380f710ae0ef444b8279031107ae175902b0ae6104c8c58db70a8a2ecc03381eb11d92ade4038ab69fcf3a141dd4e6784162fba726d0b10ac9390e65b8f46967333cc3fc82a31c2a2ce42a24d678a4e16046d84bb18af60b52573c57915cd1b5613c8d0303062ec436a4d4f8712359a214c2e105ba06748e14319863210a2670c6e91a9d0976293884704b9315618c8e1e983b022c73948b9983a01e230cc7e90c321faa1bec0e70d76338438f89ff0e021f143bc811b06fa22e23d8c02d0056162416a470590a6315487d453b852a14ea323c5270dca1f9a250c6c11d7619043c58a4b172a049446040d18422082c068803f094239343d844978e061c1432384bd09da399c24b409f90a2297c8b683db02a6) (q (ReplayFast.packedGroup 6 0x212c000895307360f741f0883d04de05bc3b78b2e823b047402787d3197e20a4415876f0eee179c12b895e86bb00bc15cc0d90b51095e36e85831cee201c66681b91691047602789cf11aa25941c1804f127a1f4c4e783b1197e0b940aa811d0002254c15c83dd15560f64425828912ce2d5c612882704ae25843b7877d1182045401f82ef1ea21cfc4ac42ef9ab60b0e25682c18c02169a15cc9650f7a013c3e989cf066a411c407871d22b2193415c89591ce233142538b6d12cd0ae62c481bc843b411c04f41f38c5a14a427b89f70e2d06f61ac835b05a9047609287d3139e05544b28383127a0ec417280011c92254c08e8967072a331442588bf188e0f744fe84b9208d04764b2893d1c9200040928cbf038e273c1d8811d1b7605841c9887d115d04764128965127a00044a981250bce1f4c4e781550706002c4ab86d10f7a013c1d882e50f8a1f1c38e91590a1e23041228253023a0f6419a904710221ec42d889591ce206a208ec50d12ca24f400089530fa6273c0aa800b12ae1b440278cbf051e05bc08e895f202e1a4c3f985830c5a1cfc2d8846112b1047632686dd023905be19a83d32339047634c811d007e1e940688713065a1ff47f5411d987a02de2c184b4809f002c4ab893d0fa6273c172895d0d9605bc0de8963043a259c0aa80b707060f741ec885104de25943988deb009e20943e2404f92ca1cc436587c90a2207cc12b82c305820ae41a88ebf0cd221a408e81210fe6013c70c40b78fa6273c0aa81bd12c608744b3816f0016255c4ae86cb197e02dc4288e1b04de0a3c5f7881d0e3a1f2428685c2816f08744b3882b0bce06f44b1895d12ca1cc410e8f9f12ce05bc3e9893d139e31fc4b082ef022a38d42c18807016e254c6e5856903b2116c089869885df06f44b1821d12ce24f4005895712ba25946f58cbf038e273c1d888290efe29fc43a88af13ba1cc436581610f9214444fe8351101d08764e782ef12ca21140de896302de1f4c65f88391c360a3c5f7821c85df06f44b1816f12ba1f4c49e89cf05ca20240aa884b07ba0e6c0f9833f12a506f63e982e502de273c7238cbe8353129c2d3416f927a1f4c4e7833502de06f44b1822102aa06a44b382e712ca2e140aa8a7d0bce0e9a173c85314be0dc41ae8a8b1ba61494882908f1fee1c120d4c7d3139e055482c860d1f92147c0d48ede837b05bc00587bd0dda273c0de8a5f06de374c41c8967139e21443e98155001632fc2c185611c0a18bc28c803f0bce0a2453e8e24837b0cd40f9895c82df0cd44ae816f037a258c0f989cf1ba608764af89cf10a21f4c4e781550b060b9c3178c1312cd06f63e989cf197e06f43ad852514bd06f665f89cf052a24f43e9896504420554429821d0226027a0b7c7d3139e05544ae8cbf139e0b941778289037607bc814816f06fe06f4712437f807200f4403902e837b273c65f8289007200f419a8851078625940de8b3312c10bbe19a895d139e0bbc428885312ca30244b142ef879e0044005895712ba1b2c3e98cbf139e0dfc83c8295043a0e0c01f85ff0272259c1e884770c6236e428682ef12b111de2998acd0fd10f4609c813505ca15c42b980bd12b2201c7198e7d10010f3e65f89cf05ca23dc1e78b97052a0f441bfc00b0fa611a42c18d5c83e730244b24127812a05245a681270bea04ea0dbc4ad0e25027e000895280171f4c65f8019139e0b940aa858d109e07cc061800b0a42027c0db8967109638941ee828f021a411c1bf41b783e6146c427800b197e00644e7858d15c205541728823036e2bcc04a895f007e0a2423b41b7997e273c172884f001607cc290809f0a3600642c68ae1215206ec0db8f9f148607620f9c7d3109e002c65f8019139e1634570815505ca1a544b381f30c360a240dd81b707c2257c0ec88511e76290e2258d048c3711a42c6801902aa030c76c8633021e214457981c51f3e186c7c141f383e62bcc4af46958fa6273c82c860d1f9907ce2c6801902aa030c23b828f0ac23cec3748eb3091a07cc247802f03220fdc03a456190a22fbc31a447783ea0f8437488511e75002e2c682e5197e00644e7815501862b8409a8af312be11dc34a8a43091a121c00589670dd217dc2348f3b15260a2442890c30ac11a5665f89cf05ca148428d803f1f920a244b38a930ac307d40f686e91bda3cec42886948017163400c8ed9091a121c08785510dd2002c57a4477997e00642c682e5139e0554570813515e6257c225844f0ac2076401f8a931f920a24592896703ea064423b8f3b10a218ca427c7d3197e273c83c878916c63a04440475b909e0a5476d875b1516297c63a510181b216b2670d12716ad2a2615b8cbe84032f6410047cd99ea272222ec113065908062be87cd0c360fb43748f790c9e46b42b485e7230e2a2430d83ed0dd23de432791ad085a364c2d8820114b645ea100c42d1b261c746708ffa83cf11a422e8529007e079c2b340d5801e075c06a820105a943ee2e485a6969716c45a585c8a1df21dc2d450eb871635aa778cef10f1d438e01680290b1d436e32a9170a1ab11745548da90ab2067c7ba4d5b8b8e172c0174ac782221b646868d5b158d433e0a68a288a77214c29d50c181ca014a62ec5c70b9646344298c710fe2044c62e50bf8a3e180431850b581be17d42d44ad395a6) (ReplayFast.packedGroup 6 0x3612176c2a10e210aa60ec8b8883cf0d1c5b3412d82fa14c2086c8071b9615a422c8bc103b1022632c84a50e25020e25385ad00f317fc06f903c807b036453640098012210c84240098bb202242c4803d00122134293863502a22a2c40b4009807a022400485d91b1a364c20f807901061d3c0178589025a27b432d82090e321c5428184b10bde2efc2d48d0721fd002604485d91b1a00f46c9841f00f2020c3a7858903ce0f1c004810c83cf00bc5039043040e27dc19585ef10b212cc2d3412d85522a1c4099044807b00f4044858905d900f604485890bb200f46c68ce7010604b46b989ed03ce2fb41bb823306323cfc32687190a0612c429485ef0c5a1c9c2d443199b3e3c8438c412d811217646c6805f007a002c0968bdd06e602242ec812d07ca00f467384051b1a017c18c842f0b12328c2d285e717c6201c2948a110ad10c665ee800b21ba44a4164833717aa31fc4c2412d8bb2022467384050b1204b4182c96112c627fc4ae42d38bde07f212cc76f1bf507f66d085a683cf17646b990430b1222e410988f8825b154c386842f0cf24112044c5d903ce161c044884d0a4e04b431a81091a8502260f38587007a002c2ec8f6b00be35d4086808917ba0dcc5ee800b1bf6328c2f38bbf1a7e348c164833712a504366bb8d93083e10143a79117021a0f9464e91270b4904368218a070fa637fc40f40899aea07f4086836501120c620fecd730cea00a418c41e783ce15ec17641e78bb207f40f38f6b0af6154c12c8d690c9a1d2c6a4842f021a00bc11987190a0612c212cc55300be007401e83050016096419a810d1eea0224219902917da46d43768d35127a0b3c8bc895c84b343f401e8553080a0074182800b1ae6207c38e8ec3001a0fdc0d388730ffa201c3768d35127a09644c589b71332272436a893a84b3475466f85e7106a159c587900283cf00f400585d904b23dac2bd805f0aa610bc0f3833520862f741f282c905a625420f3c259007a3dac6ba81e707ca00f45ee8f6b00be002c169837392a2262c674897885a715ec2d28c9d17c6201c2f38dd083cf17642bd8553085e35245e38a0710b2038c30f81e684b3176487e857b0aa610144ae89611ebe32420fec03d0bb23dac2f78d750b51055e0fe8a2a807b00f470385e1215e055a0c0c72b0301055e0ab803d1c0e17841ba884320da13642bd812c82af00f4703874f007a09642058e070ea217841b9837506c63dac70e82d302ad21f64038e36878f0f1c2ab42598eba00f41b183e51c0e17841b9887d0af609642a9487d807a3dac40382d310f900f62ec803c909f12c438d403d909e3ae401e455d8cd22d7a01ec03d0aba021447b455d807a157447b4a1d8b5a33fc2d448f78bb2161c2ab455d810e00f43a7802f0afa17646c98c55083e41a447b89f7166e00f42ae85d91b26101488b8b41148d27de1038bc303aa256a47bc5d91b261d3c017857d0bde0f1c5e185a71b862c745eb43c79d4e0f1c2a9403d8bb200f243ed1d7100100f601e884f9e1635ca01eceb9007906060c0866889ab2b0468f88268953135427c42c1801a187407280391896075210ec4a9058100f62bd8b370aa610144279117215e213c2bd85531ed6021c59b801d103e137c76187d3001a0fdc11f823b10e61ff44038b750dda07c40e29187007a00e42f3821d2091213e7b5808720990dce70383630ebe10bc1b98dc90ab51ee6537802e82af15ec2a98a6f1b3e196c6478713100e1ee4683815713ed2126644911305c120f67d38b88903b05542c489d68fff247c4ff891c8fa71d9c0178bf10aae043440f47b7a0163672364c41f0d91140640b881b0482169c50e85a881ff147c0068a07182a28b410980ff06b6140470086308f63003460a8a2d005612c23adc6e722951cfe04380dd0dba2eac2178427005e003c0dc8dcc8e0b192c36d8c688793054c1e48f3083df171c6ad8e5d05261d2471183e283db07b40f786eb00391bf68349055001d1a763ff865b0cb2476234acd3b1d4e0b8a30dd00b0f6e0994627460986ae06dc7548113007e037c54145ff81b2170c60a88768b8712bc32c87128b47195c5dd45619b46080228dc4a71d11095e3ff865910ee0cc2099c1b7094e3fe42d685a70266095a28cc20b22ca044c2d1904e8a1f192c5cf44c18b063aa417344778b060b9a230c6530dba1c4c23b913f08c23d247fd44778ca61a02230c5890aae3d2437e4191832206e40f743d3832206e415843d18b0611a405b880716910f3e1478359041630ea1e1d1a7007e17d42d342ef895a179417743a7806a17b21cecea90ca60c5c38984ad095e129c089803f208e30f21cac77f1de506de32987a5036d0dfe2f385a686e33c9c40685ef0b62372c2d3862d08b6338a1b7c71320c6129c01742e788d21822166c6670cda18fc11491b084f7201c0498efd0ad1095e01f820f203508863bf827a843b1364294411d851e090470d404f895a169a005c9cf197e0b943e9804f0016258c14a86e7023a259c42484c1043a1d543ab8db5073a0b3401f421d90920a5478a8c710d3905be3258aca823b04744b28cbf009e002c4b189cf052a24f43e982e5194a14ec10e411d904632fc0058963139e0a5449e87d305ca08840aa82e71949002e3e989cf02aa002c4ab86d1009e24f4172811d12ce416446a89650c1a)))) (q (q (ReplayFast.packedGroup 6 0x26fc3e1868d0ef20f9a0abc011131603dc22f8009056e08fc036c9bf139233d44e289b70c761c7c36289ef222e33640ad81c9211a1a343bc8187116e379a008c0f708be00241e3801121a2273418e8157152e30dc69489cf00da258438f8827105211cc80f89af071a071c347878b1ad621e4757852b149a0014176406d939a0c7486889b3137601b48748829086a2a540e3878b071a3aba0abc00901ee0f1c008830b08be074c0ab81c7063a273486883a1049a26c44dc894b13de43340be811b0cce23143bc840d088206cc45188d6849b0c744e690d106fa26044d787c3104e29646cc8d47114a1c0c392824d0d1d0df618e84a3130625041be852b0789128e18e849f9052407c1c684878f8627fc54784151941074e185831d139a43444c389c1134626cc4a689bb139e209c21a90310f661c0c3808a95117900462c0830b08be114c132912b02ae2a5c61b8d29198201b423989b1126a1cd4399827903061ebc0e981ab0022127c3b78df50a1a121c202866b1e3618fc31e89f4893f26c440386a9105e3ad43358ea31d0e216a239c7730e3e1c8c63f901f224a0e343e38a8f194101b689589c1136624dc395863b030610d47ff866b1c2a01b442d4157a25643b466083a102ae26144d8894b126a3f0c68d8e210306371420687f50c7e27d416541578ee62fec3e28a6104ee449421a815684cb114c2c089e1149e1b8c2fd8469096a43644f58a071c2209947318332878f3d7c00480f7047e0c744e6896321a2117c00483c7134226c44dc86670f8623143bc841507cd0f1e63f83831e2607e4611895e847f0d8c15583c717ea08fc73982db06ea02b456b423f878e2fd41b182ab0d3608fc845802f1b0e148426e82b9180e256c37181a2878f3e3c546861113c10f166f187b302ad0f0e3628b55199e057c0ab43a1878e2682160c36305562fbc2e4902313ee0b040488374868b238c24f431f85560d8c7c78e671ba90bae4038e4c84e31fe43ee8a3a8463160c08641eba0d2038a0d0c51109961f2207bc0f712cd05ae2f783a081ef25540b583e503d606843a5816b12c60c84175838b071a00244ac89570ae6209c2f4886f13ba21d444a80f7078a3e3a07bc6d102ea002c49e80f710d209c467e834504610bae326874b0ede1ddc38a8f6317de0c7c6b44231905a0ef20d0c16b12c607ac11883e508160684168c57312ad068620590fd07160e344ae8957082606842f783a1104e257c6b58639230508c60b583e5001207ac4b1816b071a1dbc3bb839512b225744ab857312be194c4038f6317260f0c49e846b01ee346c4fe41a18a5611ac41391af0bd221d41388b670f8905ae4b181eb00120bac414864d0e961dbc3bb87130e2a44fc6b1868102ee08c40b58bef1ad20c7c0d089710de606745968d3e8343038c28782d103410c7e18f80e312bd11be81585a885d70bac41444479b8e1f1a1d0c5c90ca6111c7b183a0888f1e9c3d2803f01be16ac253870b20890bae4b1800903d625644ae90fd05d63dc415c84af094e1724237844712ad11be82f89d30016381c8348472888f3a143be87770776111c46888cf08dd111e3e087bf1796111c590446f90c63f9c20985730f821efc13c846f164239d400a80631a6d127e5b382f488d714ac20a8dbe85eb144c13887c885d71df43bf887911a6219c1ca888310ea1ddc87e849f05ea0bdc175801512ae42942b98e590a5611ac6b88a98893f43f44ab8573082639642958175235e27f45b38e6b1a490f0e2f783a18b9243ec25384af208600bc87780d90ce90c86326874b05de172419083c3094e410a1b9c5ef0b920ae42d484a701b2410c6b941eb92c207ac4b343218b92207a0f5c1eb0642258a1a3c5b71dd50c863b98dfa857317bc87d41eb8012258c19089c5130a264c88789a10da207ac4d882b90a5605d47b8901f068e252c4e780f720a621bc43c8271115a22541a283bd028636dc71f840705d90d1e00482b91ee20f147c78ffd0e3a29b418e8cc901d61f142f4827083d7002419089a112c6264c3688985138a20241a3894b01ee346c0f581751ee2414c4fe901f13b90d1e00483211342258c4c986d1221e0dcc2958f0d1a5e16c402f8f8f1ce61c740bb8d2486430c844b342b98bde0ae2190c96306421b444ab432192c614a41a3800912b20c844ab43238a2637d2190c00916ae179c15c8b570bd21dcc6bd893d0742255215cc5c90572207c2d385a920860d9c1908323227e037c24f84a301c600fc8778651099e1bcc50043c7985626744a2863b13de06140be8156868f258c185800905560dcc2949163078e17844c589a7133215cc0ba83c51f1e038c67a89bf0e4a19041a38a768bc3255c20587730ae605d41e28b5718fe3e3c7fe85eb0bd20e0c38e8a6d1e261f1407581f904e2308c4c1452992c6102c86f8956881700244ac437385560d8c00485ef0b9242c42d385a909a600f43b38fbb047e022c16d858306e50e865ab8c7f024a1dcc1d042b9857229b21e3c3630d6236ac23d8aeb102a067406e8c1d0c3900f601e90b0878b2fbc5a5819f225d0e8680f80f70e4a22b20abcb5718fe1dcc7a1812502ad0dde4ab896312c22cac4ac4375878a022c30e4373957e0d8c40f800906e602cc31684d90a5213dc87d43739e120f148774365900644743d683a0868f1c74536870301d6) (ReplayFast.packedGroup 6 0x27d471682ca80bb032402e40af802217f4763405d80ba015c0088843198a00240578793139a05c45ee88051cb62e9424a876f04ee1fe4295854f133a2a6c4cf427792ba18e44af417190862822057c05d00ae0044662800921a202bc06bcbdd146e2562057c01100ba434402b893d198a00243d089590a5605c43fc89cd12ba0a8c7af80d712bd017600880af04ee254c02b8bdd1a9a2a7449e89cf10863314205852b0bf22e942d08b99181e0e946338d7d0b061fe46898337165a0b246d98f1900ba1ffa13bc84306ca353211ac7b51425056e32980ed855e2002065c2ab0612428202bc057019315c40088805108617e441e40c78c9a1e8c03f80dd0e2a098475b83fd03d5015e02b8a310021015e008884300ae02d62ee85df1dd9015e4ae895500223314205875d10861d0411a895320da1c7405a80570a563c342a1896319de15042358ddd0d8a103407680cb0192031c42b827718520d1202bc0110bf2015a05ac011198a102c3ae88430e8208d44a9906d0e3a0adc2f380570a563c342a0846b081a258c3628f4312c21b14677863b16aa3bc444b88e30a26056a02bc011198a102c295875d10861d0411a895320da0adc2d885b70b6630b440d802d09b20cd402b8631027a0d8c4b1896113aa417c5aa8ccf016a05dc14e8f9686c733bc1de896312c209e413b91b116a908d68368843198a0d8c155881b17de08d48118f13107e0e8c4ad90c0857f1e4415f432381ba0abc07142bf900e3f7a106c20d0f6618ec21a8cf30ff20a8c70a8545057e43820c0c63b03010836506820c86431d2c40b8a510222193438a871304660ea218fc36310310bd68e289de8573103c20383a0841b1ecc43441718a5616dc71d41578a2a360207bc4131cf1004600880f7047e08343ae8745109a3bbc3268a51102e05c45f6815717dd099e38c84b1047a282a106c011041a08fc3ae80091dde2f744ae89590ad6257a106c01101ee1d143c886530e2a05c64268f69041a457207bc96701ee05c41f2915e847f21342e485ef0a0103de0b88011109a08fc3aa80f6847f08fc004875d17ba25744ac8b1112c108fe403884d0eba17242f782b90b52099c3c2823f1b95099e5f68e8e847f31242b741719dde00420abc23d0a061c6450584b081ef1b643258ca714e900f64d0863b1339004607b8011007a055c0b883e512ce258c0fcca5912bd05c6326874b0b0235bc36d8453100e12143d2877b096a019c21584b11a75055e07b801102ae00f41f2866e82af160436d84530c9612aa01ec01101ee00f43a5864d047e0c7c17a8d07092a0c8c190874b0b02055c6b48bef0bbe41843fe841c82af1934821836708563e944ad8606807b259c01e817101ee117c4b18955063a257c35d914312c2249c8e78ebb18fe37d413c84f1071a40fc650403d92ce25544b18171038e00f4004895912be1aec8a18961239e27ec63f84f1203e0e346b58eaf0a5600140ab417181ee160400886db090a12d42158a07208605c201ec0f70022117c1b1803d055605c44b38955063a258c4af86bb14b2414c4b08c97071a0e2c3208b7d03f221e438483ef14e105c636d84530c96201c132817104cd0c8e326874b0dd230047db42f58c9a1d2c7b1871517de420c7f48d68847f0044326874b063e03dc36d86ef0ef610ac21090431f6e281c4748dd482af407c4b0893d10f20bb4526403d8b920aac1b1803d21620cb430f861d0ebe2a0442c800d096616aa012cf7115fe407c757401181ee0044012823f1316273c172905f13aa23c457989ed1a46055a11fc02500220b944b180f712ce002c82f89d306462bcc4f6895f0eee055e6fd82ab06c63e3c1be82da804b00944aa40678bde1592012c967004a03dc4b183e51946179c52c89e112bd00964b3801106e603dc1e3896308be019c4ae8009203e414c7b8887511c621e444f844912be256431c8bfd0a56009411f87f880cf257407b801104ca2adc2298963078e00241b9901f20a63dc443a88e313ba222c185845f02ae1dbc413893d00ce25620abc6531d6a06ac1308715201e1c6c38e80eb09220bd40ab852b082a16cc8f643c78b021ac44e684530ca612aa1ddc3bb1ee60ee2012c87502d600941a243a19de221a21bec19917dd0c8e82f88f113a508fe11f80230645093681f844682d7277443a89fd16ce10545e740679a361b14345816b0a56414c4ee887f10f2235c222824d0fea34dc68b8fff00ce27f433185b30a8d093629587f905da10341fa866b0b221d4a11fc1650365079e43a8d8b1d5e3d9c0f38e7e82af24bc64f87ae802303dc004801100db055c4c589c5134e27244db89790e3e18ec11f806d198e25448e98337222e27bc02e82c880db262c15b89b71392271422f911700da2d94202850d180e4234371893a847f27244e2898b08be1dbc67a8775039224ec4db89c90d8a271431d871f222e27bc206841502f608fc5e841c988a6072211fc51303a71e3c47141c993d611a44f0415782ae3fd40e4897d1a3e26144c38a9712d2117c63f8dbd0722121a0e4c45f030e074c11f89731fb613540e485a4847f1c7c3b9849e83a725d45d3831d12ea13540e4c5e713c1061e7f78aac82b71f245e88277030d055e4c0903b0e51004607b845f001200444e289a7139226dc362871f0c76055c4a88e21222e24ec20a826519ea)) (q (ReplayFast.packedGroup 6 0x1e2c1c68d6b03ce00940e382f481930044084893d06fa3fd400489cf019215cc12689e516fe25ec63c8372849b261c0888e5f06e50426084824d001226d466285b5101a266c65b424d802204241be8cc50b6a2dfc4b14035905204942b980351b76094c3e390170d2641bc2214109802204240b54215806a36ec126416b80123e7a073c009139a34544e389cb137a20a47d9882701ce3ddc09284f110c205aa084c95d0016004408490fd042a0df40648571022219ec398815506e10426005895d042a0044138837306fa16d45bf8109078a24da138c21500220dcc1be80c90b6a0f1c18a4215801200441d88f91129e251c881894d0e6209c44a18b7f0b7a16fc692880f045208541a942718012251c4a78011129a2dfc11fc5b506e503266f583f50fea03220acce29196d03263f9863f0c7a2b5406440118022256203cc0eb188e0d4462885ef102201e418f401192ba00440ac81b3998a16d40c2c793062905660048011198a211c3c9893d138612047558976804703646288078802300444ae40158bde16042938bf90c5a16a44298c9a80231ef4008893d03662f2401180150c722f240ac82d1047d05660058434802b26442b98413002a1fcc31f863d1a5e14b46f589f4804700245e487bd132e31ec4de8639002b15cc5a9818302fa061413887f7231633cc011886311c6056473d80fd1c7e00520d9c01107de24f419e837d12ce0ffc00884351bd62dac1e2895f15da37e443888a103662fac21d8b63124d0ffe4e78a890f122d8c4408e8122790fd621a823e85eb002431c89391faa0bd219ec93d0022002c19e83ef8d6a257a19ec37d12ce10d46f58b6b078a0cf42bb891b121618e43c58aed1bf221c46d388a1122606cc59f8c3286cf16042938bf90c6a1814234433d9bd62dac21a823f0fe61fd431c8ad51c4e0d9c48d423f9bd62dac4618b3910d100464ac8009002208fc49e800b067a15cc18783c3132e263c49683c58d9a060c21a8deb16d6393c7ff88691c2a3d0219ec93d00160044187823f07861abc19e80010b06026c3de8ad10bde04344a9433d801226d44cb8c7b086a0cf21e1c8070f221b8477285a307a10cf600489391faa1b3c6818a3b1a563a546f784cb045a27d211fc009002208fc19e85710ae6201c1878997131e443c65b863b1c4224b437080931dfa3c9c1f3433d847e004404d87bd0b060df465b833d1c6a25bc56883c4867b004411f837d0b06201c04d87bd067a1b840498efd15a20f9a19ec33d07850f9e2f78568878b17bc08643c3996e1abc80390651f850cf665b880f06920c542d88c43130a0cf449543a9800225b21d0c5b51c7100464ac801112b908362d384af21dd00460088e290cf624f41be820d121d0b2e25790da841b194c403806b001637ac5b58ead10020a745b48e2d0ff214bc67989f110d216f42a4401192ba24f4403837d196e00442b8867b08a63c9c033401180160df465b880f069e0d4418a8f270b7a17bc43489e100220b2c48a86cb04190df60048964847f00244a78cb7047e3c9c4a183738bde27821b3c01110d108fe0048947129e32dc6a08b20816b0d6c05a401180d63ab467985451c56004206bc00913023c3c4da405d81be42d46fe8d5a80231fe463182a105463852004c01100121d7402e4009801208fc53380d6847f017400489f906ce08fa1b6c113007e05341ee436792ba3bbc4b0895917ba2c421b2c7e308d1053e3408a7b0d11036e8868972816b044c1ef405d8012035c1b6805d14823df45f7823b1a02235451f8845016a20e460888050bf22e9457e8fab09fa036c618856e81af002446a805d001220e4422908500ba053c8688009198a30441cd80d6829f27e400440c385fa053c04080c286c723ec768816d09150d163268519095a17920adc6f5100e056a19bc653100e200483482af095e116437a90db08fa384a190d1d718bd0c7e2d885a8860b3f1c027c04f0b52037c01f42cb9362264c7438e74858325bc4b68b2112d50ad62578bad080509de6e185ae84cf169c2d48f1f22cd08f64038653236a2004111c4591c2505c650387ca8223268c2b989948213268c074857315e6265202ec00911aa00244fc896712ba01744b1810912b214ac2e4817112c10426084811117ba333c4b041118212258c362830b044604444b042238d8a252c69e8d2916aa1f1411183c28213257402e810912c6256411e8c9d0bd6254c6de86c512c23d7c8728773090d0426004885102122a9a11ec0090b9217c20b8cb572012179c84941118e3e0f12084c5df001227e442882c1063d02be7f9855680bb002446a85d90af6154c202800916020c1202bc80717c615ec5df8dd080232354004c05d002200245a38b4502221d5442081090ae2015c7778bef015e2f7c11e8ba30bf2396c5d283ff0f9e28d2004c26700ba015c0088cc510861d845f6817104ce00240088843100a396c5d291571f55002602b805d0022210c004426780ba0044421916284671afc4c641098212102a0b8c74b0c9a0c847588a190f5208cc133410980223314295805d10861d8419a916300ae2f7449e89cf0ff20b1c0bb810912c21d2c6b18ba91d610426084864112bd042602e864b0022210c3b08109168a1d5456341098022210c02e916300ae00263b08bed1006455c00482b514da14cc0848fe48193) (q (ReplayFast.packedGroup 6 0x166c7f589070d4a1834095844d183e12c208ec011002e009406686cb00e21e4c5588cb71b2e203c47e8f28819b24f429b80010fc203344e089750f461e0a038c01700e244ac357883904b901c60128017127a004429b80010fc201c44f180cd138226ac4c340cd8f262ac44b94071996e1e4c4d58937130e060c2bd8864804b002400b80112352271a00bc96712ba002401280cd0ca601c40e3811d002e1ef449e80110a6e2794362873116fe392440781e706a233ac86b84b9098e164c3e4866d0ede1dfc3be816102ee242445784af095a21d470c8115008247a427240cd802214dc49e8017004a047406687bd207606dc1b990f8836f00243de911b101a1f0c2618e4919d6320a066c6c50fc22582038c009023a004401280170f7a24f429b85c50392194c03884af043a169c2d685f5211200fc389871b1f1608447cd40718012194c72487bd19be01c44b790b5140e42240db871d13c62034407898119d612e412440718012194c4758e490f7a337c3988b7f019a203c67584b90986393c3e189290ede01c4503824992121db425681130a15072600488eb1c921ef400885372236320c18a835119d6435c26387c31f8640ea08ec0250022047422f81c8823b00240128373132d00964ae8025038e005c3de827321fa0df411e893d1c92311c00080110a6e279439887e113fa22c40b087c50ede255400889610af604744a9402586fa005c3de827321fa24f4008802512b908f639b8f2c844341fc2f58dbb1d7d00967248c4720a614dc3988b7f044216e43f08869124e23640c18e2104923a543f987f51c32009443a411d801200443298af7058e3e2c11e84df021a427408e802e858f2f8c40386531d52130438a846900ae082c78b4275900e12d47728a0708d200fc2b480970426434a139c0110a6e24f400b845f058e088413986e30b0e09d467089b084431b1411042c7801209cc37180110b0e005c67089c304eb194c5f18453086d09ce22f8017127a004429b88eb06fa2574110ce49188e414c4f2873116fe16e443889fd10da22cc47288cb0a262ffc2c987c9030608820dbc1b723c905662bd815883fb3aa41824017802e07f2128c5d1060907f60088373039317bc2bd85c503f9069e0548d78819b20344f18deb101e24ac7278cea80e30e7475490890bea013a00bc95d00e2005c4e48009127a40644e289cb002214dc06681a71331005e1be8071127a005c4b180110a6e03342bd8159196e278c4bd8985034f1b2c3f041598dc212d4403879119f23b942d1908108d2025c2b4401786fa24f400b8070828738a43cd857d14a60c547f985b10aad005e6f58c4712c6004414a88530286203440785b10b720cd400b89fd100e2f8c2bd81590bce17a42f5856913ba2b94122803e82b30a54370882710561dbc1c18fd30b4628f40d381bb09e5050e3708274819b1b842c385270c06293c19e81c8815f1e6c529857d015d01c6066895c804300840bf827319ba0b3c1de82a30286404403840cd801224f40088537019a272c49d8cb30306311c6f58e4f10e221b445988cb02b2278c710880d0cda2ffc0e787f50b6210140098bbd1246017c8be41598012272c49d8deb1c9e311c436818302b2262c1a488651d960b1c33582ed0812161c4cc41598012272c49d8ae3138a194c4e487910e3a1c4c2488e4f1bd6311c43888b3030614dc1d881cf02b238a44cc41599c9e37ac623885f111e21b400081831d2a004c1768ccb177a0b1c298880b1c95033649e8011019a0564128912b0d9a1abc18d89e3125509fe7b8827e86372e3c08442518d1614dc40685b10002278c40787e1066a06d4494892b126e24d43c888530212201c2bd8be30f6207fc6e585690c5611648d68525086615520ffc853159211a20dac80d0b7616e46f5886d119621c445988a113c606d20acc009019a24f400889c7206e24e47ea90c70cda18dc3fa91190c7618fc31e8405177a1e446f8805f063605644c488f520c607fa0acc00900be24e41d8825102b10c6e00484111c52265a128c011043207fe7fd8e5482b303e44388869115622ec42b8355008a0cec18d882904a207fa066c93d002214dc0ac837d196e03348958e290d5d033639d873d0d16000462389fd10d222241e38349044e3dc41c589dd0bd2209c277892703062d8416380cd0fee167a1e3c73d0e76311c43688cb10e222cc45081b5125509fe728901314b9056649e868b002214dc1d8815906fa249c0e6c73d188e1cec43888b310da232c45081b482b3002481b912b02b21aba0dac183049209fc0e681b5000a332c31f8cb51e790f1642986df0212149c6a98ffa867b294c04b8a28802f005c8678c32863f147c17ac153016909d638e8cb70f223f4a073c5790026039a138cb7f0e62203c07e90531bae16e4138835310d2407c7b8887484e31b1411482750cda1f247708467119109362ca870683cf03f43348a1f04521702084c6df0b0e310c8c2801b14523bd442e8c0281cf27f44368891110a462402140c993ba0e545478592802300444ac4025977a126402285eb0b3d00464ae8011021203240128cc5127a0df42da8e5f16fe261a012c009139a3e444e7802501ce27946c7898a81cf37ac4c389c913762bb431c878b1b4d009600489cd1f22273c21a8d15138e272c4de80e7104e43344148639152a) (ReplayFast.packedGroup 6 0x1e6008807906de1122145c1bb051510d642985cb06b642fc84b436f8db2192c40385ef159610d4720847301be42d426885cb0f221d0c1b744738db2192c5508e1e886b1b6421a864b159617bc1b988070f3a00fc06f90b50b5e172c6ad913f0eca3d6a21ac8070b8a15ec8788552834f201c2c181a683d30dcc40385710cf6069e2558efd07cd02d640687010b62424a03cc967127a257c1be81a7089201e405a895906162dac8a189550692278c54a8fad1cb235ac4b0882509da13c4320867d178a07a438440b5802211243a180230c9a17bc2d485af0b96356c257836f0416281c3b78e8a80f311240d3801105de02d403c8933036e267c17789b90762111c239899112362dac864867d08f90d1649784a113410bbe326874305de044c21a903d216a171c1a28d5a80f30ec4224830b002201e405a841c88fb0e3c4fe8891231102d629d86e7016a411c2e5876518b911ce2f7885302aa23742c1862f0a4a147c6ad90470226377a03cc64d0e8601e2235cf3714963b3204fc09f1279117641388290c4635b2223c8530bde2fe422385cb0ec9112649e809f06f9111e42985ef17f22e8c1498d5a834f069c00844418d821afc49641a78b8a066c2bd8e0d0bde099c22085a7020e1bfc78f8195034e159a133c5c50af617bc13344458062184c221c6e7049d041e3b281070fbd11062e2857b0bde184c13340b5852a14ec429904716161d940a990bf016910ee3a181ac88672f14796886884db0c4c4748d0a80f3008c136835b208e0dbc253879700f109b61368433051a3f1a21bc5b50a562c6c568426d804610cc33a86011f8e3bfc089879704d90ea61d481cc886b008c30387150e260dbc2e18211095a0d6c6204433804616bc25784ad140e117220ec9610942249a20ac6e70eca2b9c1278ed6882315fc5348b051ef5102e3ea862c863f1e4442982950dc247cc3f7831f18a1002600490e287ff002452a43f58012163a1f7c0091f9d0f1e0048f98878b002427d43bd80122cd21ddc0091f150e7e0048e92873b002457b43558012315a1a8c0091b1d0cf600487628677002463c431b801231ea169c00919610b1e0048db48577002487b42a380121da2139c00920290406004810084d3002430a425d801240da124c0091c1109160048854848300244a7423b801224820e6c0091349072600489c6836f00244de41b58012265a0bec0090ed5058e00489b482c3002449c4119801225da075c119073d013e2e28281009e12bc253821101d504be4138f6110190046008895c81af214c06b40838b9a1d1c041412d80460cb430f81131f8e12b42d740799f8e16ba008c017002214dc03c8cc5127a257c35a816102c60df4623812f1bd6261c4f1873b10da15ec432812d02f9058e0b08011002e01e449e895f0a6e212c0b188050bf23e7400089750d6a04ba0becefb12c5058e004807902c2004400b895f0d6a20142fc899b0af615943b88a9a82c301e48d4801080f3005c03c816a825f18e46f5873116fe45145d0880f143e05f407e8e3d19d503ae50390e680f30df403c801101d605844b386b50f7a071c29b812f0b8a00dc4a080010fc225a44c290b5004616a42d685e70c0212bc415803f140e09a201bc6b51eee2bb431c82c5006e3a141c68cf710d60eea01bc6b50c721e2c7bb8fc1006e0d344598163102104be35a86391eee2bb4162810912a903ae4b3816101d601e4429837d002e004406b86b50c720b143c5829510a6060c49e8c4720b604542f5903d10560e0c4a9812f221632ac2928211208e2aba0c1c18306863a7a0c1cde90d6a18e43c58aed20b6334c74e4161802e257a097c57b18a2176c0a9835b03fe1f7a079c8531f52207482340eb86fa32dc008857b01d620342d8900c81d701e414a837d002e004429b8949137203cc00b89b9129200442bd8079052a0df429b90d110a61f8418a86b1179216c46018a790ede1eec51182450b2a03aa079ccb70fc237ac18a880f0d622f246758c03097a1dbc51140eb996e00046f187f91bd60c5462382a30b72047206bc57b0b8a17bc6dc8ee904cd01e603c8966819b1bc40d64079802e0df406b893d02d6005c6f590390002004406680eb01e624a4495807906923eb47e040f38af6060c432895481d7260c49980f3162d03366f590390a6e214c0b086390f162bb40da903d019a1bc40d6871d18a2203451c880f01d617040be82bb025d06d62bd8deb022a05342fd905b0c5e311c2e241ad90a640f43f387e90a3e21720b0c57b10a60ec43de9039000214dc499897100e205840e681b482c3171416941099f023a8443440cd90a6033206bc37d002e004429b810901ad0476434849310f644c2084ccb721a240e471087e11269035e65b801712a225244a589251fae43344138f89035e06b481888df101e288c414830d117901c61b38ffb0bae1d2414980711c4645bc81e40cd86ce415c038c5271bb20d9a012c5870dbe149c08483c51ff6090411d87ef1452053435b4017804a005c0388009136a1e8c49e801100021e0c4b74071804a005c49e883901ad009600b893d002214dc01286c506fa279400087e100e226ac3d1878312d101fe40186e30b360e8c483407190722612012c071004a005c49e8011019a1ac408e90fd00fe20e44f1898680ff200c662871d196e01fc32987a31dca))))) (q (q (q (ReplayFast.packedGroup 6 0x13e2f7804f12c103e607c81059c9239145b589fc81f3049445f88ef074e0e4a079c6bb0eee296441385eb07263d940d7821503a2119434940bf9096421205dcb4301690236004896280fb15c448f80e90af215844ca40798afa1582030c87110da226c0c48061000d01661f584988013002c0044031900620ec2828836804339c4010400986fa00244238481006224f402c8cc480eb149c6b3848b0256409202cc0590002046202cd1a9001101563b28c5b005d00c6241800880430ea44a240098022002403c80210062015402c85fb127a278433d87bd032a0df202cc5fb00721b64403864b061e160c0a5809507a2159c7608b07003e05a405d8fdf1f06043c205862e80ab004436c816f100e192c514803f1fda40bc83b8d6f1cee1a9c3ce825f20ce06ac00f830300aa016450380750eca023419940758db2192c856405980221b6432580590eae10c4672405997ba24f400886d90fd611c4344817707fe3ca466140558db239dc40385831dfa02fc2b480750eca1862018c6d9100e192c2bd84b5006217ec2b48129012e01540b6880080ab1b643258d0d090e1f7a018c0e30db2201c0b79077145215ec25a864b00aa01642ea8e0d0ad2183c11b402180f200240088031092600841d8865d0f7a01f41208943128a16d429585730a86204407c8ad10a823d5c4069035045a0ae434f86491d9901f600880310bf6053401c802110a61b640b7807d02262a7c08288db04da12dc183836d066a0d6c82385251eaa03cc3b284e081e720440e68e39047501f600880310926008436c87bd06fa192c03e8571053612d414f833f142a28ca03ec001086e25b2018c02110a61b640b788070c9600fc7f6907718da1e742388ce48043214c36c816f100e192c5248021145200fc81786a7051a1e7412d8031060e0b1a010c57b10a6201c36c864b029a17ec31785691ff6121c09a8bf28013259c07980790012008403e8241129225044a189450b6a05d4408834b050501f6010800901e601e41be87bd00fa25f44bd8573086d008649e895f0af6004407980790cba1ef4010837d188e25541a48b1713c62a542d885b91f42155c766892700be05fc1674021804215ec00485fb007603cc1be80110dce25541a48b17101e16c438e8d490aae110c74191ad0acd00261be800912790276264834b1d990026008819b0dca149c01080f300f2002403ec34912fd00262c085fb067625f42958b1b1226052c04a862d0ace002403e801908ea2c640a7407d9d663a3405d402192ce24f44af809d027603cc224807900220df422087bd05d2311c57f807d0cf610dc497802112fa26341de8349152a3dc423685b9204e277421e902080fb01f44aa8a951f42258203ec57b0e8640f411583170baa0b544f9807c85d31ef404d82e9004216d458b897b069f15cc56842e98b061bfc10c8955069220442dc8283952a0422115c64d207a418a04ec95f027603cc03c837d002219743de8283069e19ec57f8437122e25f44c683bd05d20d244f18a950d7e16e443a8109118e238c7ac822b0a2a0b3c04e841a869f0a0c008857b12aa0d243738811101e16c438e8d490aae154c127900300fa10bc72b8ae6850700443de809b05060d164ac82d115a10a0e2c186e7088a10442eb85db084e105209dc0f308920c2c03c8011033604ec1208949128225142da852b102220341a5834d152a2bfc7b881718212277426484bf111647b20a2c6c1121504ee008807901e604ea010c97d125e0d2440885b9152a3dc401081088277066c1be89591cbe2552079c967089201e409d824107620c2c00882f5128603cc1cc82ed020a0512079c24100220bd44a183b1061603cc0b88145928a24342958e711e4e05d4631903482770d941d8844900f2004432e8283022a2a7c1cc85fb05da041409d823b036a05840e6806b0a562c6c6db85b7080e35940a2838e827719ec0088a9f029a214c1d8830b0cba1ef46238437133e0d1437b834f02762d6a1a7c67b131a24bc48b86bf102220341a78ecd09921314687413b873205344298525208e0c1c1ee41058bf605344298583012a2374317813b0a4a04141fa42ed8bf60534429857b13ae18bc8c8916e85070a0c1be4145828a127c176889285070d94224807901e605c433d87bd032b10dc4ac417190a6160c0aa81c3051a1f8c24d83351edd03ce42980110af606f407981950bb63fec3b282930506456c313910b0ede20a41c181708507214c0aa8ca50fc60f7c01f8469050506562bd81bd10a62b642ab803f02260a342e78171860e0f6a079c57b037a214c37380f3032a2b646a48557022605c21b2c011089201e417ac4930dca214c1b784a105ea006c6398365208e0f3469642f586de16040cd86e50a4e214c2468eb3089e0fd401f828d05e90d96429878902aa0d92250c36f0b02066c429853b052a30cc1fa81530c420bd224fc06b1b6e2da4164840f045227f44388891113605141c781888927214c0a68527091717ec3c341958af63fec14985db0eca10ec3f887e918e246540ca86271dc609ac00e83e117e607c418341959ff610440ca90ab0fe231c40ec860f1552159a243c5db146912164b886bf12d511f640688110686188c5a1446b88d63d1a239c641168604ba08cc1191f4625b21b7c5810a4e214c767862b02a611a43b2828d1745) (ReplayFast.packedGroup 6 0x40aa0bfc7810d7211720b7c0010eca05bc0178d11080a10c44ed8bb50ede40f421f8827022a35aa090c8530bde05542c181210c5e25842d8847c82f300040068197055a41a4896808b0b5105be705816d800200b432684a7234e3fe47e3800d1cda2be42d3405992a6008402c80d502d3375c4b1413b800210b46bb813b07d90356000857b03ae0b540168369033e214c3b282931b52090c8348a91227603542f18c0d08d228d42a88ad91f7e35e202cc021029e016413341678022062c0e7414f80020bf42bf8cae82971ddc7a74059800210b46bb83ed00b204ee5c88c0c826b059c23f411994b229cc0848f4714963cdc2658ecc82130e2467b41058002161c62a40a180020bec2f7807317f23f2c5db8d5a804300841be80a107ca04144d789b7130204244b7410592ce0df4050895307ca00844ac810512a902864ae896712be00846f0895312b2258c5768183014232dc2f78de10232048433d801d121e04a435a863912ae104c5a9892702f61b0c0e98e78825300044298cb705f60a541fc81ef1e020292091c0111ce236947374121800217bc429815505fa160c0f7862e823300042f78cb710a61604293849306ce18cc05283d703dd04264ce8a5914e633dc2de846a820b0ce45398cf70b7a37a45608ba71f5a34e41db40f98aee14ac2da8e6f19de018c03440a58e3a32dc81e87ec81431ad431c82c5101a203c818834319d610344348ed51de100861be89670042028404689528143000481c857b0b8a17bc2ab8553080a45cc14081a91b3e12bc2d4860b18aa23fc87f81930412196c6aa409f9bf23564084402180420df2047c0010332063c7fd87b880d7000414a829905f615ec3ed8afb157214942eb84df1702053456c910b1dc607b2010c9670af601ac010808d92be060c4ae406b8002071c1f7897112f225bc3de803712d20a6414a806b0aa616c47fd880d062a0da438e837880d7000435a829505f618e420290310cd61c7465b81771f9607b46cf81ab15223fc486640218002071c2e290af004201ac4e68015179101ae000857b0b8a154c20290af0bde01ac4df89a920621cc414089c9002a367a035c57b0b8a154c202917300d60ce46a7406b800215ec2e28553215e17bc14081a91b3e12bc07080151e4900861f7802101ae25a202cc5cd16dd015e0008085215e17442e6883280430fbc4b8897912de1ef401b4011856e0002004cd5b0b51000649e837d0012023402b8807013e01641a48001139e004440889e321321c744b38cc50b6a00844d087a31d520c5c5098ef68013023c04680590692015c004881100d616c44f1871d03fa456204fc09f00b200044e78bdd06921984408409f8002273c008805700b20d24071829d140e204416484270b623652047c00110460f9402c89cf044d01ae02c83490002273c40885bb1c923eb4030d01f01e5015e1be8057127a01641a4806112fe3312030c37d0002273c030801100ae24f402c808d21322af44b0406197ba24f402c8349213d015e4b38059011a0df449e895f069200044e787770d762e2c52c8057104e20441c585bd0b7e21b44fe8de513c622646a3868d1bea05e46f74057869200044e786bb1716204402b873713c50166000895480af0d247d6901f0eee1aec08480570b8209e41e040578212170462287f50542405c3c58eae80730d6462640358bde356c0d4835c802f179c05a4001800220e401a400180020df2005c3911d390006005893d000200e40468967006a005c004805719be201c1d8890f124e254c1d08959047a2f642bd89571c92311c2bc801313fa22448c48ae9014a017c0478e0d0ad2118c2344057806a005c36e8009121e0e844ac8bd90af62f8c4ab86d1047a027c13a915912c2203c3b98b57044231fa000c93d006a00e402b8373011a259c33d83b112b204145b58891231223bc000890f00d6028408c80f9024629fc2f64039811a00d400b83b10242078c02c8951128608f46eb893f0072251429585b51e4e39c42b98b0320690166090808d00b2259a019cbe9006500e65f180390226018202cc009006a005c0f18129026a337c11e9053188e392442f888f004e23844ab89590ae614ac2da8e710a8615045898058826b2bcc180858312ae256429585b50ae6150c589880d00be258438e80bd21121182094c583006a005c403800917c61bfc17381290072337c4a94129850a0c0436e81bb2245048649e80350252000409089788253002401a8017100e160c033845907ce076422d82e70252337c4038f7f12a504ae4ab857312b104a618086dd0512064201cc58302aa201c5ec8be30dfe06f400f811305ce00a41018039065e256c0728e1123a104862f7823080b3392c15e8058823322448c4882710560284090839480af17bc00485c500ae3832079d053047a22b2030c583037a046201ac37d001600d449e404f8416356a01ac95f013e2d44027830b011a0ec401a8967188e392411e892713fa22fc079403596a200444b381c7188e392435d823d061619741d882470eee296482988270bce17ac4b088c100c227f46cc8f65042a05542c188ef0e3a143401a862d079e3fec4ac40618d76243c46081b104a601843219016823315ec0aa830115561bfa027c95f013e3314046896706160ec41238a59070604640278958823329643bb80f9104d)) (q (ReplayFast.packedGroup 6 0x89e000800900da1b6c325818f100e114c6b786ab0f4e42241138d1d1e461a8c83d8308844f0004403864b1756108485c41fb85a62812036c06d179a00220dfc73112c501b60df818f035601b400081bf0012201c0d5857d148a07ec1908b73222d07ee0df81ab00120c945df41bf844e06ac0df81fa844f00040048653100e2914400418f801220e40c74205805a0f2a0c7c1fb031e1c740d58205101a08862da81ee840b0004039818f0e3a002440685b1168107f684a8000831f00040d58009031e07f4102805103f607bc29585b5062a150420286ee83df269c0f7896c842b0a9c66742098ee62d5c63f830d092d08160fe800917b232dc00088070afa29141908b8f0aad07f6004865303f607f410280010356002440381bf0db61a0c0cb8704837f08240df420f9e96269a104c16912da3ec4793420580121b8c2298cd083fb07ec0c7800903fa006c0008587100e114c5df8a531fb2321c23485fb03ae012464c84b10f4e32f20fec00100121b8c2c381fd0ffa41a40eb8049089a1b24642808f06d20a3c387824283fb000402683ca83f70dcc00441338ca600b42e6813283df375c4d141e39f621cc46eb89b683b700043258e6082fb0004293858d10620bfc00c90f3091e13740be41d98002149c36f858d05fe00645b18fb91dea11340ec80911d350766514906b007d074e6ad85f5173506c68848978835715b400441438dbe28a47488c0304920a34149802f007e137424440bf800230cc86781de804b000401280651f95025e5ec814280130df404b8009198a02fc1698e7080df004473885b5101a08b4295896905363d742a1885f004e221c4708c8d00dd02fe05f895882eb04440ba40978012266c04b8009017e33144ac85b5162625820d2c5b50e7220320cac37712b9025e04b8962831f01cc00040bf812e002405f818f032a06ac09bc001100a15ec52d81d705aa00b427c81a51b0616c409b839e834b000440281a4835700040c78e0f012e02fc857810f056506560c78097017e10b46bb80010b623fec6888d82831f025c05f895d12c61cc4169880e831742bc00040bf817e00220c1c0012196067417d8da90df905fe0008085113905d656889a2821725d44b68e45024502f600080850afe42bc85180bd0b62136c18a8f210f560e7204bc09706f9036e00082ff108e149c375858d16c60064853848f07ee43cc306919f2331025e00080090356036c0858059090a211c358818b198a20142fc84e7032a2bac04b871d031e1afc793898c821700240c5810b00e9036e000810b031606ac0048805108e17e403a80db0af615940eb84e70eca435416a40db836200240c5810b00ea1e4c3de8cc501b605fc33d81cf035e05d453983390b7616d40c189a1131a1d645e286b910e905d64c2897d067625ec320872f0a56318c15c854081b719ec0048cc512d224444b5892912da3d742da852b0a8605d4738880d01b61504031822d01ea05940af8bb883630004004818b021601d42fc8847100a06ac66286e709ce065457580970e3a06f204bc0010bf220146fb8e830c9e44842b785a1012e0e920cac0010af615940eb87651d05042e085809b031600243de8cc5032a06c40048cc512b216d4539895483a342f4000410b8002062c0d580090dca20c40cd810a82ff25c40bf8982821716342938847198a17e46328adf205a042c1fa41cf95a2245a03ac5f9108e01d20d5c1ab00121e4c0c58cb7198a06f60d78f2712d906c64b6829b15a106be4068f47067506ae8d48008832b00042c48847100a17e4851856509ce2aa20c8c589171e3c720c7cf471305062e24180088213000414a82fb02aa44f42ba8e46804307ec383400986fa259c4af8021001204244a94009801225520bfcfd1133d04261c481091e8e29cc57f800b0c463cdc26588ac8043259c010895e8233267c2bb891a804305fc00483e50d42008432e8a59023225d20c4cc9b0c6105fe0bf896683070e1c799417f92be00241f291a100120f94010864d0e8604ee2f78dfb194629fc3b7878d0b861c543898d6b094e12b408a803f041e08146ad846f005d0026004837c821f00042bd81d71cca043c09d86f2801300244b341798002055417e8ace821f10bc016864d0e9a0124087416d800212bc34a415780020674843410f80022ddc0ed4041895e41a2004c95302ae05a4000815700121ac401080b100b20484039801b0b020dbc29380411d66123c0b683f5084219fc08790692275055e004815712be1aec4b1416f8b0a24da0abc00100120084058844700b104860008f790bc60fb202cc44113221b5c499400992a600240b48001001201644a980210cba1ef405880290036256459485b51ce23c9c295834102421c740b6867b0a822b442648ecd13fa11f437c88d111ca264449985e902ad05b642986e50b02149c5d18647091a0a3428341218f7a197437b80410cf61a142a040418dca124c21d402980021ef404d82fd18e60d12004c00100b2254c01085ef005247544af896312b2188c3bb824714b236bc7228563165225844fe8cd30c9a351c271878b1e861f1c32186450e3a09bc42b8e89095e129c0208e5d055a2dc43568008805300044a985ef00b20084058844712be249c4ac89570c4615cc090890f02fe2584326874302da05bc72e80290b9605e47fc85a9095e) (q (ReplayFast.packedGroup 6 0x3eb410d83b880170084014800b037a000400480070db21c74191400b800e00ec01080090db2192c07c81e90282069c407880d01fa002401d8007001600a45f387bd0cba051c7a3872f12f624ac489897d0dae004c2de89fd10da22c447288991cf2059c29c86490571051e07e86d90f7a25a44b5896d125224441a585bd0dae009c4738e79080a14fc57887d102ee0ed4179414180021b640ed864b01ba2eac0ce8765227e28cc0e98a291ced03e6003803b0042002436c81db00521c7453a913f1ab6259c1bf8ca2804300a401d8021028203e4406414180020084014800700121c7406e83e503f5042e0148dd712d224a480f8279028203ce7b880f280430004014800700121b640ed8a49005e021c0108001101e3fec19a855b097610a2010c0010012001c36c871d004103e62d880f88053051c0148009021633144d5915903bf4584406410b8052051c085871d101a08840ef40938126067458341df82161c7440680e3101e08240ef834112c207ac4b3413382aa17bc2c181330c5a33c42d542098052258a0efc10b0e3a051c01483b1007625d44b58973101e1b4458980fd03bd042e0a38029076200ec10481ef0b6a39c4406822d0216258c6eb896682170a6c085420992ce000401481470076001c00480dd1b560824406880f01fa038c1d881df0682258c0f58960841300a48ac80e3800e002400088070bde038c58a820920d215bc2578276841300044038b150b06019a020c0010bde038c02085a683d703f410441df802225e44ba896d12e643243b98f4f06a504460888721221d031e0638000828f001c0a78009000215ec0a341af8e6e1cb44e0406d8f4601b2014c029001200ec00380010db2192c5758047162a145a02bc011102236942a4404780021b6432580dd017206741b588b50ec900a60008009000e292472e86d903b600bc043864b00521c7440685b10ab6373c21390ba8053000436c8021a15607aa005c6d903b60c4c69882be800f00440058cb7005233140d781df1906203410780fd17ce16e400381c7008e3d1c1a0898117ee18ec8d8802119dd011e008800b196e06bc0ef803b21fa28941078007038e00a4662880d0b72320c5f380fd12d225bc02b8dad0c7646c40af815d049a1fe2003c03b0d5e06bc0148cc5001632dc40685bb0b72203c5f380471e8e0d044bd8981125621b47958c9102f610242988215000d011e000800b035e32dc01d86af101e2f9c19a8029198a20342dc85bb12d225ac4b7892900ae0d2c648817702f621b42048531000e333c14e804700963e1c0518910841f06bc005803b02b1077e0048029108e28ba0d7c02910720022010c5950041056e35785570aa6017c2028c91131e24c43e88918805300a4005815b00760652076c01121fa32dc6908fef208214b40764029801600ec014815b02b332dc4078be702b20ce44bd89811f8a25f20acc96f0c760b02014c00100160ec40d7800902b60c543de802900a2056411581ce82b300ec00581af0d5e056418a41bf818a32520acc00b196e203c01d815912ae257420991728053000418a82fd180a00a42d881a70bde1f920d7c00100121b8417d800b196e00ec407833510a6391c0ef8afb003a05348828f5282b7002c65b880d000216c401d800910fa42bc2bd8e0d1546088c1904159801632dc4b0895d0c76079a02bc9731e5625ba005c15900121e8c005815b00762cec2d880570ca625740df820f035e078a107c39d1e69056601d815b0016015c59d85b10b6a07bc07cc0010af642bc70683c50aa5002e0ad879300ae00ec0ac81e30016262c7e889a68017015c0ad803b02b2078c0d787bd0dee0024345800b077e29cc6f4897b12fa03e41a7400b801616d419d880b155a0e2456083b709ea092c48141e3853625ac4b68e9912dd056e000800903c608c401d815a83c7002401d8231038e078c0bc89ab00ae258c0b4820f136d078e000800905f6201c01d82310ca6078c5a780bd10fa233422c857b1c25078e01d82310012015c4b182370b62078c4064237800215ec0eb808f17c60bec40390af0aa6007425485d3007e06ec84d423180ae00240ac803b12b200042da852b005201444ab8b5d12b908ae008803b0b6a16ec2dc898d134e25b44ce822b125d0566000815918a21d2404385d482b300243c8815900d908ae6f480e680db0004403865310fa1c5446682611a11015e036803b00ae063c59d41799f6205e20c7c5b1198a09142f785a90b4e33c4318862b0b06326a0bcc011101a203c07e90fd12ea25ac4b6896f1c8a03b620982cc80af0004036803b0012194c40380570e3a20342d8818f00020194857833680af0004004880700da00ec32980570dea03b2099c00105fa160c0aa8ec902f1015e0008009100e01b401d865300ae04cc85d4227901a42cc4b1416d8002194c8e34133998a0ad41fd843880af000417d8807198a194c02b8133100239740708459056a05b42a58e128357179c3ef418f9e8a0b2c85d40d38b86034c8c0902a80db002400088070f22194c64788cd1a1239dc25786e104c2289a01dc0090356063c0368bd9007633141138d830b6a0cec4d0896d20a2268a113c0011006331436d864b0f4603c462c8e530d4a34c4228844d109d00ee0008227001201b436d864b0356201c2298d6f200200ec2848ee703d5) (ReplayFast.packedGroup 6 0x162405090710aae156483488f3120900ee049837d00161e4c01d80a180020df465b8190812700341be800b198a024c4b1895d0e6206f409a80008127036c005403b801a0562012cc6b133d0036003800d19720df40008025001a002c662800705ca00ec039895912ae14ac2da884b02aa024c5d98811080a0cd466d8d5f1b21024e000803b12b201cc4ab85730016026c66285b50f7a106201dc14f004b0df40058cc5004a25642da8227004a002c0d98958804b00040058073000e0b9424180bc801b00040058cc5000e0b94006802506fa256429585b500760674049867b0a8210145938c391019024e0008cc51dba166201dc95d001633141be800d12b216d45bf818512c50096000802500b626b400540258212002a006c0010016212c2bd85f9195a075c10291aa8017001c00589d50016001c82f80010016001c1728967001a00ec012819d1062078432586dd160e1ff412c8ebc804b002c1be802512c60034579895d0e6200ec59d81bd031d00ee005803b12cd00360058967004a258c59e895e8017002c003800d197101e635d907c805324bc17c8916801b0004014800b004a001c172895312ce01cc006809300020554602801f0b0604cc06181270b8e01e2049c16906f901e600088071cba00bc0cf82db055e0bac34b85f708d2286c14283d90486382c3db400d8002002c0128073003e001c1be89670052003417280a10de6014e000815501e23584326858301860fcc7058adc8053002c00380291971011e7e385a880530004012800b00e61bd400f800706fa259c4a982e500f205542c182af016e0fcc0b48001100e160c09980671ab6116c0c9854d08ed003600580071972053c00080250016003485790a30b62367c26d8e5d1e420df41b188fb1a76380a006cb310001002e1d88025038e011c006802912ce0df44ac895312c6002c4ae80530e622dfc362845f101e16fc2de83411b7a30bc4fe87c50f9223943be85128017192c00540538022258c4ac837d21fa25743988b7f0063203c2df85bd059a104c4ab402986fa000402d800d008e160c014864b0dba024a014c0010022016c00681c7004a43f40148979136e269c06289c90e62203c5bf83430b7a0b32014c001004a016c0068047038e05e40188dd7005100c6000800d00b60094018809b008e268c5688029832a17bc01440318002016c168800d12b100a6000805b0052171c0d4400d808e009400382e5001a0004018857b046e3fec2eb8369232e088c070400d8002001c1be802512c6011c531895d0e620b94000880d101e16c419a810515de003437e4047838e0ec40128007008e01e4029847b06fa259c4af895923aa254c594862312c61ddc0a58e45105227f46178d470f8d0286012847b12b247542d289631c8a25841238721186a25c47a18d5080a700040ce82e500e61ba42cc896706fa33544ac80b91cba193c32690b708561484029831d00be055c26985330b5a39bc41385710bce0f5203cc02502d501ae19e8998808f009400382e5006205ac03c801d0002067416f80870af60b54016828f06d209f41e580e1030605cc6a48d19058e18a455540319fc20002014c439059605b2012c02500520f944b38001000e275482f80310dc20df417280b7078601ac83481e102b100c600086e111e20764628817c804b000400382e5004a32e44b38073003e214c0aa8583006100960008029000e0b943708047052a0094429856d003a0fe414581f70fde1fc42348791145209246058f00804b001c1728024811b00040dc81e4805300a41f289670002001c82f89d505ca160c04686e7033a09546fb8e611f7a0b8c51a827302a206ac415408d800e275482f837d00d601bc2c1905d0f7a25544a9895f12b22b445398f471c8617bc5d385b10e3a04ec3b782c30b521fec0698faf0ad101be82f89d5025601b60008b630dd62882035c0010b0611fc85187fd20d20fdc542856480770004003905f13aa00ec2bf90a30ffa41a41fb8e2f0ac901064be8577122500ee131800080530df40008853000e0b940148cb912ce01cc2c18155003e00c6060809503860a341f183e11cba0e0c26b853c8053000400382e5016200a44b38031007602340f1403b90a630cc7e5876f104e20a42f383831da62fe2018c001004a0a54429857b03ae023c03581ed220a3464549800d029a275c07040258002160c0aa913d1c8e009409c83af1cba14948f8853c80530004058800705ca17bc01280d7005200740948967000200741fc80b1052a214c00382e5101a203c2d883350c622bec0a68383220a0ebc4148a9304d607b41e4817721a231dc63e8b53192500a642980a0804b00046bf8e4680431b9460c400b80021b7405c4007800e0df2004c8530049001e01480070012002c6628021006206f438e80c722b100c60188021001600a4003803b101a16c400090af026d00c600080210012002c003871d01ba01b48ac40218012001c00587990db2192c4238030801700a4010800b008207bc7388d330002002401d80070042002c02081ef0b6a2034014871d01ba157c39b8d830dee39c41168dd7021601ba020c0090076001c005802901c62894406880f036216c40208be7173a1dcc63f8b570da241fc0928f431b7635aa071c021001600a40718d8304d206bc89b880b030e2ca48a78389076e)))) (q (q (ReplayFast.packedGroup 6 0x441a9413387e20002096c6b30001047e08f800082570a1c000412997060002093cf97000104967c2800082232dd4000410b802240d2084cf03000103ee782800081f337dc00040ef99760002072cc170001038e541800081c32eac00040db956a0002043c08700010216042800081af0b6c00040d385c20002068c2dd0001031e1558000818b0d7c00040c386c20002060c357000102f616c800081730b5c00040b7833e0002058c197000102ae0cc800081530674000406b85f60002027c2ff000100661be89670002013c00382ab003202a4035807700b101ae003801900d601de7fe800080d701ac00380190cba1ef403b80818002160c04290a30dfe10bc339406b8002013c00380190156192c36c8e610102343453a8197013e356c89f806b143a4404569408180021d0c3b2836101b20204156861c8157001c0278019003e02ac414876f22be193483180348157001c1c1895f015625848a1895512ae1ae409290ea8157000415580231bfa00d2054c00105fe067412a81d0809f013c4b34045802216d4295800706163c9c7388f5d1ee208b402240a1925e1b044cf404f8032013c0bf865d0f7a0c3c03bc95900df004400f809b000e0c2c29585b51e4e39c411689551ee23d7402b804594fe41d4766859d099212fc2a38e4b008a335a02bcf5d1ee23c9c738822d0a5616d4003830b0716257c57f8170809f001c00c80010a4e163437285ef1fba0ca43fd8c1b1cc200ba00cc37d12ce0004050801f0032015c35787bd000e013c8b08811101a0c5419a871d045a01bc329879101a22a0c42c8807098101be04d806f133a189420c406f803e026c037841912fa019e033899e80df0c4482580679ee201ba027c001000e013c4ae86af000e16c40358cb7101e00f403b900702ee17bc2c1880700b6019c2d490b50ad20ff422d91e91c210286000801f00ae001c04285890316000415585b11ff60c541af90230472082c5b883ad1baa2a8c20084e8813f00042e290ae80af006402b809f12ce0c3c00f9039012a20344ae801f102208b44aa8f71069a3f044af409f8002007c02b858d010a000400382ab0aae16c47fd85db0bae0c541af820b06560eb40ea833110b213a407284b0812b16d419d85b9125e267404f899e80af00644b3800700ae0c3c03bc001000e01dc027c811062a0cd4011804f00d501de0089039000e0c2c2d8806b12ba32dc8688959143e203c16285bf06a6257c03b896080d70004155806a80ef1e2c5bd4073925e1b344ce406b804601aa027c04f107d01be1a68fc080af0004042858b0f2a15642e885cd083e00bc7c2819310ee3be200cc37d000200643de809b000e0aac23f805700de26641a789a680df000400382ab08fe1ef4037809b00e501be0008007055611fc0e387bd003e01bc18886251d4a01dc1e18315221e16ec049c27f086501de31280372095015e00c8001000e0aac23f87bd0136015c039cad112b100661be801900e501d6637899c80e701d40394031802200c201ec99d007a079a03ac6e10bde160c13d40738002001c0368cb705fe17bc2c1880f066a0c542d8805b0b523c7c0338567054a0fc405481990d5a1494316406d80020aac08f80231ab601ae2d68305094e33b200cc001000e0aac23f82ff00321bac2c6852721e6123c6ad837b00b717bc2d340578002001c155847f00d9007e1be800105fa001c155835705ba017c8e5805b003e014e7378958803f000400383570556015c8a3807500e6007c0aa805b05fa472c2b880c100a604440ef4053800202541ab82ab228e007c17e88a70056014c70581dd0de5016e00082fd000e0aac1ab805705ba2b6c04888a702aa171c85a821d022603bc01f40578002001c8e582fd00ea016c035805702c6073403b852b02aa01cc00f81b50ae634bc02f8c3e80ef000400391cb00ea016c0358057039a058c0b0912b05fa0d5c0aa807700e60f1c0da831b01263e346954093836a07240e686c7000e16c404988ed01f639d438e83050b0617bc0d4821103e5024e399851103960682035c00105fa0d5c66289e70736313c630822f05c60f6404081492121015e0008075000e472c1d8809b00e6015c0ba89590b6a028202bc95d000201d402d800700e6472c4ac807702aa01ac89583b100ae16fc008852d08260ec4003830b12c61cc44078d25218a0b32035c06b132a1cc42c1837080ef0004003807500e6024a02dc37d0002001c1ab805b0736212c37d405b800201d402d8007239625641d8809b00ee16d40ba80a1814215cc79c40a18b6a14ac003830b16fe15044c7840f034a048a03bc001002201d402d90fd000e472c4ac81c707620c2c0508077037e32dc18a8c830b7e16f41a980ed04523d3c80389b280ef000402d8075000e01dc376800105fa0d5c2c185ef006a06641478905054a07dc05585688143000400391cb12b2016c03a80938ae215cc2f7810d00d501de000835700ee182202bc811101a08b4003830b0e76104c02b40758002001c17e835702aa214c3f183dd0732070a006c007001700041ab82ab0259001e003800d0016417a01dc0750cf5002e003800d13aa0df4000803b1062383c0ce8959025600040058cc50b6a001c1728811066a3cbc171403b800e00ec00689d4807700340058cc506fa00ec4b1895d0e6206f4000808508fe) (ReplayFast.packedGroup 6 0x16c47068553003e196c158821314ca02f41d6404f800a00641848007018e2034408871d066a075c4f483ad18c20442015c005000e013c2d8857b0055015e6ac80e6809f203438e82ed019a214c038402b800e154c2ab808718a2007c60a821302e640f200fc1a7033e00bc1058318800b00ac0028cc5003e00de65b81de80673704003401f8056001466286f70f26007c2da8037004f14ac2da80070616026c4088541069a0d2c737880d0992009c42f88e1111e392c1f48032806f0064074857716fe246200fc02b12b1001601581c70102001465b90d1003e1ef4027808500ae320c40689ef069a0d2c2de814102be0e1200fc00521a232dc040802b038e006482f880d101e257401b808301fa3b5456a82c50cd2007c3fc405786a2262a002c6f700560064003830b00d20d540808577013e16d42958e6f013639c44068d9b18c6018c1a58f950992009c42f805701ea23844478a7f000a3db204fc08100d2001c063806d101e203419a85b1060a08442f781ef03960832036c09f000d01a637b80810056071c00c87bd00da417c04185b50a5639c4406822d006e2b4404d8e6f1b363d7403184c91d9a01a44368f0d1c4e197c206816511a613ac348895e806f020c00c80410aee248c48c80371235020e00c891712fa269c4ce8083133d01b60368006813716d404d880c81030ec401589590102434465b8007061620342df85bd101e02ae09a82c5043e26bc4db89b121ea308a040c02b12b20204793800701122e3c1824089872e08440c24081805625641d880190e3a020404d857701123ed4491409b8a5616d4003830b1022150411684c9024502267e5867a8103001c38e8035018202ac1478ca8805700ac04080890032001c402880d0b6217e42bd88a91c1a08d48024089900a001c0638b4f0cb206746ed880c810b26cc4d789b7048e26c2040c16b005602048688085012215ec0444091a1a226dc4d890f5025d022640685b110410216868802b0a6e071c406895d101e03f433482c5143e050442f853502be1fe2040c0850056071c0038081101a16e42dd880f011226bc4db898115fe3dc454a8d26811320342dd85b90b622f4c0f640858056001c06380cf029a20342d8857b034d00ae01587bd196e02140b5402b996e00ac042c0070032031c5a788050cb206742ea8a5b1b8604da015c02b12c5020e17b8036805732dc38e802b0032020c82f402b996e1c74041895f000e32dc08f871d038e031c4aa8089136e18e4048802b010a00ac65b871d0b6215ec02481a70aa6367c7834091805e021c2ea4089806e2572042c811066a15ec2ea808f01ae001c06380b903b21fec6ea8213001e108c252808916b2100a041c007023e006406380c100d60a54067814d0332075c0e98a650846129420181c508aa112c089801d034a322c0fa4081818e047c0418023021200bc30f8250803300641be4011802224ba03cc803018e194c3d18317037901de07e89a3136626542de841303d9013e4cf89a7048e268200fc15f028100660038019010a013c040801f101a16c4407833522c2160c0638cc50bde02b402d85a9048a18bc26980d9030600bc05980b701a5013e027808500df01dc003406180f205ba027c04f000e02140408583003201bc379815100c206442fc82a880df001c0428061100a17e41944061800e007c00c80850e3a02b4040804f012220444ac822d00de007c4aa8967069a3dc4030406f8032021432e806f1391024600f89d50032026c2da85b90b760cec40589a3125e1ce413c885f112a03aa027c007003e0064042871d015a020404d80c7009e02a40d781a1030606ac093833502ea1a1c3908425227e02447838e71134102b62c180c7198a17bc122810d0b8e356c0848183016e0c9c09283ad015a062c10385670d0e0fdc048410d8bde160c063805b0b5242d4317862b01b2133427b8109030600bc01f80b3016e080c09d8242810b04a4086808503bd04a600c810d010a2de42da8226821b160c00385ef021a0064662816a813f3314063871d1ebe00d410580c503de3752042c019003e001c063808502fa027c6c68e690baa16c42eb80c502720494630880d1ebe04dc09483190262125420f87150e2e1fec0d484b083df196c12b4019800e370400c4011802209c2073c01101cd000619080008197032c00041ed80220b320f5c61b000107a61ba800083cb1a6c00041e3958600020f0c75b00010776304800083b3212400041d78d3a00020e9c6fd0001074639f8000839b2e3400041cb961a00020e1caa3000106f65d7800083672aec00041b18cee00020d7d147000106ae12a800083530bc400041a794de00020d2cafb000106864188000833f3154000419da22600020ccc4ff0001065e52b8000832b2764000419383c200020c8cf110001033e0678000831f2b14000418b9a9600020c3ce370001061662780008307229c000417f97b600020bec47f000105e6559800082e7223400040f181e200020b8c5e3000105b68f0800082d3280c000416793ce00020acce65000101ee03d8000801f003c0004091812200020aac1d70001010e008804282a32bac000405180a200020a7c83f00010196032800081bb0374000414d879600020a4c3ab0001051e4808000828300448d8413b8472000209cd023000104de77c8000826b)) (q (ReplayFast.packedGroup 6 0x3ca013c03100160064003830b076200dc4ac8e711e4e009c722810b0006243a013c01901d2009a01bc001000e0394005810e8063002c000800723aa179c4b1803700620e0c0fc40378c9a129c3a6851b1e0e16bc24e88768063042406380e30656036462940139ce200e4737400b8062002c000803712ce1ef400991430bce25547ae896119f6257c3208781017500e619a805f0399004e000865d0b6a39c4793822d007a3d7400985771b36132401c8ecc8027006448d8013123900f629b80190082009a01bc5370f7a197400c8007018e008c7388335039a017c0458e6f065a15dc0208383008a01c2009c781002500c600580010032001c4ac801f061200c42bd8155176100c601680b701f5007e05486e703c635143b280870249004e54a84728017001c1d8800101ca002c4b3895f000e0c2c20e400b803e001c1d887bd0002004c0058027800e0c2c2da852b1ce22b444068d9b18c61324085401f92b2035400040138032001c06a867b05ea0bba001c52b0aee0d1a000c37d000633140008013006d00464018cc5018e194c03c87a3037a0eec55281690746256a004c39900b9000e00c80090002007c0098315000616d400840038006004c18a800919060cd400f80268053031c30f8046804f001c2d88019100e0dcc2f7805b216a1bd467885a91aae009c43b865701323fac81783e703d6309c23c4027848a0622008c029134e267400889a2803f071c000801f062a25748b0800300020c540048c83196e0dcc018803c803f006400f80090006000402886f7007e009c4ac403f8006194c00380c700da203c40683350b620c143d381bb0422072c30f8d0910ed007e0e380090032000c0008051000e0c2c1d889590136007c65b8c83062a03f42de813506e608940df807701da1f1200fc0070002006400180510762256404d808903ba2e4418240098012004c65b8001101e0c5407e801f0b720cec2da834b134e268401cc27f10d1007e0098cb70032000c0008051062a203c01e85bd01fa001c18580090072007c1a5886910f627f447285b10f7a0dcc02d81bf092200fc48c89311362263c73c853f01461f4408b83b320e500fe00c80070616401c01f863b0e0e288c0ae8b1e807f247449a80f7132500e60098003062a16c4003802b8dc2201c2f7805b216a355c51485a321dd007e4958981003e2612000c013196e20342d88003000e031c0008e0c802f1b84403857b096a05540e1808f0372195c2d18b09031a07c42348ffb0fae1f643154005800a001a004c0030032001c18583b10012014400b8cb7062a203c07e802b0072026c2dc899d1342007c49740398032002400b802b0036000c65b880f062a03f42d883b1000e0c2c85a803d0b7a04d411282290286401c48c8931196a263a015c0190006014465b880f062a03f400380c107620c2c370806b12b2023404d85bd026a0864095808b01be21dc0998a290caa321410b86a708ae2a4c0c240178dee0064001800900a2001c4ac80270015002600980030012214c00b8cb7000e030400c857b05da2f8c01f880d0fc616c409e8e0d02b6017c48e89350fa2264a00fc1810269005e00380c100ca214c0cb4013800e000c002c0c7141d000e0018cc5000a001c0638017003e32dc8688c83101a0cd42da8959002604440bb855c8027007c1d88012803f005c0018cc5000a006437b801f0056040c01c880d101e16e42dd85b50676268c48b899d133e24bc1a58779179e2f4408d89fd10da37cc23389dd110a15e409f8042807300645bc802701d21cc4031402b800e006406380c102ce0e6c04580390d32066200fc005003e00ac001401f800a001c00f80028057001c00c80c7169e196432d8a5b061204b200fc0c701820e6c34c8039034620140ec40178066000a009c01f12b9000e00280070616004c65b90d100060214641880d01fa0b143338a1f13fa04d443488d9002e0c748c385a500560e041c6838b144603244e04017927626fc4e486bd1389000e0098cb7000a005c001804b0762015c406404b8102005a001c0170026434465b80050032001c063830b0a6e020c0488067101a203c33485b90b760cd41a5817710d221b406986671196017c015893b137e248c4e2817b1d7614c408e8d890006012c0518416805700ac13f89b88107005c1d880818026434465b80070616203c18a85b90b7602aa00bc013196e020400c8017101a16c440790d10bde005401e8b211326324c05a4071803201c2040c01321a232dc4068081002f434465b89af136e26c487a801717290206407853703cd019e4c0801fa1a232dc003830b101a203c1628a1f01fa04d2009c16b003e1bdc0028013009e015c4068811045a0204013897d134e019c4ce4081800a006402b8811101a08b4020834d00c601a40158071a3d6269a034c0190231018e00c8b2280af02548ba404f800e008e0118035018a082c0a74013800e0304002801f001607fc429804f01120064063880d10221c7411680130926149c2c0903d007e029431980ff163a0f5c0a34013800a1bdc00f87bd003219ec3788027039e06b401489a7133a267c497898d022a2bfc00980a720b5013e003800b076200642d885b50b7216ec48b8029134e26744cf892f10a60d9c02b898c80573dc47e0401f8056001c00280c70af6055462881c1009e) (q (ReplayFast.packedGroup 6 0x13740068124800b00240038ab1001201bc001800500120004003825d02c61b2c13281b4800b000400480050006001c07281610dae15b40da40058006001c00480c1000209740b186cb017e06d2001c00300de0022001c00300021abc0048005001e01cc11f8314801f000c00086af2256025c00440058006000435780132255000e0048007018e00147c98005198a000c00090fd001e45ac2da8315001201fc003400f8006000487e80050012200c0038011196e20342d8818702090016004806f000900360848421001a0a8c0f4400d800e02a400480dd01c2137409280c70326000435883d302d9002e00380a90012037407084dd024a00645ec801d03a100160018009000243f4002800b001a005c1b9400d80160014035800e8017000c00090fd0016002413280068017000487e8007018e052403580ef0091000e00180090c96000435880a9146a001c06e8757024a007c00c808b018606cc0ed800b1d8204aa005c0070006002406e80a90eae049432580010d6228d40708421149e01ea001c009000e2ac4005800d002a000c00bccb7062a203c2da833b0b760d2c4d380931341000e00c8009001601443de80011c52000c03a40158012001c02783150b6200aa006c00b12b200342da831500120c7c003400d80d6003400740139c520022007c0070182006406380db01a2022c0f2400b80160c54002c0050011002e0048019000e031c005801d002d002e2d880af0013000400c8007018e002c004800f036e1aec36086bf039205840da801f015200c4069808b0c3e183445488470a4e063a007c007001233140008019001e01843c98013002a028476e80ca802b003c000806100b2066c0054013801200042418060801f0024662800b0002001c06380a9001e006c4e880150a5616d473883350025006e000847b0016001c07280250401003e0048cc5001e16d4295800b000e039400c801f0076031c01e4013942e034a007c00700121e4c005801f0032039405480010d62031c01c803101a6022c30f80e3074644747f1879f0a3a003c406871d049e1fac1488e16801f16c43068ede80130df40058001001e002403089d101520054009852b0b6a006c40680372269006e00086b1000e320450b81248027003c00480150016000403080a913a211ec00c8007003600842d885c70b96042409281e90025008600380a90032008408480290249008600380010d6210ac0ca901d02ae193c43b84d30b59006e00580010d62001c0788034802b0004030800b003201a435d807c80273d340ab40098012003c005865d00021ef40098059014244e400a85b5003600840118811069a009a011c001014200640348577028900860168000803700043588019000e1934078874318360084084802f061205fa00ac0090002004c00780590032002c003804f0196001c08485c70a4e006400d80010d62001c08480c500621d5c75980b100460a5c30b90ee80270024007800b0032001c0638015006619ec0098038807b150c02f8edd039900e60008233133d00ce00a800b015200043588007018e00c4069817900be101401980390a56151a01cc00f12b100ce0058007018e02a401880d300021ac42d88581006619441278ec508d2041a019c00b01520004358803102f210842938007018e034c0d9807b235a1d9402a8b1d05220c9c3dd9154802b002c054800f00021ac400c8007002a054401985c7021204947188178806702a400c8007018e00cc0698029811600a2019c007036602a400086b10212030c3ab8a3503c2193c43b8a1c802b002c0078007036602a400480010d62006406385270062034c045861f01c6005442c8d5b0f762f9200ac019002900c600086b1000e03140618054805b479c4df4009801e0004005800701ca016403082f5000e030400086b10032031c004802d0eca07f40118c5d10ee00a2016c1530869008e3278020801f002c0008023004a003c23d820100c1003e00580010d62001c00f800e804b002c00086b10032001c06381590186021c0e6402380160004358800701ca003e0908058801700b4000800f001600942cb8bc9139a00640018cb7062a3c9c2d880148007000400386f7004616d45688d9b1ce23c9c00184c90cca08b4766402d8016000403186b500d1003e00081630d6a06da005c00b00022f2481c89cd0d62006400380c7001e211c2938587009a2f84084860d1b6218cc1d18c9b0659003e0058001179240e44e686b1000e15f429381550be60124047802d024a003c0038207018a00640638bc3075a07546e181cb12b61fec1f3400b80022f2481c89cd0d62001c0638149019e05340cc85230be6003a000c37d000e002c66280010032031c018803d007200cc01f8335039a022c07183a3223a400c0208b1d0cf50106003800b198a00f401c80330062006401f83350002031c0e6805f00a500fe4088c21101d00ce019800a807b00c400c8007001600040638b4f036205c42ad8b87039900e60058007018e40cc0004031800e2d44005c00b06f9009e01380311341009e13f8433178a3a5a005c00100de00e4013800b000e0c2c4df9135138a27243e6880d101e27ec6118a6b1e9e19c201cc00b004e00de4af8961048e258a013c02712cd00c62da8e711e4e02746cd40278062002c013896312aa3a8480f895f0296) (ReplayFast.packedGroup 1 0x7003200043588009000600140e482bb0da61b443258161036a03e405480e10016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h27 h48 h58 h59 h60 h61 h64 h91 h105 h107 h112 h122 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1031,(R u65 Z1685 65),(R u107 Z2419 107)⟩,⟨⟨Z459,Z3412,Z459,Z459⟩,(R Z1189 u8 8),Z1842,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,(R u71 Z1999 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z858,Z4095,Z858,Z858⟩,Z1533,(R u112 (R u107 Z2254 107) 112),Z2817⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3210 u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1067 6),Z1722,(R u112 Z2473 112)⟩,⟨⟨(R Z550 u140 140),Z3505,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1225 57),Z1881,Z2632⟩,⟨⟨(R u7 Z703 7),Z4030,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,(R u112 Z2048 112),Z2755⟩,⟨⟨(R Z892 u66 66),Z4118,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1575,Z2304,Z2841⟩⟩,⟨⟨⟨Z368,Z3292,Z368,Z368⟩,(R u70 Z1103 70),(R (R Z1768 u3 3) u43 43),(R u57 Z2499 57)⟩,⟨⟨Z578,Z3610,Z578,Z578⟩,Z1280,(R u6 Z1918 6),(R u60 Z2656 60)⟩,⟨⟨Z751,Z4050,Z751,Z751⟩,Z1490,(R (R Z2138 u58 58) u170 170),Z2777⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4158,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1615,(R Z2351 u48 48),Z2869⟩⟩,⟨⟨⟨Z424,Z3328,Z424,Z424⟩,(R u71 Z1148 71),Z1800,Z2548⟩,⟨⟨Z625,Z3670,Z625,Z625⟩,(R Z1320 u122 122),Z1952,Z2680⟩,⟨⟨(R u1 Z802 1),(R (R Z4072 u27 27) u91 91),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,(R u107 Z2214 107),Z2797⟩,⟨Z987,Z1638,Z2372,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3158,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z1696,Z2424⟩,⟨⟨(R Z468 u66 66),Z3441,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1194,Z1848,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1426 u91 91) u124 124),(R u71 Z2004 71),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z868 u2 2),Z4100,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1538,(R u112 Z2262 112),Z2821⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),Z1730,(R u112 Z2477 112)⟩,⟨⟨Z554,Z3521,Z554,Z554⟩,(R Z1237 u27 27),Z1889,Z2643⟩,⟨⟨(R u71 Z717 71),Z4034,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,(R Z2060 u72 72),Z2759⟩,⟨⟨(R Z897 u66 66),Z4133,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1583 u91 91),(R (R Z2325 u105 105) u125 125),Z2846⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3299,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),Z1773,(R u57 Z2506 57)⟩,⟨⟨Z596,Z3633,Z596,Z596⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1924 6),Z2660⟩,⟨⟨Z771,Z4057,Z771,Z771⟩,Z1494,(R (R Z2143 u58 58) u170 170),Z2783⟩,⟨⟨Z952,Z4164,Z952,Z952⟩,Z1621,(R u112 Z2358 112),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨Z434,Z3372,Z434,Z434⟩,(R u71 Z1155 71),(R Z1820 u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z632 u69 69),Z3703,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1387,(R u7 Z1968 7),Z2689⟩,⟨⟨(R u65 Z821 65),Z4077,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,(R u107 (R Z2219 u105 105) 107),Z2803⟩,⟨Z992,(R u1 Z1647 1),Z2396,Z2907⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z141,Z141⟩,Z1045,Z1705,(R u112 Z2464 112)⟩,⟨⟨Z501,Z3470,Z501,Z501⟩,Z1202,Z1852,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),Z4018,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1439,Z2023,Z2745⟩,⟨⟨Z875,Z4107,Z875,Z875⟩,Z1550,Z2278,Z2833⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3247,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),(R Z1741 u66 66),(R u112 Z2485 112)⟩,⟨⟨Z564,Z3546,Z564,Z564⟩,(R u121 Z1260 121),(R Z1900 u69 69),Z2647⟩,⟨⟨(R u71 Z726 71),Z4041,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),(R u57 Z2081 57),Z2764⟩,⟨⟨Z911,Z4148,Z911,Z911⟩,Z1587,Z2329,Z2853⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u112 Z3306 112),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1126 7),Z1778,(R u121 Z2523 121)⟩,⟨⟨Z609,Z3644,Z609,Z609⟩,Z1300,(R u70 Z1940 70),(R u60 Z2664 60)⟩,⟨⟨(R u112 Z778 112),Z4062,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1500,Z2161,Z2787⟩,⟨(R Z976 u148 148),Z1627,Z2362,Z2891⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3378,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1172,Z1826,Z2570⟩,⟨⟨(R u6 Z642 6),Z3754,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u60 Z1391 60),(R u7 Z1976 7),(R Z2697 u124 124)⟩,⟨⟨(R u65 Z830 65),Z4084,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,Z2223,Z2807⟩,⟨Z1000,(R u1 Z1655 1),(R u112 Z2410 112),Z2911⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3206 u122 122) u125 125),Z187,Z187⟩,Z1057,(R Z1716 u2 2),(R u112 Z2469 112)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3491,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1212 u72 72),(R Z1875 u5 5),Z2625⟩,⟨⟨(R u7 Z694 7),Z4025,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1453 u61 61) u157 157),(R u112 Z2039 112),(R Z2751 u125 125)⟩,⟨⟨Z882,Z4112,Z882,Z882⟩,Z1563,(R (R Z2297 u61 61) u173 173),Z2837⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3259 u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),(R Z1745 u66 66),(R u57 Z2490 57)⟩,⟨⟨Z574,Z3602,Z574,Z574⟩,Z1270,Z1905,Z2651⟩,⟨⟨(R u71 Z732 71),Z4046,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,Z2122,Z2768⟩,⟨⟨Z928,Z4153,Z928,Z928⟩,(R (R Z1610 u64 64) u160 160),Z2337,Z2857⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3318,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1139 71),(R u107 Z1786 107),(R u121 Z2531 121)⟩,⟨⟨Z616,Z3661,Z616,Z616⟩,Z1312,(R u70 Z1947 70),Z2674⟩,⟨⟨Z792,(R (R Z4066 u27 27) u91 91),Z792,Z792⟩,Z1509,(R (R Z2167 u105 105) u122 122),Z2792⟩,⟨Z981,Z1634,(R u112 Z2367 112),Z2895⟩⟩,⟨⟨⟨Z451,Z3385,Z451,Z451⟩,Z1181,Z1833,Z2579⟩,⟨⟨(R u6 Z650 6),Z3813,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u60 Z1395 60),(R u71 Z1991 71),Z2703⟩,⟨⟨Z847,Z4089,Z847,Z847⟩,Z1529,(R u60 Z2243 60),Z2812⟩,⟨Z1004,(R u65 Z1673 65),(R u112 (R u107 Z2414 107) 112),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3036 121),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1032,(R Z1687 u105 105),(R u107 Z2420 107)⟩,⟨⟨Z460,Z3413,Z460,Z460⟩,Z1190,Z1844,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3824,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1423 u91 91) u124 124),(R u71 Z2000 71),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z860,Z4096,Z860,Z860⟩,Z1534,(R u112 (R u107 Z2256 107) 112),Z2818⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3211,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1069 6),Z1724,(R u112 Z2474 112)⟩,⟨⟨(R Z551 u140 140),Z3506,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1226 57),Z1883,Z2639⟩,⟨⟨(R u7 Z704 7),Z4031,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,Z2049,Z2756⟩,⟨⟨(R Z894 u66 66),Z4119,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1576,Z2311,Z2843⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u112 Z3293 112),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,(R Z1769 u3 3),(R u57 Z2502 57)⟩,⟨⟨Z579,Z3611,Z579,Z579⟩,Z1281,(R u6 Z1920 6),Z2657⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4051,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1491,(R (R Z2140 u58 58) u170 170),Z2780⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4160,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1617,(R Z2353 u48 48),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨Z425,Z3351,Z425,Z425⟩,(R u71 Z1150 71),Z1804,Z2551⟩,⟨⟨(R Z627 u69 69),Z3689,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),Z1958,Z2683⟩,⟨⟨(R u1 Z804 1),(R (R Z4073 u27 27) u91 91),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,(R u107 Z2215 107),Z2800⟩,⟨Z989,Z1639,Z2374,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3178,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z1699,(R u107 Z2425 107)⟩,⟨⟨(R Z469 u66 66),Z3443,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1196,Z1849,Z2594⟩,⟨⟨(R u70 Z674 70),Z4015,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,Z2005,Z2729⟩,⟨⟨(R Z870 u2 2),Z4101,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1543,Z2264,Z2823⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),Z1731,(R u112 Z2482 112)⟩,⟨⟨Z555,Z3524,Z555,Z555⟩,(R u121 Z1249 121),Z1890,Z2644⟩,⟨⟨(R u71 Z720 71),Z4035,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),(R u57 Z2070 57),Z2760⟩,⟨⟨Z898,Z4135,Z898,Z898⟩,Z1584,(R Z2326 u125 125),Z2847⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u112 Z3300 112),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1120 7),(R u107 Z1774 107),(R u121 Z2516 121)⟩,⟨⟨Z599,Z3635,Z599,Z599⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1925 6),(R u60 Z2661 60)⟩,⟨⟨(R u112 Z772 112),Z4058,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1496,Z2154,Z2784⟩,⟨⟨Z963,Z4167,Z963,Z963⟩,Z1623,(R u112 Z2359 112),Z2887⟩⟩,⟨⟨⟨Z437,Z3373,Z437,Z437⟩,(R u71 Z1156 71),(R Z1823 u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,(R u60 Z1388 60),(R u7 Z1971 7),Z2692⟩,⟨⟨(R u65 Z824 65),Z4078,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,(R u107 (R Z2220 u105 105) 107),Z2804⟩,⟨Z995,(R u1 Z1649 1),Z2398,Z2908⟩⟩⟩,⟨⟨⟨⟨Z161,Z3198,Z161,Z161⟩,Z1048,Z1707,(R u112 Z2465 112)⟩,⟨⟨(R u107 Z504 107),Z3471,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1204,Z1860,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z682,Z4019,Z682,Z682⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2033 u8 8) u48 48),(R Z2747 u125 125)⟩,⟨⟨Z876,Z4108,Z876,Z876⟩,(R Z1555 u27 27),Z2280,Z2834⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3256,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),(R Z1742 u66 66),(R u112 Z2486 112)⟩,⟨⟨Z565,Z3550,Z565,Z565⟩,(R u121 Z1261 121),(R Z1901 u69 69),Z2648⟩,⟨⟨(R u71 Z727 71),Z4042,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),(R u57 Z2083 57),Z2765⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4149,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1590,Z2334,Z2854⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u112 Z3310 112),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1127 7),(R u107 Z1780 107),(R u121 Z2525 121)⟩,⟨⟨Z610,Z3645,Z610,Z610⟩,Z1301,(R u70 Z1941 70),(R u60 Z2665 60)⟩,⟨⟨(R u112 Z781 112),(R (R Z4063 u27 27) u91 91),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1502,(R (R Z2164 u105 105) u122 122),Z2788⟩,⟨(R Z977 u148 148),Z1628,Z2363,Z2892⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3380,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1174,Z1828,Z2571⟩,⟨⟨(R u6 Z644 6),Z3755,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,(R u7 Z1977 7),(R Z2698 u124 124)⟩,⟨⟨(R u65 Z832 65),Z4085,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1525,(R u60 Z2237 60),Z2808⟩,⟨Z1001,(R u1 Z1656 1),(R u112 Z2411 112),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3207 u122 122) u125 125),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1060 6),(R Z1718 u2 2),(R u112 Z2470 112)⟩,⟨⟨Z527,Z3495,Z527,Z527⟩,(R Z1215 u72 72),(R Z1876 u5 5),Z2627⟩,⟨⟨(R u7 Z695 7),Z4026,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1454 u61 61) u157 157),(R u112 Z2042 112),(R Z2752 u125 125)⟩,⟨⟨Z884,Z4114,Z884,Z884⟩,Z1564,(R (R Z2299 u61 61) u173 173),Z2838⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3260 u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),Z1746,(R u57 Z2493 57)⟩,⟨⟨Z575,Z3603,Z575,Z575⟩,Z1274,(R u6 Z1912 6),(R u60 Z2652 60)⟩,⟨⟨Z735,Z4047,Z735,Z735⟩,Z1486,Z2124,Z2770⟩,⟨⟨Z931,Z4154,Z931,Z931⟩,(R (R Z1612 u64 64) u160 160),Z2339,Z2858⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3319,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1142 71),(R u107 Z1789 107),(R u121 Z2532 121)⟩,⟨⟨Z618,Z3663,Z618,Z618⟩,(R Z1317 u122 122),(R u70 Z1949 70),Z2676⟩,⟨⟨(R u1 Z795 1),(R (R Z4068 u27 27) u91 91),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,(R (R Z2168 u105 105) u122 122),Z2793⟩,⟨Z984,Z1635,(R u112 Z2368 112),Z2896⟩⟩,⟨⟨⟨Z453,Z3386,Z453,Z453⟩,(R Z1184 u8 8),Z1837,Z2580⟩,⟨⟨(R u6 Z651 6),Z3816,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1412,(R u71 Z1993 71),Z2704⟩,⟨⟨Z849,Z4090,Z849,Z849⟩,Z1530,(R u112 (R u107 Z2250 107) 112),Z2813⟩,⟨Z1022,(R u65 Z1676 65),(R u112 (R u107 Z2415 107) 112),(R u121 Z2936 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u121 (R u107 Z3037 107) 121),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1034,Z1693,(R u107 Z2421 107)⟩,⟨⟨Z463,Z3415,Z463,Z463⟩,Z1191,Z1846,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3854,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1424 u91 91) u124 124),(R u71 Z2002 71),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z863,Z4097,Z863,Z863⟩,Z1536,(R u107 Z2258 107),Z2819⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3231,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1071 6),Z1725,(R u112 Z2475 112)⟩,⟨⟨(R Z552 u140 140),Z3517,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1234 57),Z1884,Z2641⟩,⟨⟨(R u7 Z706 7),Z4032,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,(R u112 Z2051 112),Z2757⟩,⟨⟨(R Z895 u66 66),Z4121,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1581 u91 91),Z2317,Z2844⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3294,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,(R (R Z1771 u3 3) u43 43),(R u57 Z2503 57)⟩,⟨⟨Z580,Z3613,Z580,Z580⟩,Z1286,(R u6 Z1921 6),(R u60 Z2658 60)⟩,⟨⟨(R (R Z763 u8 8) u48 48),Z4052,(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,Z1492,(R (R Z2141 u58 58) u170 170),Z2781⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4161,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1619,(R u112 Z2356 112),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨Z428,Z3352,Z428,Z428⟩,(R u71 Z1152 71),Z1806,Z2553⟩,⟨⟨(R Z628 u69 69),Z3690,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u7 Z1965 7),Z2685⟩,⟨⟨(R u1 Z806 1),(R (R Z4075 u27 27) u91 91),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,(R u107 (R Z2217 u105 105) 107),Z2801⟩,⟨Z990,Z1640,Z2380,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,Z1701,(R u107 Z2427 107)⟩,⟨⟨(R Z472 u66 66),Z3445,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1198,Z1850,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z676 70),Z4016,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1430,Z2011,Z2736⟩,⟨⟨Z872,Z4102,Z872,Z872⟩,Z1544,(R u112 Z2267 112),Z2824⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),Z1733,(R u112 Z2483 112)⟩,⟨⟨Z556,Z3525,Z556,Z556⟩,(R u121 Z1251 121),Z1892,Z2645⟩,⟨⟨(R u71 Z721 71),Z4036,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1477 u125 125),(R u57 Z2072 57),Z2761⟩,⟨⟨Z902,Z4136,Z902,Z902⟩,(R Z1585 u91 91),(R (R Z2327 u105 105) u125 125),Z2849⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u112 Z3304 112),(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1122 7),Z1775,(R u121 Z2519 121)⟩,⟨⟨(R Z601 u5 5),Z3641,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1935 70),(R u60 Z2662 60)⟩,⟨⟨(R u112 Z775 112),Z4059,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1497,Z2156,Z2785⟩,⟨(R Z973 u148 148),Z1624,Z2360,Z2888⟩⟩,⟨⟨⟨Z440,Z3375,Z440,Z440⟩,Z1158,(R Z1824 u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3749,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R u7 Z1973 7),(R Z2694 u124 124)⟩,⟨⟨(R u65 Z826 65),Z4079,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1520,(R u107 Z2221 107),Z2805⟩,⟨Z998,(R u1 Z1650 1),(R (R Z2404 u43 43) u48 48),Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3199,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),Z1710,(R u112 Z2466 112)⟩,⟨⟨(R u107 Z507 107),Z3472,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1207,Z1869,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z686,Z4020,Z686,Z686⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2035 u8 8) u48 48),(R Z2748 u125 125)⟩,⟨⟨Z878,Z4109,Z878,Z878⟩,(R Z1557 u27 27),Z2281,Z2835⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3257,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1093 70),(R Z1743 u66 66),(R u112 Z2487 112)⟩,⟨⟨Z566,Z3553,Z566,Z566⟩,(R Z1263 u91 91),(R Z1902 u69 69),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z729 71),Z4043,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R Z2086 u43 43),Z2766⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4151,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1601,Z2335,Z2855⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z3312 u124 124),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1129 7),(R u107 Z1783 107),(R u121 Z2528 121)⟩,⟨⟨Z612,Z3649,Z612,Z612⟩,Z1303,(R u70 Z1944 70),Z2666⟩,⟨⟨(R u112 Z784 112),(R (R Z4064 u27 27) u91 91),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1505,(R Z2165 u105 105),Z2790⟩,⟨Z978,Z1629,Z2365,Z2893⟩⟩,⟨⟨⟨Z448,Z3382,Z448,Z448⟩,Z1176,Z1829,Z2573⟩,⟨⟨(R u6 Z647 6),Z3756,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u60 Z1393 60),(R u7 Z1978 7),(R Z2699 u124 124)⟩,⟨⟨Z840,Z4086,Z840,Z840⟩,Z1526,Z2238,Z2809⟩,⟨Z1002,(R Z1661 u161 161),(R u112 Z2412 112),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z3208 u125 125),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1063 6),Z1720,(R u112 Z2471 112)⟩,⟨⟨Z538,Z3500,Z538,Z538⟩,Z1216,Z1879,Z2629⟩,⟨⟨(R u7 Z700 7),Z4027,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,Z2043,Z2753⟩,⟨⟨Z886,Z4116,Z886,Z886⟩,Z1569,(R (R Z2301 u61 61) u173 173),Z2839⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3261 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),Z1749,(R u57 Z2496 57)⟩,⟨⟨Z576,Z3606,Z576,Z576⟩,Z1275,(R u6 Z1914 6),Z2654⟩,⟨⟨Z739,(R (R Z4048 u27 27) u91 91),Z739,Z739⟩,Z1487,Z2126,Z2771⟩,⟨⟨Z937,Z4156,Z937,Z937⟩,(R (R Z1613 u64 64) u160 160),Z2346,Z2859⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3320,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1144 71),(R Z1795 u67 67),Z2541⟩,⟨⟨Z619,Z3665,Z619,Z619⟩,(R Z1318 u122 122),(R u70 Z1950 70),Z2677⟩,⟨⟨(R u1 Z798 1),(R (R Z4070 u27 27) u91 91),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,(R Z2169 u122 122),Z2794⟩,⟨Z985,Z1636,(R u112 Z2369 112),Z2897⟩⟩,⟨⟨⟨Z454,Z3388,Z454,Z454⟩,(R Z1186 u8 8),Z1839,Z2583⟩,⟨⟨(R u6 Z653 6),Z3817,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1413,(R u71 Z1994 71),Z2706⟩,⟨⟨Z854,Z4091,Z854,Z854⟩,Z1531,(R u107 Z2251 107),Z2814⟩,⟨(R Z1025 u5 5),(R u65 Z1679 65),(R u112 Z2416 112),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u121 (R u107 Z3039 107) 121),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1035,Z1695,Z2422⟩,⟨⟨Z466,Z3417,Z466,Z466⟩,Z1193,Z1847,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1425 u91 91) u124 124),(R u71 Z2003 71),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z866 u2 2),Z4098,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1537,(R u112 Z2260 112),Z2820⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1073 6),Z1727,(R u112 Z2476 112)⟩,⟨⟨(R Z553 u140 140),Z3519,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1235 57),Z1886,Z2642⟩,⟨⟨(R u71 Z714 71),(R (R Z4033 u27 27) u91 91),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R u112 Z2054 112),Z2758⟩,⟨⟨(R Z896 u66 66),Z4122,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1582 u91 91),(R (R Z2323 u105 105) u125 125),Z2845⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u112 Z3298 112),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),(R (R Z1772 u3 3) u43 43),(R u57 Z2505 57)⟩,⟨⟨Z590,Z3632,Z590,Z590⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1923 6),Z2659⟩,⟨⟨Z768,Z4056,Z768,Z768⟩,Z1493,(R (R Z2142 u58 58) u170 170),Z2782⟩,⟨⟨Z951,Z4163,Z951,Z951⟩,Z1620,(R u112 Z2357 112),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨Z431,Z3353,Z431,Z431⟩,(R u71 Z1153 71),Z1812,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z631 u69 69),Z3696,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1386,(R u7 Z1967 7),Z2686⟩,⟨⟨(R u1 Z811 1),(R (R Z4076 u27 27) u91 91),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,(R u107 (R Z2218 u105 105) 107),Z2802⟩,⟨Z991,(R u1 Z1644 1),Z2382,Z2906⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1043,Z1704,(R u112 Z2463 112)⟩,⟨⟨Z474,Z3446,Z474,Z474⟩,Z1200,Z1851,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u70 Z677 70),(R (R Z4017 u27 27) u91 91),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1431,Z2017,Z2742⟩,⟨⟨Z873,Z4106,Z873,Z873⟩,Z1549,Z2276,Z2829⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3244,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1086 70),Z1736,(R u112 Z2484 112)⟩,⟨⟨Z559,Z3545,Z559,Z559⟩,(R u121 Z1252 121),Z1895,Z2646⟩,⟨⟨(R u71 Z723 71),Z4037,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R u57 Z2074 57),Z2762⟩,⟨⟨Z905,Z4147,Z905,Z905⟩,(R Z1586 u91 91),(R (R Z2328 u105 105) u125 125),Z2850⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3305,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1124 7),(R u107 Z1777 107),(R u121 Z2522 121)⟩,⟨⟨(R Z602 u5 5),Z3642,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1938 70),Z2663⟩,⟨⟨Z777,Z4061,Z777,Z777⟩,Z1499,Z2158,Z2786⟩,⟨(R Z975 u148 148),Z1626,Z2361,Z2890⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3376,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1163,(R Z1825 u164 164),Z2568⟩,⟨⟨(R u6 Z641 6),Z3752,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u60 Z1390 60),(R u7 Z1974 7),(R Z2695 u124 124)⟩,⟨⟨(R u65 Z828 65),Z4083,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1522,(R u107 (R Z2222 u105 105) 107),Z2806⟩,⟨Z999,(R u1 Z1653 1),(R u112 (R u107 Z2409 107) 112),Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z3205 u122 122) u125 125),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1053 u69 69),(R Z1715 u2 2),(R u112 Z2467 112)⟩,⟨⟨(R u107 Z513 107),Z3488,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1210 u72 72),(R Z1874 u5 5),Z2623⟩,⟨⟨(R u7 Z691 7),Z4021,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1452 u61 61) u157 157),Z2038,(R Z2750 u125 125)⟩,⟨⟨Z880,Z4111,Z880,Z880⟩,Z1562,Z2283,Z2836⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z3258 u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1095 70),(R Z1744 u66 66),Z2488⟩,⟨⟨Z569,Z3555,Z569,Z569⟩,Z1269,(R Z1904 u69 69),Z2650⟩,⟨⟨(R u71 Z730 71),Z4044,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1482,Z2117,Z2767⟩,⟨⟨Z925,Z4152,Z925,Z925⟩,(R (R Z1609 u64 64) u160 160),Z2336,Z2856⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3317,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),Z1784,(R u121 Z2529 121)⟩,⟨⟨Z613,Z3651,Z613,Z613⟩,Z1309,(R u70 Z1946 70),(R u60 Z2667 60)⟩,⟨⟨(R Z786 u72 72),(R (R Z4065 u27 27) u91 91),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1508,(R (R Z2166 u105 105) u122 122),Z2791⟩,⟨Z980,Z1630,(R u112 Z2366 112),Z2894⟩⟩,⟨⟨⟨Z450,Z3384,Z450,Z450⟩,Z1178,Z1831,Z2577⟩,⟨⟨(R u6 Z648 6),Z3810,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u60 Z1394 60),(R u71 Z1988 71),Z2700⟩,⟨⟨Z845,Z4088,Z845,Z845⟩,Z1528,(R u60 Z2239 60),Z2811⟩,⟨Z1003,(R u65 Z1670 65),(R u112 (R u107 Z2413 107) 112),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z3209 u122 122) u125 125),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1065 6),Z1721,(R u112 Z2472 112)⟩,⟨⟨Z540,Z3501,Z540,Z540⟩,(R u57 Z1223 57),Z1880,Z2630⟩,⟨⟨(R u7 Z701 7),Z4028,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1459,(R u112 Z2045 112),Z2754⟩,⟨⟨Z889,Z4117,Z889,Z889⟩,Z1570,(R (R Z2302 u61 61) u173 173),Z2840⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3263 u125 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1102 70),Z1752,(R u57 Z2497 57)⟩,⟨⟨Z577,Z3608,Z577,Z577⟩,Z1277,(R u6 Z1915 6),(R u60 Z2655 60)⟩,⟨⟨Z745,Z4049,Z745,Z745⟩,Z1488,Z2135,Z2776⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4157,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1614,Z2348,Z2863⟩⟩,⟨⟨⟨Z421,Z3321,Z421,Z421⟩,(R u71 Z1146 71),Z1799,Z2547⟩,⟨⟨Z622,Z3668,Z622,Z622⟩,(R Z1319 u122 122),(R u70 Z1951 70),Z2679⟩,⟨⟨(R u1 Z800 1),(R (R Z4071 u27 27) u91 91),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,(R u107 Z2201 107),Z2796⟩,⟨Z986,Z1637,(R u112 Z2371 112),Z2899⟩⟩,⟨⟨⟨Z457,Z3390,Z457,Z457⟩,(R Z1187 u8 8),Z1841,Z2586⟩,⟨⟨(R u70 Z661 70),Z3818,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,(R u71 Z1997 71),Z2707⟩,⟨⟨Z856,Z4093,Z856,Z856⟩,Z1532,(R u107 Z2253 107),Z2815⟩,⟨(R Z1027 u5 5),(R u65 Z1682 65),(R u112 Z2418 112),(R u121 Z2943 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
