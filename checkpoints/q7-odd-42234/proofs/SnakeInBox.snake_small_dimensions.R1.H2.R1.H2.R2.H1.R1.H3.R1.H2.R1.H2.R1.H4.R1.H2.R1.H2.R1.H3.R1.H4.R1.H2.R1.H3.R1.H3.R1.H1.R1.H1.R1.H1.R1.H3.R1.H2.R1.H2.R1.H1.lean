import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2474300 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 1026937276964839556) (lf 59930565189709)) (node (node (lf 12013756563) (lf 3441009) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 121510330785941) (lf 13577312605488510992464)) (node (node (lf 120407194820755) (lf 15301927012) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 139103053766869) (lf 8255135803)) (node (node (lf 12013838499) (lf 125356405981236) (lf 12013838499) (lf 12013838499)) (lf 35738221977629) (lf 15638225063) (lf 3178765))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 129207314784459) (lf 139104127639781)) (node (node (lf 99516339658901) (lf 3473785) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 136903762026649) (lf 141303419314353)) (node (node (lf 85837127663781805736280084) (lf 1638417) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279119897) (lf 778271) (lf 140754468831420)) (node (node (lf 95119098552483) (lf 1638464) (lf 95119098552483) (lf 95119098552483)) (lf 851282596235411612) (lf 1621357445551783976) (lf 3293461))) (node (node (node (lf 1679533) (lf 3359067) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 86871620378758) (lf 3408255) (lf 86871620378758) (lf 86871620378758)) (lf 33538661720085) (lf 122610379350171) (lf 17114800375)) (node (node (lf 6375612447) (lf 17046683665) (lf 6375612447) (lf 6375612447)) (lf 33539064487979) (lf 193520355475536) (lf 141304358953151)) (node (node (lf 3154452519) (lf 17047289982) (lf 3154452519) (lf 3154452519)) (lf 69823216705583) (lf 128108474212521) (lf 3227941))) (node (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 132505178579145) (lf 140203907735759)) (node (node (lf 7969822186296669536392) (lf 15301910628) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571364) (lf 8389369947) (lf 141303956054201)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 195720318328868) (lf 141304224751857)) (node (node (lf 89464347790445215167578120) (lf 136354743648356) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356162593) (lf 130307900137643) (lf 3457325)))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 128107668906181) (lf 68727060930661)) (node (node (lf 29139004497941) (lf 3539313) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 119311307415701) (lf 13577312605488242360368)) (node (node (lf 981871590655615122) (lf 16912539772) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639541) (lf 139103053717709) (lf 68726792364093)) (node (node (lf 15235080355) (lf 138550545711156) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 16577847463) (lf 3293453))) (node (node (node (lf 237585) (lf 3342673) (lf 237585) (lf 237585)) (lf 1053944579064430763) (lf 1679437) (lf 139104127639725)) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1080961228892078224) (lf 136354006204568) (lf 9445818464107209818288)) (node (node (lf 14832345243) (lf 14630469649) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 69825364451359) (lf 1153060608667254972)) (node (node (lf 125905692565667) (lf 15704342592) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022027194524) (lf 15638241449) (lf 3490073))) (node (node (node (lf 385055) (lf 3539291) (lf 385055) (lf 385055)) (lf 12684992683) (lf 14027448523) (lf 62129856929839)) (node (node (lf 10330428900450345598996) (lf 3539327) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464594523139899412) (lf 122610245066955) (lf 25233924200)) (node (node (lf 4228112407) (lf 102264782405656) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550600218) (lf 193520221159456) (lf 140204310388959)) (node (node (lf 11745435815) (lf 131955623329876) (lf 11745435815) (lf 11745435815)) (lf 140200551866543) (lf 136904835670185) (lf 3227943))) (node (node (node (lf 663569) (lf 3342697) (lf 663569) (lf 663569)) (lf 7449468971) (lf 14698586323) (lf 16040943791)) (node (node (lf 50029859676187) (lf 16912523388) (lf 50029859676187) (lf 50029859676187)) (lf 846777897163456660) (lf 51133398294557) (lf 1153058410315055288)) (node (node (lf 2214846489) (lf 119858042454056) (lf 2214846489) (lf 2214846489)) (lf 855786745484361882) (lf 130307497681061) (lf 141304157634800)) (node (node (lf 101716168335525) (lf 136355146301546) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779568176) (lf 129207851638955) (lf 3211569)))) (node (node (node (node (lf 1351813) (lf 3309885) (lf 1351813) (lf 1351813)) (lf 1342130966160048171) (lf 1044953874766045380) (lf 68727060930605)) (node (node (lf 1243039678521868309) (lf 3473779) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 35737416605737) (lf 990910679573217428) (lf 132507192107185)) (node (node (lf 1946378261) (lf 11274616849) (lf 1946378261) (lf 1946378261)) (lf 3825541145) (lf 1135028616763703452) (lf 14020088513050138345532)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (lf 95509714816837451367415836) (lf 135255501324454) (lf 3244303))) (node (node (node (lf 1286289) (lf 3473749) (lf 1286289) (lf 1286289)) (lf 3020251173) (lf 1495254456089575501) (lf 139104396091597)) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (lf 483379) (lf 1794139) (lf 24831279154)) (node (node (lf 12684861589) (lf 15704342545) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 139652943790286) (lf 1720444884832075870)) (node (node (lf 125906229469349) (lf 17046683712) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244511) (lf 16712016073) (lf 3244315))) (node (node (node (lf 1695889) (lf 3375457) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 16040714443) (lf 1648386740300103726)) (node (node (lf 119309428007063) (lf 10201636888) (lf 119309428007063) (lf 119309428007063)) (lf 101716973740181) (lf 999920078253867210) (lf 206716307046456)) (node (node (lf 10805829783) (lf 119856968712216) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 1925347) (lf 1153061708850118878)) (node (node (lf 26940786663461) (lf 125358956118106) (lf 26940786663461) (lf 26940786663461)) (lf 139650796044446) (lf 1630370142700273771) (lf 3424553))) (node (node (node (lf 1712273) (lf 3457387) (lf 1712273) (lf 1712273)) (lf 91277957943850287122169894) (lf 1744981) (lf 17114718383)) (node (node (lf 1270064574955225115) (lf 10201653272) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 4228276263) (lf 8389369941) (lf 8389615723)) (node (node (lf 4362346525) (lf 136350717116456) (lf 4362346525) (lf 4362346525)) (lf 35738222026781) (lf 128108474179749) (lf 3449251)) (node (node (lf 101716168335497) (lf 138554572243056) (lf 101716168335497) (lf 101716168335497)) (lf 11806208974138999439392) (lf 1062978719843958954) (lf 3424565)))) (node (node (node (node (lf 1368199) (lf 3440961) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 1044953874766045320) (lf 132507057873125)) (node (node (lf 117108257235091) (lf 3375481) (lf 117108257235091) (lf 117108257235091)) (lf 91882494582086001678942224) (lf 778263) (lf 141303419347177)) (node (node (lf 6241394717) (lf 12482723857) (lf 6241394717) (lf 6241394717)) (lf 35737953542169) (lf 778331) (lf 141304224653501)) (node (node (lf 55528894341157) (lf 131953878499386) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 66528037642341) (lf 3178773))) (node (node (node (lf 1417349) (lf 3408215) (lf 1417349) (lf 1417349)) (lf 4094042157) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 253975) (lf 3506557) (lf 253975) (lf 253975)) (lf 12550824099) (lf 12765696389844770185242) (lf 1859795)) (node (node (lf 1302559) (lf 16643981329) (lf 1302559) (lf 1302559)) (lf 136351858360472) (lf 6376104017) (lf 1720444884026638398)) (node (node (lf 8412526037914533249156) (lf 15705112682) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523358271) (lf 132506789388489) (lf 3178785))) (node (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 7583965261) (lf 132507192090799)) (node (node (lf 119309428072601) (lf 1089600) (lf 119309428072601) (lf 119309428072601)) (lf 103916265447589) (lf 999919527894007962) (lf 136905775456441)) (node (node (lf 12819095707) (lf 136349643374616) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 195720318353509) (lf 1148553160883421374)) (node (node (lf 57728185999399) (lf 138553095848026) (lf 57728185999399) (lf 57728185999399)) (lf 35738356260921) (lf 1630370142700265514) (lf 3162411))) (node (node (node (lf 14161191059) (lf 3309935) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 22817710100) (lf 62129856946225)) (node (node (lf 102814874558611) (lf 1105984) (lf 102814874558611) (lf 102814874558611)) (lf 1396149973103820822) (lf 68725718556749) (lf 8523833435)) (node (node (lf 88521290481808) (lf 12080119860) (lf 88521290481808) (lf 88521290481808)) (lf 68723570860085) (lf 1044961022799544484) (lf 3383707)) (node (node (lf 128105521225897) (lf 139654889193596) (lf 128105521225897) (lf 128105521225897)) (lf 125908377247941) (lf 68727060930667) (lf 3359031))))) (node (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 119311039013061) (lf 59930565189677)) (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 117112149942421) (lf 13577312605488510992432)) (node (node (lf 120409073901723) (lf 15704580202) (lf 120409073901723) (lf 120409073901723)) (lf 4362543157) (lf 121510733455517) (lf 114248139091603012690067514)) (node (node (lf 15235063971) (lf 128654940913716) (lf 15235063971) (lf 15235063971)) (lf 68723839311925) (lf 16577847529) (lf 3195149))) (node (node (node (lf 6198790635083801870468) (lf 3391821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 129207314800843) (lf 130307900350669)) (node (node (lf 117108525703317) (lf 3506553) (lf 117108525703317) (lf 117108525703317)) (lf 797232803100295312) (lf 136903761928345) (lf 9445818464107210014928)) (node (node (lf 10805813403) (lf 1638545) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 8523603999) (lf 140754468700348)) (node (node (lf 99517145063587) (lf 14227767360) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429913260) (lf 16175145189) (lf 3375385))) (node (node (node (lf 918828892453732484) (lf 3391835) (lf 918828892453732484) (lf 918828892453732484)) (lf 90673421238059478307651620) (lf 15906480325) (lf 9298240007367613317292)) (node (node (lf 86871553228934) (lf 3441023) (lf 86871553228934) (lf 86871553228934)) (lf 11363464596172608782372) (lf 121510733439179) (lf 2040055)) (node (node (lf 2080595991) (lf 17046839422) (lf 2080595991) (lf 2080595991)) (lf 94902964506261946789871642) (lf 193520355475488) (lf 141304358887647)) (node (node (lf 161631296618535) (lf 119860995244116) (lf 161631296618535) (lf 161631296618535)) (lf 69823216705567) (lf 136905372803273) (lf 3309861))) (node (node (node (lf 139273) (lf 3457381) (lf 139273) (lf 139273)) (lf 7449485359) (lf 941365585509941392) (lf 140203907735727)) (node (node (lf 7969822190145161576584) (lf 15704563818) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571348) (lf 6241869853) (lf 136904835801273)) (node (node (lf 8191210140627843104918) (lf 11274813480) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 130307766132963) (lf 141304291885304)) (node (node (lf 89464347826477860678582280) (lf 138553766936676) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738222010401) (lf 131407411962059) (lf 3522861)))) (node (node (node (node (lf 89070240841860) (lf 3522875) (lf 89070240841860) (lf 89070240841860)) (lf 58827831877675) (lf 119310502109321) (lf 62129722662989)) (node (node (lf 46732801155093) (lf 3359091) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622121) (lf 121510330671253) (lf 13577312604388730732592)) (node (node (lf 981886983818403986) (lf 17046757502) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362543145) (lf 139103053717661) (lf 1711436586065690716)) (node (node (lf 12013887651) (lf 139650057355316) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 135255904026850) (lf 3326221))) (node (node (node (lf 368657) (lf 3375445) (lf 368657) (lf 368657)) (lf 1053944578930204834) (lf 6241787981) (lf 139104396091621)) (node (node (lf 7822122132367603810436) (lf 3195259) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466419) (lf 1117012018828214424) (lf 9445818464106941382832)) (node (node (lf 10805813397) (lf 14630920282) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 8523603999) (lf 2089087)) (node (node (lf 125906229436579) (lf 16107044928) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 16712081641) (lf 3522841))) (node (node (node (lf 148437157003280) (lf 3178845) (lf 148437157003280) (lf 148437157003280)) (lf 15906218155) (lf 14966989007) (lf 69826572574767)) (node (node (lf 10330428896601853558792) (lf 1106053) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608667668) (lf 122610245066907) (lf 206716307046456)) (node (node (lf 6375596055) (lf 10201071640) (lf 6375596055) (lf 6375596055)) (lf 94905178124557991190806554) (lf 1876195) (lf 140204310388927)) (node (node (lf 11745419427) (lf 136353669906516) (lf 11745419427) (lf 11745419427)) (lf 140200551866527) (lf 9150666052578913616040) (lf 3309863))) (node (node (node (lf 1187977) (lf 3359083) (lf 1187977) (lf 1187977)) (lf 4228243495) (lf 14295916691) (lf 140203773485263)) (node (node (lf 50031738724379) (lf 17046741118) (lf 50031738724379) (lf 50031738724379)) (lf 4228325427) (lf 68725718605901) (lf 1121531562716496056)) (node (node (lf 4362346527) (lf 125355600674856) (lf 4362346527) (lf 4362346527)) (lf 1548349) (lf 125909316706469) (lf 3219847)) (node (node (lf 92919941079177) (lf 138554169589866) (lf 92919941079177) (lf 92919941079177)) (lf 11806208975238779568160) (lf 1071986469458690250) (lf 3309873)))) (node (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (lf 102816082665643) (lf 972891882211803272) (lf 68726792429645)) (node (node (lf 1243039680132513813) (lf 3506547) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 62126769446957) (lf 972894631594852500) (lf 141303419363561)) (node (node (lf 6241361947) (lf 11275477032) (lf 6241361947) (lf 6241361947)) (lf 8120639529) (lf 1135028616763637916) (lf 14020088513050138345532)) (node (node (lf 29140078370853) (lf 119859250413626) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 135255904026790) (lf 3260687))) (node (node (node (lf 1417361) (lf 3490133) (lf 1417361) (lf 1417361)) (lf 4094009387) (lf 14027432139) (lf 139104396091565)) (node (node (lf 2080579607) (lf 3416479) (lf 2080579607) (lf 2080579607)) (lf 12550840499) (lf 1558312547588472923) (lf 2023651)) (node (node (lf 14832345237) (lf 15704662122) (lf 14832345237) (lf 14832345237)) (lf 101716906541208) (lf 122610177917086) (lf 1720444884832075838)) (node (node (lf 125906229502117) (lf 14228717652) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956091) (lf 16712016041) (lf 3277083))) (node (node (node (lf 1302663) (lf 3408225) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 16040845519) (lf 16175194347)) (node (node (lf 101715094446217) (lf 11275378728) (lf 101715094446217) (lf 101715094446217)) (lf 103915996995749) (lf 999920078253867162) (lf 141303956299993)) (node (node (lf 12819112095) (lf 125354526933016) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 1859747) (lf 1153061708850118846)) (node (node (lf 22542605918217) (lf 128657491050586) (lf 22542605918217) (lf 22542605918217)) (lf 1144019321196232862) (lf 13355992209000642732074) (lf 3457321))) (node (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 22817767509) (lf 9372026984762365821102)) (node (node (lf 1270064576834289691) (lf 11275395112) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 4228276247) (lf 6241820701) (lf 8389615707)) (node (node (lf 4362346521) (lf 138549740404776) (lf 4362346521) (lf 4362346521)) (lf 68723839311931) (lf 130307497435301) (lf 3482023)) (node (node (lf 101716705222821) (lf 139654083887216) (lf 101716705222821) (lf 101716705222821)) (lf 117111747322053) (lf 1071985919098699946) (lf 3473717)))) (node (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 8560262142083443753096) (lf 139104396091627)) (node (node (lf 99516339626131) (lf 3408249) (lf 99516339626131) (lf 99516339626131)) (lf 97318524526761) (lf 22952001558) (lf 141303419347153)) (node (node (lf 4093878293) (lf 12483436602) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 8523604059) (lf 141304224522429)) (node (node (lf 1315079681447624741) (lf 136351925076026) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 139100906021021) (lf 62129454227497) (lf 3195157))) (node (node (node (lf 1679493) (lf 3424599) (lf 1679493) (lf 1679493)) (lf 7315267629) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 87421443301523) (lf 3539325) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 1558312547588464666) (lf 1859763)) (node (node (lf 2214846491) (lf 16644186232) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 6376103969) (lf 14093884496544365527102)) (node (node (lf 8412526040113556504708) (lf 16107765872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956079) (lf 132506789388457) (lf 3277089))) (node (node (node (lf 1695903) (lf 3539297) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 1513271052884082704) (lf 17114734831)) (node (node (lf 6789122479188201341064) (lf 1638533) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 1810525) (lf 136905775325369)) (node (node (lf 14966579355) (lf 138548666662936) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 1603340847951945764) (lf 141304359002361)) (node (node (lf 57727649128485) (lf 139652607492186) (lf 57727649128485) (lf 57727649128485)) (lf 35738356260913) (lf 131407546245323) (lf 3195179))) (node (node (node (lf 10403111059) (lf 3342703) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 119311307530437) (lf 62129856913489)) (node (node (lf 120407060603027) (lf 1638535) (lf 120407060603027) (lf 120407060603027)) (lf 1396146674166186006) (lf 68725718556701) (lf 8523833403)) (node (node (lf 88521156264080) (lf 13423247412) (lf 88521156264080) (lf 88521156264080)) (lf 68723570860077) (lf 1062975421309026468) (lf 3178761)) (node (lf 128104984289417) (lf 954875284611965060) (lf 62129722712141) (lf 3408183))))) (node (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 128107132035269) (lf 68726792478797)) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 121510599237829) (lf 111225344864161882050265136)) (node (node (lf 120409073868947) (lf 16107233392) (lf 120409073868947) (lf 120409073868947)) (lf 3825639465) (lf 139103053766861) (lf 2072701)) (node (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 16040927399) (lf 3244301))) (node (node (node (lf 7379382255801213173892) (lf 3178833) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837765199746654370) (lf 119860593524939) (lf 130307900350637)) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (lf 1080961229026328720) (lf 136354006204616) (lf 9445818464107210014896)) (node (node (lf 10537361557) (lf 14227767313) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 8523604059) (lf 1153060608667254972)) (node (node (lf 125905424130211) (lf 14630469696) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429913244) (lf 16712016101) (lf 3408153))) (node (node (node (lf 253969) (lf 3440987) (lf 253969) (lf 253969)) (lf 11879686315) (lf 15906611405) (lf 1957999)) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (lf 11363464596172608782356) (lf 121510733439131) (lf 2089207)) (node (node (lf 4228112411) (lf 92369177608216) (lf 4228112411) (lf 4228112411)) (lf 94905178124558541550665770) (lf 1585318752055590944) (lf 141304358887615)) (node (node (lf 96218610196643) (lf 125358553464916) (lf 96218610196643) (lf 96218610196643)) (lf 8523341871) (lf 136905372803241) (lf 3162407))) (node (node (node (lf 270353) (lf 3506533) (lf 270353) (lf 270353)) (lf 3154468903) (lf 1080978823360118928) (lf 17114718443)) (node (node (lf 7969822190145161560200) (lf 16107217008) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828761849185206420) (lf 51133398294605) (lf 1153058410315186392)) (node (node (lf 1318945) (lf 13423149096) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 128108474425541) (lf 141304291885296)) (node (node (lf 89464347826477860678565896) (lf 139653278580836) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738221944865) (lf 131407411962027) (lf 3522863)))) (node (node (node (node (lf 1122437) (lf 3195197) (lf 1122437) (lf 1122437)) (lf 58827831894059) (lf 128106595131529) (lf 62129722662957)) (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (lf 62125695688745) (lf 990910679573217476) (lf 141303419363565)) (node (node (lf 1286173) (lf 10200743953) (lf 1286173) (lf 1286173)) (lf 4362543129) (lf 1135028616763703500) (lf 1711436586065690684)) (node (node (lf 15235113123) (lf 12482773050) (lf 15235113123) (lf 15235113123)) (lf 95507501207548606221221916) (lf 1108016365787955366) (lf 3162383))) (node (node (node (lf 630801) (lf 3391829) (lf 630801) (lf 630801)) (lf 1417261) (lf 7315529805) (lf 132507057823949)) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 434227) (lf 136354006106264) (lf 9445818463007429755056)) (node (node (lf 12684894365) (lf 15301640209) (lf 12684894365) (lf 12684894365)) (lf 136901614280873) (lf 140202699612367) (lf 69827243532351)) (node (node (lf 99517413531813) (lf 16643981376) (lf 99517413531813) (lf 99517413531813)) (lf 4362592315) (lf 16175145161) (lf 3162395))) (node (node (node (lf 1302673) (lf 3277149) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 16040730831) (lf 69826438324271)) (node (node (lf 10330428900450345598984) (lf 1089553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103916265447603) (lf 122610245001371) (lf 25233924152)) (node (node (lf 6375858207) (lf 13423018008) (lf 6375858207) (lf 6375858207)) (lf 105016045559987) (lf 15772459235) (lf 140204310257855)) (node (node (lf 783718705347707014) (lf 138552693194836) (lf 783718705347707014) (lf 783718705347707014)) (lf 105015844126878) (lf 1925227) (lf 3375401))) (node (node (node (lf 1319057) (lf 3391851) (lf 1319057) (lf 1319057)) (lf 7449468967) (lf 14698569875) (lf 140203773485231)) (node (node (lf 50031738740763) (lf 1105937) (lf 50031738740763) (lf 50031738740763)) (lf 3825623063) (lf 68725718605853) (lf 1153058409375531192)) (node (node (lf 35736342732825) (lf 128654135607336) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 130307766132933) (lf 3350935)) (node (node (lf 128104447402149) (lf 139653681234026) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779502624) (lf 1071986469458690218) (lf 3375413)))) (node (node (node (node (lf 1122439) (lf 3375425) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 1044949476249731208) (lf 68726792429613)) (node (node (lf 86321931657363) (lf 3539315) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446953) (lf 990909030104334484) (lf 141303419363537)) (node (node (lf 2214830101) (lf 12080021521) (lf 2214830101) (lf 2214830101)) (lf 8120639513) (lf 1135028616360984732) (lf 1711436585126035516)) (node (node (lf 55528357437477) (lf 125356808634426) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 135255903977638) (lf 3293455))) (node (node (node (lf 1679505) (lf 3539285) (lf 1679505) (lf 1679505)) (lf 7315234859) (lf 13758980293) (lf 139104127590605)) (node (node (lf 2080579607) (lf 3441021) (lf 2080579607) (lf 2080579607)) (lf 12148170915) (lf 1558297154291458074) (lf 2023635)) (node (node (lf 14832607389) (lf 16107044881) (lf 14832607389) (lf 14832607389)) (lf 136351858458792) (lf 139652943790238) (lf 1720444884831944766)) (node (node (lf 6641602578041397330052) (lf 14631370842) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592303) (lf 15638012073) (lf 3391773))) (node (node (node (lf 1433735) (lf 3440993) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 1071978771065200842) (lf 140203907735787)) (node (node (lf 119307280490633) (lf 12080685108) (lf 119307280490633) (lf 119307280490633)) (lf 103915996995733) (lf 999920078253801626) (lf 141303956299961)) (node (node (lf 14966595743) (lf 128653061865496) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 15772442787) (lf 1153061708849987774)) (node (node (lf 26940786663433) (lf 131956025983066) (lf 26940786663433) (lf 26940786663433)) (lf 139650795946142) (lf 1630363545496281130) (lf 3506473))) (node (node (node (lf 10403094675) (lf 3162479) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 186923151433748) (lf 1974385)) (node (node (lf 102815008792731) (lf 12080701492) (lf 102815008792731) (lf 102815008792731)) (lf 3422871575) (lf 8389369933) (lf 8389615675)) (node (node (lf 87045020344130017658339344) (lf 139649252048936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504365) (lf 1062977070778040516) (lf 3514795)) (node (node (lf 128104984289445) (lf 138555109113976) (lf 128104984289445) (lf 128104984289445)) (lf 125907840344261) (lf 1941613) (lf 3506485)))) (node (node (node (node (lf 145137145610249) (lf 3506497) (lf 145137145610249) (lf 145137145610249)) (lf 102816082649251) (lf 120410416455883) (lf 132507057873101)) (node (node (lf 117108525670547) (lf 3424633) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 136903762026697) (lf 132507057660081)) (node (node (lf 6241361941) (lf 524305) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 6376087583) (lf 139104127525053)) (node (node (lf 1315106069726691365) (lf 138550948364346) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 139100905971885) (lf 66527500738601) (lf 3227925))) (node (node (node (lf 1417373) (lf 3490135) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 711652314142883974) (lf 3359103) (lf 711652314142883974) (lf 711652314142883974)) (lf 837768498751226002) (lf 122610379350227) (lf 1728691)) (node (node (lf 2214846487) (lf 16912449553) (lf 2214846487) (lf 2214846487)) (lf 34638710399019) (lf 6376005665) (lf 141304358953199)) (node (node (lf 8412526040113757855876) (lf 16644636792) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823350956063) (lf 136904835899593) (lf 3178789))) (node (node (node (lf 1695919) (lf 3375461) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 114912858317001) (lf 16175194319)) (node (node (lf 7969714099905612644488) (lf 14228168788) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973625493) (lf 6241869909) (lf 141303956185305)) (node (node (lf 12819095703) (lf 139648178307096) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 1603340847951945764) (lf 141304359002353)) (node (node (lf 89462576903014139050622984) (lf 128658162139236) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356260897) (lf 131407546245291) (lf 3260715))) (node (node (node (lf 12013723795) (lf 3375473) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 119311307530389) (lf 62129856716849)) (node (node (lf 120409073885339) (lf 14228185172) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973103722518) (lf 105181121517887267174711324) (lf 8255266907)) (node (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 1062977070777794724) (lf 3211529)) (node (lf 6789194545579406164104) (lf 1026932878649892996) (lf 62129722712109) (lf 3424567))))) (node (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 114912455598217) (lf 68726792478765)) (node (node (lf 1220629) (lf 3506545) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 121510599237781) (lf 13577312605488510795824)) (node (node (lf 837756402579759250) (lf 16644104312) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639449) (lf 139103053766813) (lf 68727731888189)) (node (node (lf 12013854883) (lf 136351522422836) (lf 12013854883) (lf 12013854883)) (lf 68723839311901) (lf 16577798311) (lf 3260685))) (node (node (node (lf 7379454313395251101828) (lf 3211601) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 128656686547147) (lf 139104127639757)) (node (node (lf 117110136348821) (lf 3162491) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026295952) (lf 119311240331416) (lf 8892402629997261095088)) (node (node (lf 12684861595) (lf 14228267092) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 6376087583) (lf 139104060407996)) (node (node (lf 99517413499043) (lf 15301640256) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022429847708) (lf 15638241481) (lf 3424537))) (node (node (node (lf 385041) (lf 3490139) (lf 385041) (lf 385041)) (lf 11611234469) (lf 8707854109071898132676) (lf 69826572574827)) (node (node (lf 18143619768341) (lf 3506559) (lf 18143619768341) (lf 18143619768341)) (lf 11363446580124630417428) (lf 121510733373595) (lf 2039929)) (node (node (lf 6375596059) (lf 98966247473176) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665754) (lf 193520355377184) (lf 141304358756543)) (node (node (lf 11342766243) (lf 128657088397396) (lf 11342766243) (lf 11342766243)) (lf 8523341855) (lf 132506789159081) (lf 3211559))) (node (node (node (lf 401425) (lf 3539301) (lf 401425) (lf 401425)) (lf 4228243499) (lf 1080978823360086160) (lf 16040943823)) (node (node (lf 1269787) (lf 16644087928) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 68725718605909) (lf 1153058410315186360)) (node (node (lf 35736342749209) (lf 116559507521576) (lf 35736342749209) (lf 35736342749209)) (lf 846779546229620890) (lf 130307497681093) (lf 141304291852528)) (node (node (lf 97318121824421) (lf 131957099724906) (lf 97318121824421) (lf 97318121824421)) (lf 96716463925156082222497824) (lf 131407411765419) (lf 3178801)))) (node (node (node (node (lf 1220741) (lf 3277117) (lf 1220741) (lf 1220741)) (lf 1342104577880981547) (lf 128107668906121) (lf 68727060930637)) (node (node (lf 1243022086335823893) (lf 3424627) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 62126769446959) (lf 8117540287063797563540) (lf 132507192107217)) (node (node (lf 2214830107) (lf 10201735192) (lf 2214830107) (lf 2214830107)) (lf 8120705081) (lf 995415378645057692) (lf 1711436586065559612)) (node (node (lf 8338730055520019054755) (lf 13423296570) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 95509714830349899919622172) (lf 130857454813350) (lf 3211535))) (node (node (node (lf 1207006484530167824) (lf 3424597) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 3288703019) (lf 7315628109) (lf 132507057823917)) (node (node (lf 7822230220957885309060) (lf 3375485) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959857203) (lf 1117012018828214424) (lf 1007667)) (node (node (lf 14832378013) (lf 15302008932) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 140202699612319) (lf 69826438225983)) (node (node (lf 125905692598437) (lf 16912449600) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244527) (lf 16175145129) (lf 3195163))) (node (node (node (lf 1433745) (lf 3318163) (lf 1433745) (lf 1433745)) (lf 12685025453) (lf 14966972619) (lf 1648379043718709294)) (node (node (lf 10330428900450345582600) (lf 1187973) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101716973740197) (lf 120410684874907) (lf 206716307046456)) (node (node (lf 10805829787) (lf 116558433779736) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 15369789603) (lf 140203773386943)) (node (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (lf 139650796044462) (lf 67627415085163) (lf 3408169))) (node (node (node (lf 1450129) (lf 3441003) (lf 1450129) (lf 1450129)) (lf 7449600047) (lf 119860996235410) (lf 17114718415)) (node (node (lf 1270046982769180699) (lf 1187975) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 4228325399) (lf 6241820749) (lf 8523849851)) (node (node (lf 2214830105) (lf 131952670539816) (lf 2214830105) (lf 2214830105)) (lf 35738222026797) (lf 130307766132901) (lf 3416479)) (node (node (lf 101716705222823) (lf 136355548954736) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238511067168) (lf 1071986469458493610) (lf 3391797)))) (node (node (node (node (lf 1237127) (lf 3408193) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 1044953874296242312) (lf 110016824881924623227781164)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 91880723694654925561987088) (lf 990910679573102740) (lf 141303419363505)) (node (node (lf 4093911069) (lf 12080783412) (lf 4093911069) (lf 4093911069)) (lf 35737953542185) (lf 1826911) (lf 141304224653533)) (node (node (lf 55528894308389) (lf 128655343566906) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 1908841) (lf 3326223))) (node (node (node (lf 1286277) (lf 3359063) (lf 1286277) (lf 1286277)) (lf 3288703013) (lf 14832738507) (lf 139104127590573)) (node (node (lf 204823) (lf 3473789) (lf 204823) (lf 204823)) (lf 12148170899) (lf 12765696389844770185242) (lf 2023603)) (node (node (lf 8117414157133615939732) (lf 16107315312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136351858458776) (lf 139652943691934) (lf 14093884496544365527102)) (node (node (lf 8412490009117514285188) (lf 15302459492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362592287) (lf 136905372803301) (lf 3522845))) (node (node (node (lf 1695879) (lf 3490145) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 1712209) (lf 132507192090831)) (node (node (lf 119309428007061) (lf 12483338298) (lf 119309428007061) (lf 119309428007061)) (lf 99517816152213) (lf 990912328639266970) (lf 136905775456473)) (node (node (lf 10671579287) (lf 131951596797976) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 1876069) (lf 1153061708313116862)) (node (node (lf 57727649128487) (lf 136354072559706) (lf 57727649128487) (lf 57727649128487)) (lf 1144019321196232862) (lf 1630370142566047786) (lf 3522857))) (node (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 186923151433748) (lf 62129856946257)) (node (node (lf 120407194837147) (lf 12483354682) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973103820838) (lf 8389369885) (lf 8523833451)) (node (node (lf 88521290514576) (lf 102266661453876) (lf 88521290514576) (lf 88521290514576)) (lf 33539064504349) (lf 1062977070778040484) (lf 3547567)) (node (node (lf 128105521160357) (lf 139654620758136) (lf 128105521160357) (lf 128105521160357)) (lf 125908377215173) (lf 62129722712165) (lf 3522869)))) (node (node (node (node (lf 145138219352073) (lf 3522881) (lf 145138219352073) (lf 145138219352073)) (lf 129204361715875) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849705) (lf 119311307448473) (lf 141303419314385)) (node (node (lf 6241624093) (lf 1187904) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 1040479) (lf 140754468831452)) (node (node (lf 1315106070263595045) (lf 139650460008506) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 139100905971869) (lf 66528037642281) (lf 3277077))) (node (node (node (lf 1679517) (lf 3539287) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 83573018345606) (lf 3383707) (lf 83573018345606) (lf 83573018345606)) (lf 1482805) (lf 122610379350219) (lf 135255098540210)) (node (node (lf 4228128799) (lf 16912621692) (lf 4228128799) (lf 4228128799)) (lf 34638710399003) (lf 6241787937) (lf 141304358953183)) (node (node (lf 1368103) (lf 16913072252) (lf 1368103) (lf 1368103)) (lf 8523341883) (lf 136904835899561) (lf 3195173))) (node (node (node (lf 927837191354318982) (lf 3391845) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 132505178595529) (lf 16175194287)) (node (node (lf 7969822190145161576596) (lf 14630821978) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996881045) (lf 6241869901) (lf 141303956185273)) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 195720049893412) (lf 141304358969585)) (node (node (lf 89464347826477860678582308) (lf 131956697071716) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356228129) (lf 130307900334251) (lf 3391789))) (node (node (node (lf 14161207443) (lf 3408241) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 121510330785989) (lf 62129722499121)) (node (node (lf 102815008776339) (lf 14630838362) (lf 102815008776339) (lf 102815008776339)) (lf 1396149972701069334) (lf 121510733455565) (lf 8255266875)) (node (node (lf 11476967587) (lf 119858847760436) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 16040927459) (lf 3227913)) (node (lf 8560118009301034123428) (lf 1026937276696404100) (lf 68726792478821) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p2474300 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c32609c5ab180130461cb891b181f1bfc15886b0981b0aac15986b10dfe246a605c75b0e3d2f8e0c8806f00d62f8c49d85b3040e0cb41988917121e20b4491849d1786249a5f1c85f032224cc037806b009e00cc5f18201037e071c11382071266155c42f8be3181224dc60089430dee0c04038806f009e013401a80330d9a22643bc87f9117a247c1ea83b905ee1ccc15582b10c8a246c35386ab0c821c641b04c098bee301e2cc855897c7165c2d78be2980b05b404480c8980705c4519ca3300953006038806f006a00cc32d8bed0c821a9a5ffc23d046e0fc25fec0b705f52fee15682f897f305ac1db83ee97ef0cb41034bf581120b125f9c36d07d52fc618d82af06da0b0a5f7c51f0e612fb6038806f0eba2aba5f5c5b512452fa626e847297cf109c26b4be58b6a162a5f1c93717c317dc2ac4bdf8cb61aa25eec6cf17b72264445c77911161ac25ecc781005d2f5e5e1890e97ab0c243664bd38b5a248a5e8c31b179a2eba5e7c89b0d992f3657386cc9427284c44e4bcb8946243c5e4c08b08ed2f1e19086cc90d71b3444c877910d62a525e2c5ff0ab12f0e045847897832b542ac4bbf81161b345dec89b0ede20b423c4bbb8bfe1c2a5dcc473176f20b43b78bb591361b225d9c6ad126d2ec62cc8936975f0e0c3874bad81160b125d5c6f10bf22ea63858ba7916a2e963b8882f08e52e8e20a892297432b4c2394b9f8096193c3ca884f10f12e76563855a8e6f0ecc39b43a5886a10021d1c3a5007a0e8a5cdc46909a52e6639187210a162c2a5cbc43f087615d25cac65f039616325c9ca8108492e4622083fa971f11042004b8d937625942cd89b6971700cc01a80710c821ab25c4c8e1170f152c2bc4a458a0e29125c2c6b909252e0e32d858a8fef16b42c647978f2e1fda5c0c31b0d992dfe53986c896fb1be45ab4b7b91862de657e86c896ef06fc2ca4b758a32150a5b9c3ad16e306fc17b4b6f877e2c925b6cacb11352dae129804296d30cbc3744b67865e1b9a5b2c5510b152d8e3858b61958622ba5afc65515192d762fa868696b71de445e8b2496b3147c5abc3b90e6920ee44f883a96ab22fc41b4b53836216ec2bb480d915a20325a3c39f073a2d1a5a8c54d0d7d2d3e04f810501092d360d885bb0a9a18642bb4b4b86e60d1a5a4c57b09160b9a5a3c63100852d163d587978da21ddc452476d80961db43cb4b438e720fbc5a0c67d0a8d2cfe1bc8346967b2cbc3984b3b820a136259ccb1708e92cde41688b310a52cd60828368966718b402147d78eee1f5a598c6190d4d1f4644f87d0965f2b0c42e4b2d96521c3a595c3f70ae92c2e3188b0a965328443f84b27942220ba592c51f0e692c8e58687ce964319bc3a84b1f8e622c76561885096372c3c3d24b198502017a58bc82f0a922c563b888549493292445e4b138b561b92588c817161f22cc3f74b0d9166217a585c63300852c2617b8b0794521f32582c8590f512c0e1f9848c96031fe457fc8bf10292bf63b8889c8f5b22a43d64afb913a227c40c4af98b922b2257bc16107a91ebe45687ae95eb1b34562873495e70e5c1b14af185be15ea577c3730e1d1f4e3b987d295db18dc0214aeb8cb61d4a574c70f15cf226c572c8b311612b8e56187ec95c328a43f64abd957a1f4a56fc6450b192b763bb87f695b72b143664ad9913622cc3f782c695af1dd44194ad588f22b4e431888510612b461638acf90662b3642c87f4959722cc4164ac9865a1baa563ca650fe52b1644c8ac3917e22f2560c89d113e220255fc4e10e1d2af644288a0900b1de44024abb87ee106a55cc6210e412ade24e86e4956b20ec44f88c29567152c558c5a70b212abe32d86aa94e329c43f747dd8f6621dc3ee4aad855e0de41614aab8882010a554c1350a2610dc22285f0950310dc5404aa7855a22f446187790ee21fb440a87fd058a0fac06382f8954b09741074aa38af215dc221862f00852a862bc857708860fea54fc2230be52a762fb85d29537071c2d985909533194c2f94a978d861afa54ac5ff0ba12a4e2e88a91915e2a3e45f886a951b1b043af87509517154c0054a898872092c0214a878d8a1d62542c6c50ea52a0e10e8368950310e438f4a7f8d7a0d542694a7d84260d9253dc105001529e62a986be94ef153c35f4a758cc21d743a84a7390be29c6459889a94df021c23b4a6d89b611ca535c36302c2134a534c10509a5299e51186ce94cb1dcc4314a63816e0be2530ca49106d297e2cb858a94bb11142f54a5b8d8a1d4252cc89b14af1dbc416847294ab15442f54a538bbe1afa528c6c5149f154435f4a4d8d6617aa525c6650bd529263bc882a948f11b40054a458a0a010a521c39b143d290615c82bb001528fe2f685f304ae10e40214a3d8aa217b251dc281031d28e633285ec946f06fc51ac191031d28ce3c78a31805e1dae3b58782945f15540054a2d85ee28ae44c8a29917e1fe2513c5990ab52896360875b0ea1288e44d8a218ede217c2ac4a1f8c52189c0214a1d884614b42684a1b877e1cca50cc609142f0e0c3864a158f1e012a509c70b14231dc445a4a0f838e1642506c5990d95282e15b800a9413068c1724a07814a124a502c0a505c9280e0d88578940327f44ff8313061e06c44b149ff86020b844fec309061e25e24fdc00f00ea0494083804d0085) (ReplayFast.packedGroup 6 0x308426d8ba085931ea44998557006a00cc491849d124e0b2456a86dd0b8624dc31e85f70ab6218c3b9883108ee136c2788bb38e3e24fa56ac2c91266322456a875b127e17fc63b4ad58592248c24e89270f5224cc5d98ad50ab50b262ab8597191230042cb8c8912460b2428b86c10946243c3d489370b36244c05b8c1d0dce1d54180832d0756245c15682c715c20be260ec933126e17dc3ad8c53127d0b262cb8c890aae0b2460e4c3d96aa1fb2164c923093a249c2cb8c851912128c48787a91266155c01a80330cea18f461e86af0de21bfc49f891b0eb61c8438f839706d6136c48b8477159e0b2261ecc7d0ef220ac23b84db09e224fc61e871e9913248c24e89271266250c37b851f190a322449b8c8d8c8e1cc2644c9230f5224cc6288c891062322e3b988630ac1322624e8479124d321e2368106990b22f43bc882b08f1320e28084d0967b17dc3238b3d0ab53206597855a98871bdc6214c7f8dee2fba63ec83718f702dc24d4c518bfe2ecc3b0893e895712ac4878c4b127612ac4878c0d010e035c2ab806f00d623bc01988cf18f6165c2ce8c51122608140be81bb012e002a63dc92710d72ef436444af86d61c9a255c7a9095612bc49f886b18a624ea63cc32d0dcd314e49987a90de2314c3858771916a1dc4430856098ef24cc3d4893f0de231d62ad88610ee222d43858c5389e23082609c1690a8d21ae49f80350066155c32089330fde1bc4038806f0b2e166449b86a70c8a0c5443547ef96fe156a257c4ab0fde1ea42ab8c53182624ec257875d123e24dc1938c738b3231c63688a730ab512be2ab80c50fde314c609803500661c84391863d090e12ba636c6c50d7d12be60085ad095d304e01a80330eb61c84609863c98cb307c49d4c5398a61fbc6368c650e4531be038806b0b2e2e8a632c03500623192636c0c50fde314c028804d006a00c44678723090e02ac03c8075084e14dc26c4c6b88ee31a64158c678ef2318e42084b298a7250c3f78557126600d4019803118a624ac28d8c630c7a1c9c632c4870a1d318e37b87611276247c19386cd18c322643bc88bd16ad314e49989430dee1fbc062855700a2013c01a80330062233c629893b0ec224dc31e891f0c8e1c9c0b984db090e02bc055800900f20adc03a8227084e0d9c26c891b0a2e150c58e873698a7314c42f876f1136315618a86cc98a712ac3d4856089571fbc06289330bea17fc2fb893f126e12ac3b08727090e12a2394c42709b112ae3f785f5126617fc49f85f7126e03145d98729090e16b42d584aa97bf1d7439047ef926601c4037836b189e24ec62a85f50bfe17dc49f89370fde0b7c16d839718a2246c48f8c53113a1dc440c8c6112861d745ef4c61864e317e1d98c5d82e60faa608c75d0e3d1fbe627893b06d6031404387a90aae00cc01888cf122e02a41908009059606ec3f7876f1136304262acc4f12760dac04387a918aa245c1908c5b859631663f78c578ede2f3a62ac2df05b631442ad885f0ede226c629c91f064e1b3a628c06f00d6165c2ce82071225207e46483eb0eef1ddc40f4c4f9862155c038806b006a31264678923093a31062008414987b1d843ad89371886250a508c4f1189e11da3d4c1910f521dbc3d287fb183224ec48f8a11187a244c0cb891718820acc1728087189631244874c4f964e1c4a620c191187a244c0cb8917188231364878c4b8946248a620c91f1226246c620808718930c8c623c0b7182931162d5893698830644036806b05ca0aac18583ad05f202c406d8c39121d284648f8c1912761ea43b787fb0602311448b832f121e284448d83ad1881284660c893b0f521dbc3fd891f188a245c197890f065a244c37186e106021e940c882b3016e30540438a1105cd30560b980c8942324cc5d9855700de0dac1cb893f17161bc449b859b0ab2284460a4c458dc60c040c8806f00d6065c48983310402243c0df8bfd855a2ff2621c64717dd310605b8c3f85620be261ec06f00d630ee2d98206942328444304c318b62248a60cc7a90ede226c60c4c23861e1b3a60dc5970d9130660c88c1180de01ac5f189130d92165c10383010d992f8e2ce86c88f5324cc44688b117c6244c60d8c310f520ce41b58197122e3064166819118211ea661187a9121e303624f89228f532f8c4898197122e22340c889330f52303417347a9983624ec5f189130b3a30c418086cf11461dd43d48087016e0c040648c3382e6247a618cc23183624ec5f189130b3a065c48b81911866243c19486cf1132228c3bc87750ff21ea461882e105d20aac04380b705f6074c0654c39855630de05b8c35875a0be2618c36b03222f8c4898197122e308c619890f183624ec2ce88b118620e5c48f891b064a1b3c44e8771103205cc1d683ea986701b4035804d11de029417280db056e030a618cc191265308e499882d17c6244c0cb8917183622344938191095211cc60684f1127e308c608c0d718220b9a617c5f50e4d30b615a8a0a985718042ac4c298062233c17082e9056e02aa60dcbe31226065c48b88b1111a20b40c88c1a984f16ac3b086e6984b1fe445f87a29847303423c808705c92ece038806f0bea17dc5d94c1b983630864938c1f893a248a60ecc01126d306e4998479181a021c173836b181e246c1cb8c19927e305e3788c158bfe)) (q (ReplayFast.packedGroup 6 0x1de644d876f116222643bc87f90d7611a449f856309b623bc0198031119e28bc08284d90bd20d9c1b583a90e1e027c3578d130109347e35d8031006a1454234893f123e158c26d88ef0066233c49b87691a3e28bc2a68105125e136430485e906ce0dac1d487151a0622c4487876f061a05cc40b83ea9a3f11a42b18051006a2a2c68ec1050e51346e52086be969324cc37884db009e00cc113818d031605fc18786cd11361dbc458870b175e17d42ff8917169224ba2f2c6c50bc934662fb855a9a1b2a442e94c9583620ce22f2cd0d0ac6013c026803300621d6468b836106c634640848c950012179435f4d19898a041454586be9a2f23bc4678a409a2b2b9c38a4d1381620be2686c8ef119e290438d856300a200d401885150a2611a43628d0c9a23152c4974d0f8c121562686c7590d7e2a2c08284d906d2179c2134749816e03222f2c5e5044d158e2b1874919fa24ea681c06d00d60cbc2508cec99fb01c40358c311246127420c47498e92247a670cce101b933ee37a83790e1d1d263a48a5391621dbc44d8c7c8e9333f449f8a53126e33ec2b184db00a200d4577891b1a061c2c5d7870f0bea18242fc891706d624bc49982b30a9a34343a484250bd51d2615987490e9e1afc64a8cee9a1b11a425f86bf0e9217aa681c4db19fa24fc577891b14a624dc2b1851700da01ac01988cf0de21bcc499892b08d212fc2608cb31246243c24f8d030e2a0dac1c18917014a0acc072849305ce0d9c19583f702fe06da681c49f00e201ac01988cf0bea1824497854d07ee17c4249857b0836088c05285c10369294e67e893f19f6158c28b84db00a2013c02688ef0066233c529873f0e8e1d0c3af85331276247c23484bf098232cc487830f0d9a226444d87790ede20dc4588d03014a2bbc48d82b306d21afc0c68227145e341e24d80b101092bbe37a8aee9a0724fc48f80330062245c1d48383175e1c5437886f50bea24cc48d85eb0d760d8a529c4db0ac633ec67e891f127e01c40378d0b1276196c35586a91a0e17d444d876f1162340c385836b07060dcc37886f3122e246c499892b056611a4260836306ce1d345294d0b8cb601c40378d0990c61aaa683c5970d960c4c4918d058b8e244a681c07100de1c3c38a86f10bea340649986550d5133fe63388ae99fb158c028804d0a0214ca67dc051009a14da67cca0d0c12284a67bc70f032e33d645d8add058533ce45e88bf10f933c64a186ef009e013448f83d516ae22f43bc88af0e1e0dac1c18373122e246c677c2b306c533b605280e499d72d843874ce996c21cc2652c07100d6165c6524ce78fae0792672c5430e1e338e572885299c3122c2094cdf855a0b0a66ec36b0bea1c8266dc3ab0d0619143a94cd9813e0b9a66bc33905c933561ee854299a70cd4052833899a305cc4874ccf832e157a666c5e506d1332e0d88206999301c403786ab0e2e1a9a663c07100de1d842d586aa991b1bdc6464cc58bea1562661c08b058d33061dc8b57197f0bdc65ec8c30ffb227c3fe4ca3918e318e56b847298731be46314bcb861e247a505c3270d99158e028804d0a6e00d401885150d8a01340288533097e249c2b1851711de233c6518bcb1872282c49d8917061232ee26d882c9873249c49d84db056a245c184882c9797249c26d806d00d601344778031119e30e465d8009056a02b448b80c301b6243c5e584a699771d6c3738caf125e1dcc33286bb009e00cc3a985f306b2089261ccc4b0602249c48784a71796245c159891b123e31ec65a8c38979731fc5e54cb5907a21644004ca39946013402885330982158c26d8cb49973035c0688084996f20e4459888c996b1afc02688ef196a24ec3ad8a510a962a2c49784ab010a1dcc37380d101811dce2cb8772988301c40358035119e310265ac91f124e325e52c8c7d861e1b32545c8ef119e2a2a416ca590d99158e49385631276325c28b84db105a243c18a86cd18fa2262416c07100da01ac07180dd0602021c23b882d0ede226c3678597192132ce19381730d9a150c58acb151139158e028804d006a00c42b185370eb614522b1c5630dd2014402686c10a6d32c61b5870e995f16f44914cad832e0b2a655cc3119531b0c3724563992e328c28b84db00a2013401a80310a6e1454360875b0ac6245c197890f123e1dd605b8173093620dc3bc88510a85158e3728927060201b40358031119e0afc644890f01ba0cc404380ad00ee244c23b86bf055a20cc3ba87f5058e0b140cb836b125e158c3904ca782e6150a64bc0b1124e145c26d8c970935329620d8922994700d401884bd0a1d328624d8c9f96aa226264ec51718f5315e23b8c571059326e043808b19330b8c48b4c97906e1de44158472992b013401880830211324e1b48665044d324620c892298ef1de40588c76991f00c4467807901593226045847718ff20ac63ec0b70ef231de41b849a987b30f41624c75897e1092629c397079931463b98c210aae3002622c2950d0530864a189330dee1dcc3d4855700e201bc28f8b3d126e31442ad885d0ef222f461086ab0c8a31fa610c9330dee01c4037803500661d843988641183b191435347738f5224cc3b9893f0de217fc63a4ad589e21c2a3b9c7a912661dcc2ad85f718891dce3b988638b86248a3b9c6dd0066155c01a863d0e3e) (ReplayFast.packedGroup 6 0x2bfe2688257024e2a0402143d18a9616421e7c3d100b20f3a41bc30d02e631ec1f58aff106d360645a885509ee1c3c08b85429aff0f1c6bec52b0e6935ee35786cd1af329c41614d778a1614240214d7589ba146c6594d73807e01041d04d718d821d7c3724d6f85ca0b8409880aa9adb265c1b989a895432a846b5c0130af135a621f84629acf0ac46b2c3ad05ed358e2e28c78911b22343584d61834a15da58cc0191631357e3318d3f87921d4a69bc00f0026124a678c5b70af9337638f86ad026a332612783a096372c6c1624cb7920e017a637c42709a9303e6078cb718f52d1e4eb849d136922c60078131161521d64708b4713011e06007801309291dbe43a8781128632ac164856309b61dbc49b86c5127e24ec364889b116622c43bc89330cca2a2e3b487508edf21d43c089430d8a32ac49f82c91276158c26d865b0ea2247c364889b116622c4577876f123521d63c089430d8a32ac49782c91276158c038806f009e01342cb8599126e196c54586aa8f0332ac49f86ef059224ec4978061006200d426d851f0a2a31bc364889b113a22cc44f88b110aa230c387870b0a8631345928117048218242ff861304de00bc3278781115221d2637c93f0dde24ec036806b009a23bc2cb8599126e248c6a3870b116a227c44e86cd06020c54487849f18dd32ae164893b125e2d242b184db0a02249c65585970b3224dc52d8cc912861914329851f12661bdc651873099570b2449d8b490a02249c64dc4db1771324615782c295a711cc569855e98df038c0728073018531461568a6297771bc45dd4c4d8dde2fba616c6ef0e15307e2fa8a41852a1a2a2b4c2230be21c741b342c996920b2428085691862233c01a8401117b248c038806b0829179646788ef18590b26164855116921b0c01888cf11de00d426d893f0a2a11a435f8a411a6a307c4a1851f19e115a61648c310aa22d24361804f0066233c47784db189a24fc2808621124e15dc239882b117e22f42b486450cca250c28f87310df6164448d817d148217922b4c5510b1a15a469b4c4d806200d43828515148e248a598c07100de194c5984c1f85921b0c2b1804f009a19943a88a8b8eb21dbc1e64a47893a34fa417c89f105d1dce3328750859330c41648c908ad305f452342c98d862d242b188cf006a15a435c86bb1516152c49784ab0ee6307c280892708020b2464d8c4d18de314264dcb490a02249c036806b0e361b8406d8c9b121d1dce2b4854b0ee515a62b48c1f806200d460f851490c3227c43045699692233c01a85011abe15a46978c01125e30842008c6e8ad3357c361804f00a215a43ad86730b1515a63618d5f0dce0c0466e832f0ad1179652386be8ad3243c05b8b490a02249c0278031119e014426d84730b1632ac415867308da22fc2f280ab0ff215a266ec4db0ac61b0c5a48501124e357c3738301009e014448b8c4b121e162c339875507563372626c6e7126e00cc01a8557059218f43908d61122e022c6264d61809e01341cb832d079a244c3aa859b1841357e2d287738ee624ba545c051006a2a2c2a88d548f4f227c3d34d5d87d62c0417c4d5b855a2ebc1818d59916a1ff417c4d57813e0b8a401c821100534de35f85ed031634da6aac07b0e51354e37b87329a9317a41b445e587561794517891a8bcb158c2f287549a6b01340188ce18102041a655c8cf11de30b435f4b49806200d42878d35125e2d24495807100da01ac655893b1a9224dc2cc85190d9234844918899121e22fc41b849b016233826a4cbd31a91296e3ae865b14b5353637c8d4c992301c46484d5180e201ac20c4d4d8d92352e56287309a7734ec39a4cd19106206a655ccd1169232aa589c6c3162533466a68d4b0eb6250c48f8761126e2d246a888bd117e20541dc892300e201b403584130832122c2e48913052a0fbc36f80e519a135464958d4f8df22d626a6c91f1692248c180807100da01ac20984190916172407289130646243a6a5c031006a144a6a4c071169232460358c909a8f01c403785f50bfe1a9c32989329a8b2bf43684d43838e16326a0c5a50b1934fe2de8aba9a7b30cc4604d3b958a1b2a69cc899187322fc61c4abb80e201ac55d4883910a220a69bca41044934d65a4807100d63244699c5a7124534c615b86be9a5f18ac038806f0ec216dc3564d2d8a9606c4566c5a90af120ce4198acd058934ae1d987329a5302dc1868c7b0772349e65a82f89a4b00242374cdd816e022c156847705f228a44154c1999ba0fa22b7c9330bee30642ad4569806600d417e82f9037e0aac15682b1122e246c1cb872105ce18f42b785690b211e463c8804a9a47295c3fd4a1394261b22632c5a30ae9303604380b101b52d264958031006a143c6068b4918c9346e3158bde955f01c40378597155d2d26487848509b6248c28c8d1b113e21545a44d21913222fc41b8d1f8a3231ea68dc07100d6227460d84149a27226c619c8b3108612ca5a4cc330a852c5658e854294f705cc2a18b150da128be1d6891e90af216442b476f806a00c43b785128ef31bc42fc870a8edf17943a088ef006a00c4467851508d2346c2f2891f0e8a0eac2b18d1f151a24ec18786cd127e247c18786bb006200d428a84db11de233c44d876f11621de449986f10e161c3c2ff836b125e2d242a78a7b06cd))) (q (q (ReplayFast.packedGroup 6 0x17e430489dc9c8b000400182bc9c5f02dc4a848bf9b7e22fc717870a9c63124c099848c91fb0adc23586be8ac7158c27f88fc9c5f1c341bc84e112fd36fe37986f513252a6e12285ec9217138442348fb80120adc47d490986f21bd430488ff16521c32483c03f020d2416008800f05d1240e00c8594919f05fc46749018b3e1b2a47fc197155923f625f850311d2010a47dc09f11f30b941718253036d22fe45f89930de61c2a47bc49d11eb16c437548f3855e0c5c0cb82c291e30eb418583e891df1274476c5bd0dd523a62f5824b0be5237e0b9832307e1233e12381b491972c041f448bf89c2264a459c2ad1c6115a615c85688adf16642b7400b91ca002a453c8dd114d227e46c889e912f23a444b489591ce2252449c8eb112522464718890911f236c447488d91aa2232442c8d1110921de470887690b3234c42c484f91ae213a423c8df108d22b63618a9a80bf233c02f4843919e210a409c8cd102500560068014915700446df48a984e638ba013c00d004d008e0068022804b0034012401d80c6007200fc063003d017e465805e800f001c02f4005800a017a005c9050015229e47e800a913f23e400548979212002a44ac9070015224e485800a9123240c005488f91f6002a446c8f500152216478800a90ef2404005485991e6002a427c8f70015211e47f800a908723bc005481391da002a02ac0550015014e029800a803300640054015802a002a02bc0570015005e00b800a805f204c01747a1909e1e82025c87700951e1e43b87868f83225c3e0479d912e1e723bfc8970efd1c0e45687028fb722b43ed47bf915a1efa3cdc8ad0f351f8e45487e28fb322a43ec47c591521f123efc89f0fbd2106459888c886322cc218479391661e4a090c8b3024120f64598842900f22cc4034821917e2102138c82104e1090e41082428f1720843c5480b9042202a3d5c8210f55208e42c88468fcb216441e47b5910a1ed2381c8ab0e051f8e45387028d63225435847e191261ac23efc88f0d611ede44886b08863208c21842718fca09c2121c7e304851ed63f082428f271f7c12141218f6a04823c5c7b70241012e3c9804a805f1e2c01747858f0a00ba3c3c787005d2a7e2aa8a9e8ff30c543fc4e438dfe12ca59ec6f716792a9e1838aa69aab11b46aa4d1d88da347243ac62b10e9301618c8c048e6f1bec39b4b8b80de2e2a720c6fb16dd1bb619886ec9c7f1b145754af385662bca557c75d155d2e562a98b949533154454c429980ce0a620bac06502e9286e37d8a1a9537154c54d445b80d2116a71ec6ef142d38ee3778732952b1bc454a4dbf848e36fa717c06f1c5d35a60388d689663168c5984b9180262e425c7c013171d119e038846687ff004c1ff4027802a009a231c07108c5119603884648153003c05440ab801e02aa056c00f01590a8e03782a2854f01bc15342a980de0aa20bcc06d02f1008e00a802282f701b40bd4025802a0092552c22f154902f600b80bc8183005c06040bf802e02fa0e6c0190399030e00b80c287f7004c1fd40af801e02ba152c06f054906f600881bc82ef01b40bb4401802610021fec01307f906ee00881ba836f00440db41b9802206e20dac0110369370e0078dc29c7310d421343a580260e9271bc5bf0dd51fe605b86cd113222fc3fc8e3585fa06fc2c94e33834606b41134e318336156a717c245054938b62a686230aed38ae0b9831907d538a609a85151c4f01041d44af58df2146c57a4e2588461342711c6f91649388621185f09c3f33cc3994e1d88a6112c3554e1b8d4a11343564e1995b62c9270bc4230aa2199c2f54e158a3e1ce2709c42308a9384658e854690e3221443841eb83d61052707cbcd0e19383621c84d49c1731ec4a74e09837e1642703c5dd0aed381656d8c4c9c07178426b4e0185861fc644f87f0913b227444f88c317dd37fe0d785769bfb0aec1b14dfb913621b6459886c9bf31b0c5b24de38d821d4a6e0c1bf1b811e3e44f889d0d991e0e3778de500961e3c45687831bc6181c302802e9bef1aec35b858c9beb0fd42be4df38d86162a6f8c54b0b1537be0ad83629bdb187430f80429bd7086c1b04de9823a1c3a6f3c24b044d379627b838b0e1d378e386870b07160e2427a802e9bc309bc13682f6811302241c582c48f1300bc42787889bbf1bc46eec5f90e19376e27089c29bb32b9441c4dd7991a37565b087789ba71bbc3864297852e1dae017876b0fd137460178783115a1fa414b8dcf84c2097c17b4dcd84420d8222ec45d08291f2644b87c90385372e51186c88ddb172425186ec9b9317243734dc78bee271a6e2c5b5040d370e03a812501591ee63dc878d91521e340254dc18c8a163a6dfc17f037536f601080da8f2b213c3ca804a9b77115c20c4db9830e06141b04db78d7615342a78db5844e0d826d9c6450b1536c62a885909b5f14fc3454dad8de636ae270870a9b53136c2a14da7816e253a6d2c6c91b47226c42fc8b310be157a6d0c6670b15367e55a8c7a9b3b128c3754d9b848e0d826a6c51b1a99366611183609b2f16fc3734d958a3e126a6c9c6830e1a3646572887e9b1f0fd42ba4d8d86d20d840938a3e9b1717d43454b338bea17b231dc62f166518e631c80410c7536262cd8c449b0f0ac41df83469b0b00fc01e863c9b0711a428087231736) (ReplayFast.packedGroup 6 0x14042488495093a3d7e22183fc9ebb194c2c54f5b901623227acc4f309de28c27abc31f1db30abc76c4ad181162b445e44d3b87660c9469d4f5588ae1aa26a5cd4b0d953d4e2bc85751ea309540da4f4d852a0fa276cc3751daf064c1614ed5852a237a75cc6211d7235dc38f4eb98c6e153439082490bda17c42288b929d133b947598eb91d123b544c48ed913f13b567728ed71e9a27dc4ba8ed513153d3676b8eb31dca3d344af89871cbe230c57e83130d993d367598f4c9e9f22645618e5e9e9b0abc7728ec31dca397a7a5cb3708e53d2645188570a813d1e5ed86c89e8b191c4dc4ed79d663b5c4ed85a51e8a27b44e784dd174a3c8e4228e429daf3acc7728f231dad3d162a686210e3e1c842ba84411e8704d42874f4182fa2a8279acab50e613a2675c8f351d113cfe2d28e5f118620ec3618c7b0dca12844ad4f3d954e2c9279dc77711913cd679a85a50d861b9479cc49d13813cd679185a50d863cd279bc2b106160bda79ac6e5093a25ea799c28b14653cc62db85769e5f0a5418b83e89e5b16946544f239d663b947914f2b9186230446487f1100e1ddc794c2c5068e38ac1f5810f027603c404887b18f3a1ec2793c3bf05f13c963cc80909e470abc42088c10e623c863228df38a9616946f94e899dca3a244c589871e3f25e475d83b31c313c761fb89c09d133acc1578ee51d1225c4420889b1e373aec3664e89855e3b94420833b1136230478b8e889de3152c2ba4eb99d663b9475c89811db2279275cc53106763bc475c4f1987860f045194f17863e1b32778ceb31dca3bc44ed8ed912fd3bfe2d586e69b5f1b0c77f47b5832a0dbc148820b0f690fb626d87230e3e0dac2fa861b130a166c14a8daf07d93c5626d84b29e2731ec4ae4ef19dca3bc44c583bf164a230c15887de9de33b941578ef112ea21044608f118e6a0ecc4b14f0f9d862c92786c82309653c2e14a89f29de30abc2388ee511161f8442887ed0fca208c76884b3032e0abc27184df060a31ec64882c701220dd43ce87849ddb3b8c2ad4ee1885e2f62768c06900ca151a75cceb907563b84776899112c226544bb8993133a13747788ed113353bc64c98a251de21bf433289969e0f0ab44204ef1855a3bc2782c4a3131d3bc64c88f0113253bb67768ecb1d9a3c247788f050e0225a44eb8da3832e368a782cecd0a323c12778cef10e021bfc4ec8f0713a53c2628c89d09de33b34157851912d227640cb8ef09ddb3bb438086ff13a225a44bf89d913a6065c78389d71b470c7c2ce8da30d993c1e3328a24925724ac0028007108d3c164b48ed513ad3c0e3f688f29dff16c43724eed9dda27144c08eff13a13c0626e8c629ddb3bb44b3897d055e222c3f688f313453bb6776896912fe27640cb82af1de3222c42e882b1de211ca77fc4dd055e318e63187e09de3136c38f85f50ac13b867708ef09dfb20f47604ef19d663bc2770ceb31dca3b844e78efb12f93b867598ee51dc2276c4bf8efb855e3be676187349dc33b844c587351def13746514edb855e3b0a75cceb91db63bd636087549de720847214edb9d663b6c778c991133e264c26e8a571de13b1676280ee9de326444c98eb709ba246441c88531182126c2a187350e6204f4137804b0f663bbc25b8ba510893bbe09e810f01dd3bb626e8eeb98d211ca3dac6030f693b6e7728eb31db6262c76bc97d12fe137452b8ed69dcb1bec38089da9db70abc7598edb1dce273a76dcee51db53ba636186e89dcf3b0c72f4ee59d663b82771c5f50e3d3b8626e82af1dbf1f7c76ec84509651eee0ba87870f753b6e75989db1db33af476bc8c11cbd3b3e27784729d733b3c75c4ed5863e3afa769cbdb0d993b462ce8bb89d9f1b143aa4ecd8a3225fa765c51913853ae67658eb31d713b2e4fb8e93139e3b264ed8ec789ba2ee275cceb71d7225c44f0899b130e26b4571c3b311e62b8c39a4eb99d6e3ae44c88961132a264c2ce84dd1a27344c3644ec58f5e2852761c7df11853b0626e84b29d7f1b3444d8ebd855e210275ccebb0d9a226c44c8b0f107a2b0c39a83b31346258c4bc89a7134a0abc0cb82c309ba3ae275dc3130612257a75cc33f096d23ce1b688f29d6f1bec37c89929d6b1bec7314eb38a3e14644ed4eb185620bda731ce5f1cc53abe10a85ee9d5b13844eb4eab88961062754c3ad1d4f0dcc1f44ea592c6166c4d54ea384463632750c45914653a7e20184090d4d3a7644a889f10ee224463e8e9b95ce305a74cc3150626251274bc15b02113a5627089da9d2727942ce89749d2318ec0218e8f87f215ea746c27f0506063a745c1cb0b293a264cd8e5f13ed3a1e1118ded0bd93a166f685ea9d0701742278e818be623a41124e7f8b5a162a73ec6f50de2265a73dc05300ae14ca73cc15f018139de72f89489ceb112c2334e738de61bc44e94e7189c2274a737ce691cdb27b42ff89e49cd7056c0834e698ab22792733c4ab125d39964f689e513620dcc60b4e6396ae2632730c55910ed391e72389e70bfe277a6b5c0111ad5397e1df87349cbb004400782e49cb7155429ac2b50d7d14c629a805b0a61396602b80530a6d395e34986990bd5395637a86ef133d394e1f984129ca3057c0614e4f8b36167c4f04e4d856a1afc0c182e09c970b8c17482b5036d009e03580269c930c2c18689449c8f)) (q (ReplayFast.packedGroup 6 0xcec72a898b1fc225f44af898716de230c4608afd15ca3fac26d8fed128e0ca43664fed930e11a44af86c90b3a3fb27f5c98712be1c2c2fa8feb0d912dbe66e83ed067639545b7898a9fdf10b4519434981e20d227f6c98112f6127c78f4feb8b2e16744c08fd912f53fa621984629fcf0dcc62e4fe5818e11da7f1c917000a001c4464fe189e20efc6518b249fbb13c42394cdd87da33747ee8e9519f622bc19d8e5513b6208475984b29faf1b2c2cb8fd71381376e2788dda9fbf150c063849a9fbb33741f683bf055e0cec72a8eb31df13f6e5618eb30e693f662a58b2a9faf0fdc5c34e89825e039266eccdd12ea0c147444143828603c2744ce8919ba0fb44e7897508d23c744fb89cf1fa73ce47e94fd5829a28527e9cdaf13813c765e68cfb09b6316478e4fd1914a1b3278ec379139e1e5c4f282af058a021c78e849499bb0fb41df8cdc9f9f001c42c4cdd855e0de419d8e550a3e1cd446188c1118e20ec4038857068e0d1457284b106f20cec72a8cfb1bca1c3427a82351da21e1c3d98cdc9f9b001c44a4fcb900e0d1a66eccdd01e13f2645c8fc790ae150a7e2c54d0af53f0e27a8a329f7b0fdc2be4fbb87ee26f27aac46909213c7e1fb848c9d1320241f64cdd8286126a662c7ad17b12d6e5ad88ae9833023423b48758fbe22d2404c4f1174e33ea1f6c33b1d1220244c5895f11aa245c4c486fb07da25f423485011ec22bfc391871f130e145c4bc8d3b0b3a167c43a898487db26244af8f1f130e0efc7de898107da2cf6185897887db3eec37d851f0e6a230c43088c5110625e44648777118e215c460886d0fa2245419d8c190c8a2cf40ca8cc5130a0a54325864707d20fbc4c1837102d60fb47508540998b245c46a8cc50e421c7c26d8a450a82093c7aa4cc590c2331259ec64512f233744c28295167a077c4c181bf0aa23bb63618594983325e44178c19130a3bb4536871e9ddb17d430d85d11305306614a8c191b113376776891711aa136c28385411616115c4bd87210b8633727e0c9830c8e26127ddc6fb0b3626144bd8b1312f2128c28f8b25128e230c46388c902e61ff442b87770a863eec7dfc4db1f253ef637d833b12f20c2c48b88d51f720dac4bc851f0e6a231c46488570eee0fa414a89850c5616dc66e871f08ae136c2a04fbb87d2075c7584fb98e461c8431b8a449f6f152c2bb4f1f8df63c7a7dac173128d3ece1d989789f631bec445480990121f744fc4faf9eb22f227d3c5b1137d3c2e2a68576993706141124ae38b4a1b0c37347dd8df61f72404cae3055e3a2440486fb0dfe25d44f68c9b12ba0c740458fa70fea2c3c56b88171792136c391871f13620dac30d8f0b11bd3e9e16282c706d6065c55c89e499371bec64d89f71f0a270264dc6fb0dfe27b44ba831f0d9a226c58789b111e62fc44f281910c4215342bb871f0b2e326a7bfc9e51d26333a404c7dd12ea202418b89b09e9f0db47bf48099f5a25d44a084b113623ebc7a78ed910113e1e2518f8690130db415787df1116202440c882b068e3dd47d34faf86da0abc3f687f5161e201456b8817068e3dd41f583e9021e0a447d3cfa701e13eb61d689b09f57128c4e04833906611da7d4c88b10ba156a7d3c7b31d9e1e1a7d2c5991e8d3e8e24d8fa1908220e27cfc64713d13e76031806703c93e6e07384d29f33098c13681de9f2b1b3444d8acb1f293e5e07383469f2b28547ac84729f270dac3914f91911621727c7c4a311b531de63b80da9db70abc44547dd9db62dba108c0f10fba08427c6c2c50fea2b5c5e44f8b93be191c4ee4f899352191c4d54f878b7a1b927c2c4a31b5d3e0e0cb8f818b36156a7bfc08b1c563df658882c49ef7155410c85ec9ef31f641084f7781720be27bac36d1ee705ac1f544318c1611642184f719db61cc27a7c2af06ee360e04682c495c73a2419d8ae30df61bfc4a1897513f2273c4f685011ec21c8c38f89b113ee0dac31083170f2e2792571ce8915c6360c7a789f89edf001400c4f6d8c1615727a7c51f1e9d3dae43c86750c9d3d3e4b989f5063e3d3c3664f518af215d40be8f509e53152c30c8f289ecf1534312857a9e57152c794c5a30aed360e19d8d8311d6250c4ba89cf13ee11a4280831f0e461c7c57f836b04ae1e5c4f286211ece0e826c1cd831e553c4630584590d01360e7888d83063e0c5c4d64d839e221404391871f04ae0dac234878106763ca47b585171b062e6c268803500a224ec4fd8797092a24bc3108e389ed73c4419d873507663daa3cbc1970b3a1e5c6484f6b8a021c8c38f82570bea11a43c0891f135a0e8457f81270262135c24a844f1c721b34310861b1136269c7528f63961a3cfe0cb855c9e5312c44618f290f1e26b2788c9711e22230c75d878e9e231404234878112262bfc28b8f1095c73a247b189f90a3e2b8c4f18f3f13993ca646487771182201c46187f1055e0ecc1b68f2895c725cc57189ae9ec70cec7b189431ec2273a7b1cf631e57259c28f8f2a95ff1c8c38f8aff09a53cae15784b113460ecc1b683171e561cd27b4ca1f0e413d8e19d8f631ec31404391871f04ae11a43c08d831ec2188431a80431ecf049c09884d7092a3d962278e389ec71404391871f04ae0cec01883a09ec31404391871f04ae11a43c08d831ec204c40218a8109ae01d47354f6188d2) (q (ReplayFast.packedGroup 6 0x428e2cd86470ab242866c48b0d10fd3e467c89070a13f0e1c0b683f0a13b0be484983b70f191cde39b8cf31b11426e7c885589ebb15447ae509987121854386509789e2315a84ac5531121424e17c826b05f53a0635d8e80a1231674365508f800e005a3cbc31f0f2d4236329858ca117003c009849698cb0fe4632508980e602a2843cff7118142160458bc7210729c416250818b3225aa83fc1990ab541f63d5883ea0f7182434550798c1241de45a8f8390c23e0a78cc4eb09da3c62405c80b11752eb618c8baca0eb095c1d050738b3641c60cb8d18a0df31ec4aa506d907631ea835cc09165e3232834c08708f1419e4418680a0cb01a4033868887831bec1e090638c961cca576c63515d941867ce81971259417e01788289f671ad40be858c9edb13942394b4b8b4e162a59ec1971ed902ce5a5898b167a3ecc059851f12f20ecc37d873520be25ea814c6c320513fb61918feca0bf25e44608ae515de13844bf84f112fa11a426d837311861ff41d9900f1302305c4c185c30ca61b0c47b85510b1a0c0482ec1bf1d61416e82a905917b213d4307870aa0b313dc1be870e816702cc59e90578e0a1d9282ac37b20a718443864fe5907620bc7f2849a9fbf20bc41d88571fbe11da825cce30e152cf65a5898b016626247d98761130a147c4af8979167a412a827c4db095d412e1d986fb0e6a23243bb895f052a0fbc0b583e906de0dc482688c51106230c3e8891512f6412c827868908b23a84518877d003a07040f150518d8623d2827c6fb0b2e166c4c086c30a960ac47048cc0a09724544af864b2096285481189811462166c305868aa09b0c8c0b983eea09719143238983200f154431085a7200e17b2824c48d207f10d41fe500b93162264561851f19ba262a7ecc1950ab534ee28f8d3a9f672d2c4c38ebb1f653f5e7f584949f672d2c4c5898715b61bec7d98b249ccb169c7ec4b4b8fba39945a54f55916a3c764308f3e9ccb25d418289751e3a27dc1bc833b1caa3f5c4f2890911fe27cc56e8b0f1176205c4d88cfb1bca1c3473285f51eaa402c4ae4f559d2a13c44e7846911d612847aa80990d86194c2a886bf0bda062c481500b89ea250430a8a311fce0ebc1d88a149faf25d478e89f71fae2b7445d8cfb09b63a5427889cf08d2403c4e04fd79fae20244e74fd786f20abc1628087155a06444ba8f1d13ee2e144e04f5589b63d5474a4b85893a16f41fb8b850af13c761bc831f0f2e402c4f289cf1e3a33ec45a87f115fa2ab40c88fd69e3b0c7c80589cf1d2a11a478e4b4b8fba02cc4fc903f169541165188fd4a07f25d44d8876113e60a541b6904513ca40fc47950478efe1e12822c97513621d844f9829506da40fc4ba89b1062e0db464881910ec227cc82289ed0c42153478b504592ea0db415782950dfe222c40a88f112e940fe587881711e13dfe3bb885a9e2f16942bb4b4b8fba25d44fb8f1711362c347bf87dd13f22d2c3ee897513ee3c5c44d8b0f113202cc3b3862b13622fc40c8903f1db61bfc77289ed0a0a40e281fc9b117e20644315833b1db61bfc39389ed1ae640e62a6857b0aee16e41fd4f4f855e1bfc4454b4b8fba25d44fb831f13f240fc4d8836d0f2e2794315904711362c3c5a58f4f12ba145c157831f161e0cec81c8eb29e9f26c41b682af12ea27dc18f82c5010e0cec062902b0a2e3acc2808f4f092a40de1fb84ac96971f744ba89f713f226c45a590371dca4112823c6cb0b2e3f644e05045855e410e5ed8b80a06f0db418f82af12ba2e0444d8b0f058a021c81b504182e204742a14b4b863e0db44a08bc7196605cc44d88a3114a2c3c42b87770a8e0fac21583af07622d2c50a503f8ece02ca81bd037206940f63808bdaa077113c21350399e9e40de24f89c0a06b11a42808490a0671fc416248ed894623b2818cae50ff540be2bb857b0b7a0fea594cb2919f540b659482c4a05711a475950298b561baa813c3f70925409667d8ce30a81408e0348ea0a0431b0c375501f90c2156a1f6c31907d93bee1d986fb1df540764df90198d86406247ac4a311e9406e1d989a0a03316c42c548f78d8623da5a5c31d16963b645184f2f86da3cba80bc551135140561d98734a0270fdc20b5011893a2682807c49d1e3d1ee63dc84d0a01b18642ba500b89e21b345738cfaa013233c2f85007919e15da60cc4f31831401622c8540a007168c2a5862b0aed40061d98fff86da38aa7fec3bf14c53fee2aa86be9ff30dac6174ff7907a12ea7fac5a31be13fce0ad80848f73056c26b41758f7205d27f8c5470856150a7f5c12500ea02a2774cee90d993f8640388169e9f11a42808781091a12445cd84d1010e049403a8107086a0b1402d804d06d6109c50f87269dd3228c42b8ed09cbf18843934cdd8df6397a5fac42f14612dbe310857a96970abc1bb8bf487db0abc7a74235841217b2059c33b07da395466e898b016625fc27082351fe2230211ac97f0a36397a059ccdd07da0cec72a898b1fc225f448a895f09623fac5b788c311821ff457288071fe213d427b82b1077e08d45188b4b06220be475880b3038228525a5c2b1077e08d44a384a1169508d61bd870d046a0d125a5c3bf09ee13d448a8bd90f5a3ba4158830105f225e40a18b4a9fe32b9457789789e4f0ac47934fed87663f9a7f5ccdd07da) (ReplayFast.packedGroup 6 0x2382087c0030002043c4468269114e2bac475889f0006000406c88950026003c35e849509b60c6c366889b11322b945618c77112e2df6280910b16fa211a63bc6ef175d2bae08786b715d64214722810f11b2004c00786bd0002000c13488a7092a136c06c8895111a1adc01b800d0cc21d4428b90cf170232cc44c8c7711a12bae35b8aea9f53065c7d451058b8e236a134c4710006000406c8895021e223446c831b04d20dac1c1836d112e213c390861b11c6441447586cd0dee0aac5ed51098b3a065c63851058e42186c39186b70072000c6af8227220a017c1e5875502b60d92882c037007629d4296850e9c8b017c6af8e44a10b0f2c722426980060004087888d11b2036444a831b055609a4842888484d3000c000810f111a236413488eb01b2225418d9104a1a7433c8698176a20b2364001800101b2225435b82ab006e003c00686cd113222945148b550eee441406d80b10936145c3aa83ab05f1441635b816507d60eac86787549a4f0004007800d01ca24160708151018509a6001800101b2225418d82ab210a2344001800101b22254155800f001a0ee43668899114a28a43bb82f907d602c40b280da821f00e401b82b3120a235c1b591051a4e23ac46c83a72212442c46e80030002036444a830f0df60aac46686cd113622644528acb100e2b0c51487771b0e0d1439982f907d60fa40a38269021e08bc50a8a3108e61ebc2728142a2171af4009800f0006000424a85010a36211a884c0030002036444a88d7001a004446c830f1d6a230c46487fd15fa1ddc75883e9037e0a240fe885903ae1b42883c0030002036444a90d182e60fac40c8afd1415349e35b8d270cb61d42693d105006e003c00680010a2e394469390d111a1349e001800101b222541558c7b016e0c5469351058566235c35b83ab077e2bac47551038d6e1aec880c58b21ff164432f81cca1fb080c1038275054943ce14a81de819741f406550e3852a23c261ec08b187a31ea6aec1970b360a5480f881907d123d619788d081b31adc35e80370026003c00680030002036426d90f3112e438c6ae88f50dd2124c38d88dd11b2241444690ed11a243be07280e102a205da47acd5d0002000c879889701b243ac46e88db21c6136c35b8003000223d42d888850dce1c6c46c890521da2232817c61b0bd535766ae88eb0002000c879889701b21af4877902f0dc21b7c46d8013001a105a876c17317922cdc2a1502f807600dc28790e3000600048178885055634a446c50c98b62223a817c8dd09b61adc15586bb0072000c01d80010022432419888d9111a216487386f711223e3c37290ed11c2188481750ed8b2e43360cb8ad29abb000400190f3112e036435b803700761d6c8768d5d219a143c296852f00be0f2487cc6710ea5433635e90ee9abb0364000800321e6225c876875b0d6e1af401b803b21f21d4c22986650ce2196c02f852f0a1e34dc25088850eb61aec01c803b219a357439086e31ad618f287cc001000643cc44b90ed0e9e058487c90fb80ba0f3287cc6b70d76017c1408594a1db1d6c35d8039002600ec0088a2521f2199432d90cd0e4243b431e50f98d6e1d6c3aa8a2521ef0a141e590f58cde017a871c0030002147c28c88eb108e1d6c87150f381b21af401b803b0e0a1454877cd3721d7127446d50e38d6e1af401d85170a3e23ac3a887550cca19bc338842700be056426c50df974e2bba86dc5c90dd5036635e878111ba000400190df112e236487590db11a243cc44690e311ca1adc2d580d8959f2b3c23950e391ba13c487788e10c12438a879c039006e0acc19783a71209438e1c18ba70e29036637386e501a2036487150db89e2000c00080b702e6436c41a88bb179243c657790d8a1d7000400190df112e236435e878111ba13c45d390eaa1df1aec009801121db16942bc50eb8d76004c001800100222bbc42782b3111a2ebc1c186ef0e2a23ac2fa875f0af6002c30488e0a1d317d4304857b11c1437e86f88eb0a3e0aac46c8d2911a200dc001800121d2211c87590e30d7a3944061815709a543ae35e8177029e433c26950e98df2439e7618b58a1cb113c26b50df8eb61c8c35e878111ba1adc01b80030002236486f90cd069a1d5472890cf21c6221405b817318f6436c41f50e3801e0034870cf8f01b9433635b80370006000472282cd219a357444250df8eb61c8c35b86bd0006000428b8519144a1d54423834d050a134c86ec1590799436e18682ab000600043d5880301920be404583ad21b3235486bc2b3109d435605b82f910021f9463d4d5d9c8a241446c88d7075a0dac1558173061a02dc6ae50d382a61d52866c75b001e003400090cd1ca2434606d90cf82aa05da864c32f21920e7c28282c90086397435b8f8f0dd143365128755050a0f340ae815301b5432e28f8eb4a193241439182c91489431e31286230085431619790c3814a0b8a860c03f007a190285fc36b05cd42f61ce839f00852aae390871f073a0e7c5554b6b8e421c7c2bb813516d542e61cc839b217142ee40186b0a17335dc02190b788861c7a85acf610a021c8c38f83990736110c02150b3816e2572858c12906cd42be1b1824906d142b63408ac10d9542ae132820ea15333bc1b3827d1bcd429e0d88576a14b0a542cf86889ab30ee41568d591c79))))) (q (q (q (ReplayFast.packedGroup 6 0xb12878c003000213c48788469114d447e44d8b0d1cc144762cc86c8a2331f7c79151158172126a883c3610bda0dac2fa8714a1eb16645dc438d8f0e203c1c6505b8dea416a7c8c59b1f2143a633890f4a1b3134448550858a2e1d627bac3b11ee93fe637d83c31af90366001800101b2227a6b5c8d118eb127c46d4aeb87de045c1f4442b885611ca08ac26907d6046408a847684d3047c087c11b08ed036663a82ab0006000488a8aeb113228a406c82f905ee043c0058269111e2df46b58df78172408a6b5c0d90006000488a8aeb114a1ddc0b883eb06e20e0486c4b7d837e00e4006801104b6070415288d314f716d4100426981b2000c000911515d622943bb88a111062df4134810f001637dc26d8a7b0d163fe41f44a7b9bee445457588a310ae29ec46e88cd18ea3d6444c8a290556373c6b5854702d628526b5cdf7222a2bac451885714f623744668c751eb20aac44c8a2901b235ac17c4df7a22a2bac451885714f6296446e4c7581b2000c000911515d622943bb810f00160a4c87483e894f72df435e8013001e000c00084950a02136c42387818a32150206cc7810006000488a8aeb04d2043c00586b70d7a0eac63a88eb0eb2191446c80d9220e37dc26d908481b32df446c911504d2000c00080d9112a1af4009800f111e44644538d37092a140424f84db108e221428c8a7aa23331d447587810d6e0eac46c83b5119a0edc0018001021e002c50a83ad109e0acc44687590c8a036444a911515d62284441889b161e09a435d80130022446434185f50af623843068ea11eb2023462b511980060004087800b0556233414983db1b063a826fbcc7511d61e0435b83ab11b21d6432280030002445457588a310ae22844418269021e002c344910707c2136c6fb8546a20f228c42b88a111061a241f0854898eb000c00083b9113d1e0663a878101b2043c3b34c758006000428b810f00164454575889915861e044758c8d1122226c5868b7d04d231d42fa86210ab2238263ac0030002145c087800b222a2bac44c8ac30f0223ac646889116fa1aec38f8c7511b217ac1dc86450e711e0688a8b7d00060004087800b0d7600e400980110f0217d42bd88e10bee224488c91070e3e31d42f585f10cda446e1a9822498eb00ec63a5107a2320dac46c91150006000435d8037001e003401d8743219e17b42f58353089e109446b82bd0a5e0eb416680c3220e036c468511996fa1aec01d87210e4e1d0c2f58c75889e31d288ac0030002445444f47818006000457588a310ae145c35e88d90f0205c42a184db09e642123c0c2ab00060004087800b04d22bac4508883113228a446c9105006e433c452877716aa226c41e8acb0a2e23343c082930d1643a41f483f1075a14fc88c83b7108e28543d784b581de12d288cc0010006223c28b800f001a14bc0618c7b11a2037424f847311b943a6001800106de0dfc86c47818556000c000810f001609a457588a11106226451488d9220a228c42b8517223215048748781108d4466001800115d62264514810f00160aac466845920462f6405c909ca20b0a3c6f08682a1d31af4001800109b6137484247818006000457588a310ae22645aa8517021e002c35e88cd0a5e14b402f825b093602e4750854109b628543c08f5911b92df6001800101b2225444b8b7d21d2213c159888d06122bac44d8ae5220a1c541c1889ea1d31bd45be80030002036444a8269220a284a5bccb79116940e61bc8e0e84d3000c000810f0016036444a86bb0b2e16641344df78d6e0eac28b87590c8a000c00080d9112a043c00584dd09e214e44238897215a17d446c8727075a29fc4274d6b829628525bec0030002043c00586bb0fd3004c00890e8821f35ac4708b7d11ba000c00080d9112a236488a86cd11362c3c56588991bee23ac15588cd08e6222c37d810f109e1fa41598f59222e2232087d11916fa000c00080d9112a043c44b88d9222a1b344528777113228a444d8b0f1bee23ac33a82ab0076004437b86fb1122213c30d903905661c9c470888d06d60ee417b82c307d206640e88dcf053144665be88dd0006000406c889511b2445465d511783320dfc1614b7d8006000406c8895021e225c46c91150d9a22645618df711d61af4009800f16fa125288ac003000203641878894821f1c146fb810f01b21d8a887c3c51bc21cca6fbc10f0d7a000c000875d112e2364882911511362b948878aef1bee1d1c42786f30de20f2c1ad83c9108e224426c842300bd4456001800101b2225446c830f15d5443e087800100061d7444b910511b21adc35d8aef1bee213c37986f10566211c448888d0caa0e0c3ac87150a5e14b42fa805f221708842f651058d7a43c6001800109b613c4842c781114d37de08788d90002000c3ae8897175e43c2087d10b1132043c84286b71bee23ac3a9830107560aac51482f7037e3ec635d85949ad71aec00980111ad537de8858899055637dc88282b31f62235a882c10f01b2441419a4df7821e236488588991452443c8428df6a2270374888c0b71109443e18082ab037e44361dc82f6a217043c1808aeaa10b043c1808aeb11b2196c4758645021e0c0484288989a571bec695508594522b0c15583b905f2126439c4e458dfa21026b5c5a30af12bae001800101b21b3444a42699ad6) (ReplayFast.packedGroup 6 0xe646c849911d60ee404488d1055a0c0c007800d0006000463a805902ba054c06d8039037e073417b833110063f4444a403998ea054c04488d1001a003c0ae80db00b2236424c88eb0772147c1818039000600045be82a3066207e444a86cd11322b0c5ac87390dee19144488c938aa2163a5becc7502a60224468800d001e057406e8b7d01b531d624c808911a200dc007800d000205dc06183d501ba036c13b828116fb236c53dc08911a20afc0068011094629ec19a44998112234415f800f001a000c0008c75109e12645be8d3719260f2c6b54d378932022446884a12245324e6d482bf0002000c63a884f09322df404488d1001e003464980dd1a6e036a649cda900b212643608001000631d44278e5102ae324c3ac4d378d82036401c80370dc2378c3aa8d3702b63a5a6d4c2bf0002000c63a884f09322df404488d1001e00346b5c0c321c134de06c8039006e000c01d80590a5e056c28783690e3e17741134b7d8d82036401c803702ee054c0a7916521a51266000800318ea213c04488d111b20c0c15f80d9007200dc007800d112a1b3444c88a3114a28a442b877716fa43a41d58499114e422c26d8d3701ba05940bb814f0a8636a41b14d3796fa00040018499114e422c46c889506061b3444c8a29114a1ddc87483ab057e00e401b8e5122920ea438d87550d6a34da24cc0010006236444a83030d9a226451488a50eee2df48748d6b22de00040018c75109e236444a83030d9a226451488a50eee2df487483ab1ad63ddc451885711362c3c04488d1055a03644668037001e003405880dd093205940bb814f0a860d8c50a836b22da3d62874c08911a20ab446c8303006e003c00682f9016245ac06e4d6b8112234415688d90606003c00683b51b9e424c1f780b1229d2df60018001112a236418186cd113228a41568d6b11ba2df487483b503820bda874c8d906060ab4366889b161e3b5c44c8a291eee45da76bc37f1dad2df66b584a511ba000c000889511b20c0c36688a50eee228c42b8899145231d442782ad11a645c41da8dcf05ee0fa40df8b7d0706225c874851714b545c646988d906060ab40018001112a1b3444d8b0f1ad6237444c8a291eee22943bb917122ea45da87bc3c906c143a62da86c521d243dc2c95177919a3e528bac37f058645ce11b83e8a2e335ac25288d90606000c00088950d9a23744518857075645bc24c90e980260034001803b00021b142da841508ae150427884dd112e211c8b8852f0a5a43a402f81c90b2545c6362875914b619bc232516f91b20c0c15686cd11362c3c44c88a50eee2d5456588cd09363f5423988cd0a763d641bf916d97fe0b0a6b5c0891ad536a66d483a8a2d705940bb8153228f053c8a34d5b870205c48a84c758112234400180011ab6229c63a80010006356c453912322da2252891c08911a200dc007800d00021b048a0875b21a603740618e5102ba1d526adc8d9075a022446882ad001e0034001800122d6448c44b84f10dea356c8ad80b1229e2fca891c00300020224468916b1a4e45b4473833110b21b0415f8039006e0cec1d088d906da0eb4181875b0e421b942fa85ab00163574891516d857e00e401b833b074223641b683ad01122344181800f001a1b348a8889902ca28a48a480dca2d7236404488d122d63e3e5c08f8f11cd45ae04488d11f1e2364181836d11362c3c64883ad113228a47bb82ad114a1ddc4668003000222541f482371b9e3e528b4c6550ed1324e06c80390006324a8a3c8d906060364001800107d62fcc1b59146a2cf16bc2c6516586c6458e3ad83a8a2c3205c5728baea2bf0a141ea515d84420f241b4515b8fbe20628acc38307720ab418188c311921fc43fe877705860bdc8abc1d122ab0e0c1f44f77855a0c0c1db8f769b070e046c15153851206fc00680110b2e075c10088d2a2a31b3457d83eaa29f059406e514d8f921e425f9c303075a2fca8a5c6471aa5452615688d90606036400180010162030c0ab82f902ba0eb48a3c363109d3fbe1568feea1d716cc3754fef90ea2eba74bc3a906c536a68998519108d022600080030112225c6d48895178e22645aa8e97228e237274bc003000244cc68f88468113000c0008da9112a23645e388a50eee228c42b889b161e2b940b982ad060623341c18089058638ac5ff83b5076e3f0c0b988cd0e2a3fbc2a44da9855a23641818003000236a444b8f8d1d2e229a7c6c383011613c47c64e97a1d636a646c8173055a0c0c06c8039006e000c00080b7228e229c89988470a3234a424d88eb107e20ec360875b1006215417c83ab075a1d543a9884f08a63a5c299836900b2089c2ee8da90e3d451e05b88d902e60ab418188cd011603243d287a315962c3c5148b5517920b1417c9093093613bc279837f208945160458f8ca287182438a50eba1d6450601b8013001e00ec249908b08d2144a89fca2910a144f6816870ca27707342ca513991c2004c0088b870b4e236a89bc0130022165c5c343c79e0e226a0a5c3c705f2052c39a50538712414a878c003000243c448551358a3631ea899c013001e44c6280912f88d21252896c51b0df21cd425b83ab01ce0d8a895c38f22531e1c40748d791ae43561df82b10a3e4352893cf8f11a1449642087fb14c5448e79688e0a24313e43854ae195c2)) (q (ReplayFast.packedGroup 6 0x66416548d9816a149c24d48d7852206540ef48d58a4a126a469c4f1179123462d88414919b0a3c811481d8cca1d623f4c51909351266268826b88a617aa12fc66b0a5a1d620a0c13f02821cd206cc7590d261d5201dc2950706364a01cc3e9006f1c34009cae5102d004637a870c801f1bc4387400d84d6097c1f440038a9a2dba000d1390006000440e8895006e23940098c750072235446c800d00221b3444c88a514521ddc01d83e90512223c00785c711a2081c0df832b1a6d003e46c8c750026000c000881d112a1b34452877700760fac1f488cd10b20a2c0b587910006000440e889518ea1b3444d8acb11b2004c452877700760fac06c83e90476223c42c828b001e237424c87e900721e7404784788fd3236446681670f1a3b8423944998006000440e889518ea1b34452877711362b2c009811511b103660008003111e31d446c8013103a225436688a50eee00ec1f4828911362c3401b88e50fd206fc8a988d110b207442ad400f903a126401c88d501b2003c008849f19ad234600680110b8e08023f4c0030002207444a8c750d9a226451480130072235417b8eb10d5e213c7078da9112d017e22d8548807700e446a80d9001e004485f40378006000440e889511b2004c63a803911aa003c006801118fa22644528a290eee39741b583e907d60a2414a816502e6234c468832b01b607f405881bf05f9004e01c88d501b2003c00890bf11b20ee447586c50006000440e889511b200e446a83ad109e36a444b8c7d11362b9400988e30de243c438740138fd2239446c83b911d60eac00980110caa1d6401b88e10c323f1201bc001000623641d6884f077223ac01c88d51b5200dc40e8895112e31f444d8ae507560364007801105ce43c4649403781b200dc01d8513098214bc296915d00bd1fa60018001103a225446c803911aa0eb44278da9112e31f444d8ae521e2000c000871522861de43f4481d893231d401c88d511b2036400780030002004417282e7065a0cbc36d86e106d6216444288d700160a5447a83ab075a0ee442788eb1b5205cc44b875507e243c428b8fc7103923d646c8003000200e446a80d9001e0044172832d10b2235c0058295065e2214173836b18ea02dc47a82f90ffa20640b983e691eb236400180010072235406c800f00220b94196885911ae002c14a82e706d612643718c7500261abc158884f1b52225c1f4881715ca1c343048b8891af0004001803911aa0364007801105ca0cbc44282e718ea23d44758e35112e0e5c46b4e358a3e1bbc46c8001000600e446a80d9001e0044172832f110a31766cf8b5691eb31d424c80d9001e004401c88d505ca1b6c371865b0002000c1978885016e1b8447a8d2710320b9c1b58c5d11b1349e3fe8e3491eb0eac71f48e78ebe2c4a24cc001000600e446a84990562213c6d488970d5e31d446c80d9001e004469388eb07720b9417390f106d61c3c45a88bb15fa1ddc36683eb11ce05cc47a4d278002000c01c88d509320ac44278da9112e349c26d908b09e2237272ec03911aa0364007801105cd36a606c800f002235ae1cb82e69a6f221405b82fc9a4f00040018c750072235446c80d9001e004469b88b5117222ec57e88570eee1b3447386c105ca0b9c196832f06d6216444288df02e60a541f5854311ca0eac6934d3789321abc01c88d501b2003c00890bf0e1d126601c88d511b2036401b8013001e000c01d8001002212641d583ad0772213c47582e706d60e5c44b91410a2a43c469b870f0e2a324c37885f511c23f144484d3780722354000800311b212641d6884f01b2003c00882e7072e225c878836b05ca0ee447583ab18ea22d445c88bb15fa215c3bb86cd11ce1b04196832f10b2221446f8173052a150c4728d278a2e1d7c3aa4c9386d6036400180010e1e1c548a18c170de617d44728891108e1954649852f0a5a017c8ae8221099a17ba649c7590d661ad4883835709a51fa63f488910a9a238224cc49918eb00e446a80d90602397224cc03911aa236406c800f0006000400884990ffa200c40c88a50d9a239c17282e7065e0dac62e88848933000c00082f90932206457e8c75112a00e446a80d9001e000c000801105ca02dc468832b10b21b2c2ce913711c131d617c803911aa0364007800300020044172832f22212df627386f30e1d29ee3b08b1291b713c452c449985f202c401c88d511b20364007800d0006000400882e706d60fac0b291128113139c23b403991b2126447583b911b600e404488c90eee43a2044c8db01122344006800f055a2364181849911d60ee401c82f9016203740b28f771a4e147c466800300022d6439c86ef0df237848748897108e206440e91330fe22bf442b88dd1702239c2a18331142a216476b8f588073236c01c849911d6147c46c83b90112234401b800f001a20043fe87e51032126c0588a7b01b9236e46c808911a2236c7c7803911b2126447583b9011223441568303006e003c0068899114a28a43bb82f90162036c53dc165228e05da46dc49911d6147c46c83b906060afc001800116fa31d444a83350d9a22645618b590e721bdc32288db112229ec0fc8c9298eb02248934b7d893223ac28f88d907720ab41818003000206fc17b87fd1006230c4528b590e722e0437b864511ce224436d86e316c9) (q (ReplayFast.packedGroup 6 0x22128a9c90f000e0014442514f855a0c0c17b514988b213bc69b513982e213cc2a15113826202a25d8c40917212abe5578bb0a2230a4c51948eb833223aa2b7c3010d8a2fb449b8a0d11362c342b790c78aa22aae332858a8003000455550b5800242d285cc001217142f600090bca11f00048474aed80022bb27dcc001218d3da60008f6896d700045b54aff80022bfa7d7c0011f713dbe0008f6e9d2300047484eb980023ae2743c0011d0d3a8e0008ea280ab000402a4e8580023a122b1c0010ac5014e0008052802f000400b40578002015a00cc0010031240e00089029aef00046bb463b800218ea6c6c0011b1937b60008dec9adf00046b74b9980022e62585c001161529160008a44951300045444aa380022a8a021c001008528fe0008a3e943f000450f4a438002290a73dc08b02e623740678faf0efa007a39bc6450ba11a6e00086b70d7600642c8869b2292444473d86bd0e6e127425086dd1ebe1c8c24a8131222543861fe8494a0cf419c4504737912a4524870469b8002452443b91111cf617d435e801510861244246844307fa453c5858a1f001644e444887230d3610642cb8737112a435e5bf8c088e6f000435b86bb00a6005c00a875b0b921b7c44f8177112621640718e970a3e1cdc86b80a8a29f39ec35e9111091a110c8a483fd092221dc2fa8015014604c444287230d3610642cb86990016453c4338a650eee228436488950eb6172444f889310b20a541dc904ca29f165c2ac469b800239ec02b869b08c9452673d86350c56223c000801500ae0fdc23285a70829451e37c85250e6143868708e7b0bea447e88f86c8a287127c05451418b6a164289cc2570d7a18f46c283f3091a125424f911385aa02a2888c0011cf60aac42187170e3a14042858f69108e224437e9111112a43847a351119cf61c5c4478eb5893a36ba73dc0012226225473d90e11d6a1b24451885711322d5402b850908ca140442384db002e005428c8543111e0594888913718f6221289bc49f01b9444e0008eb50a16014c2848177113e015c73d84650a02211c26d800b002e005428c888f2222127420c85c910b20a5406e888502e60c8c2a1885b0eee0fc4826836b07721c843ad88929d6b1c7c3938eb50eb6223c00088930d7a210c24e8491091a04c416a83f3008622341cc87dd109d3ad600080550e4e446c889889f1cf6002c35e86bb00ae225475a849521c21b2444d8b0d224e17c44488c0910ee44ce1fb888ea24f10d4212511b8492446a870c0010d6e1aec00c90e09d6b0b5475a888d161e226c5c051138002014c39391130e3e1adc35d8e590e86240a75ac36b0556021c16a888d06360b1272cc0011cb139ee000805300ae39ec38f872718221d8444a8eb50a6e444e35e84d314fe440e09381069d6b000444f88930772006400a88470df2146c39a88c315fa2e04364888d0b2e0b4c1668203220539ee75a800100ae14242808425108e210c6bb84db113e1aec1cc8249109e17c438088911cf6224c28d83b3164a230441e8e429cf714040008e7b14b53ad60008eb5111a14044238843113e0aac5cc8bdf0ec2224c44a86f920853ad60008501108e210c6bb889f0566444c1ce884f11262e6428d87611d6a2254891c8c3061e1e3a889c00117be30441ce8d76a22304cc287848b090e104a883c24704493a5e0008e96a1e32264874cac31c8143862cb8590a1a7000400c805500ae19cc2ca508b848e0b9a7e3cbdb14193f1615888409f1f18cc3904ee1825204226bcc309055a35e43654df7918627ee430855883a70004770862110ee074c44a8843143e0e7c30d800b113e3e3c50680011086287c44d8acb13f6136c2858473114d27ee000889914522284441889b161a188443b861b0016074c44a85991086287c08685f51026227c4fd86831b123c44147829317b21e246fb87c3116642727c7c301064e0b8c050888493f73e3c44983b913f53e3e0008645003236a62a886c50b2927ee000862110ee074c44a861b00160c3c5068899158619147708843143e0e7c31386290032224c2a885950b1e1ad47118da9108e223c4278eb50b6a145c0db84d313f60b9a770c00103a622544218a1f0c36002c31088770bea0004159884f0d6e0aac35d8599113e0eb41878a0d114222644418a29220a0be46fb8e978c8a240a6fbc30f141a22844418599021a42b434182931bed3a063808f4683a700044218a1f073e1884314805500ae074c3ad8723148a04cc5c98e5d056619947404e5d85c60b9c19681b683a7000400c8843143e0e7c30d86270c52188402a8015054a074c74b82e11cba06da74bc001073e005402b832d036e0b9c053813308021c8c37084650826223a0e9c89f11260aac0e9832f110a0b5e28f8d2883a7000444982ab00320ee430d800b0c5201541528843143e0e7c31088770bea005474b808701420b5c44281fd02e60c3442c82950b36413440c88610f4e1ff406782f703a6156a74bc001003200547258e5d8b66081271ac52b077a1ce26d4c0011126227c02980551086191c4488a1f07aa0ee45798e2301fa211a69bc51f0a81335e1c1871499271544329858e965316b420a4aad96522ab263ac5510cd2442a5c4c6650b292dbe332875291eb1d743a948eba1320e246bd48e59136238e5868c0891c3149464648dd86fe) (ReplayFast.packedGroup 6 0x20ec361851f215a245c5a184ab124d42b63fe806f00d60c0c156914f14c606fc487833104092d0e6818c7b121d12ae41d85c500da01ac5a18c7b0936245c48780b115920cb47ae84ab01b52d0e3fe87f100de01ac18182ad229e06fc100820503220cc4661890e8f93073c8da87c916861b0c49d4b438cea0ee439585570d8e0c3c50685990ece22644528ac30eee38ec39c893f19561c7c39185f506d642b429e83ea8f93018432586c312760c3c5068899114622945618a2910ae1ddc5ac8b430d5e1e443e4910ca36b46d449d830f141a22645148ac307723854322830f0ede2d643578b7722192d0e1dc852302d62d0a902c3b9107e20ec3bb885511862d0a8dac51f236a243c694cd2918f61abc901c83b2403230c5ac51b58662312c8da51ff82320faa8fec087058a029448b476b8ed60a628fdc38323f30ab416251f789da13ac51851f58e6a47ce0a4849aa3e30e1c8f7c4fb0e1d47b68ac8b56a3d701b4035803101ca038c03980aca3d30184888c28f2221479e1ea818506d14796186808b07060ab457091d6a3c7192c1e28e3aa3c30e143088e0e816b02d4295849a94d311b453451df88da02ac42191dd83560b9a509c6090b32284a69ac76f09a61afc1598d34a3b71bd41b9870ca3b316646e551d78772298a8eacadb1919336e14a8cdb07d1473614a83f0a397333c2ac51c786c208242e951c3958a354a8dbc46d108530be5618a290e6a2e8e3578a6296530e5c617476f92462ca401a854b0ede472a594cba30a9646dc49b80350ede1004038806b165212928dbc5510a9624bc3d48933174624ec733c5990bee1fba667c5f50cf23076393836b07d11dbe2a8876e91c706fc100476f926646dc2a5892f174624ec3b7893f183a333c4a18aaf006a399c1fe86c90b5a226c4718936a36f307401a854b1cce35441fe4c1d806a152c73383fd174624ec497876f127e102424f890f0aa224cc3d48da5062a1b3444d8899161a2b0c2b085f5183a2abc4a14c1d974624ec2a5892f00e201bc28f86f720d624dc60e87309ccf1dbc49f854b19561ae424a892f091a15442554d05875638aa5a4c50116913296038806b07ee10525dbc473124d1dbe5db854b0edd32660828366976f326435c8035176e249c246854b07fa470c5d1893b16fe00d435c8c99176e249c246854b07fa24bc733804f009a01442af85590c1217fc49b89330aaa210c04f8fe31aa2065c6824bb78a96326427884711cce021c5d1893b006a10046528bb708ed399e5d1893b1cce243c8db8327123d46fe2ff855aa36f326435c8491124e13c45d1882d1275399e0368c990d721244493806b01ca0c0464c8ba3127646dc64f86cc9933152c2a88c989bd3182449b4d19961e2b941c582cb1af637a264cc7051a3224bc5d1893b0d7624cc73387a90bfe156c53288a1116e1b4460b830106d646fc64c4d19925e2e8c49d85970b3224dc2a88d190ec62e2a8e1c07100d6165c20c505f813212b268cc5510a963002688c3830589312682f845a9843209c22d4c0b8c12471c2ac4bd7927616643048dca974734445eb89370aae4734164807100d600d42a88ba297af155c8e6807100d600d45eb859718912f5e5eb89170cea155c8e682c90d7600cc01a85510aa624cc31e8e671cba0dac6108d1914ca22dc60b8c0b127d2f5e8e68bd70aa2346649987a91a312f5e2ab91cd059200d44328ad723aa470c493892309462f5a8eac557239a154473351d38946127405751cd85921ae4038806b006a4734493848d0a960ff42d88418a3a3004c1f551cda39a248a8e7c4f10ef1473601a84710a96472e200807100d6104a8e4c10509ad3406038806f0bea17fc68051c794ca22dc38551c59ebe12525d1c5ab1cce470c2008ba2a3871ae424e90e0a38320e463d51bf8066154c2a58551009e089c3b786bb06d6013401a91bf127e1c8c393863d0eba247c1b6891b07aa0d828dfc383123d46f67618e22a37736e40e651b980fe01f435f51b7a36a0c04036806b009e013402884f118ae021c06e80b10186126c3f4807f00f6145c269892aa36b01b4035804d23650a361e2864b0e7109c61e2864b051a07041384ccf999e248a8d9c0e501c601cc06145938d66164a667c51f1aa2165c364889916aa126c8d98d510b2e1b2444d8acb161a02c42da89130b2e24bc036806b016e243c06e8087009e01340288479124e02946678fe2a36701c403585a7083146c60528490a2f316a48bc51af872e46b6159836096df1b145b751ab8bee17428d4cacb1fb923c61d682b111e23f841a251a7844617c28cfc2e505c204c48cf51a585660b848d1c393072a010a8d0c2b50a9e0b9417085770af204c4221919f84ae010a8cec76d10f528ee2aa85db04aa28ec6c6519b8b662b228ccc70b0e1e183c1be8bd8a32f1adc1b18369026a09240215195865a0cbc0114823896e208c4635193852a24045608682a323111409a8042a31f0acc8614ec587321c820a2c4bb096605140898ec4a31b1c8c38f839b1615462e50f839f0e45462624a857305cd461e0e4858ca30b1b0c77f5183979a1c3c29d9150a3032bec366517f8e6605041318a14a2fb0adc2a886b722f70ad448151798b5e190a8bbc8e5141945c617b916f8c8a2dda8b6c09f014e0422872c46921ca2e6a8b5c08d22722cdc23b516588d6)))) (q (q (ReplayFast.packedGroup 6 0x3e4c06e4bd785721a6a5e5cbcb17ae24fa5f6c49f09212f2e49b8bcb127d2f4e11185ec97972f4c6a3893b1b962e2e49d84ab1286155c2cb8599126e1b147ae8c00955f24ec25589431796165c2cc8aaf17152f2e49d8bcb127e2fb448f8dc512260c943688d0111362b948ed891b056612ac4a188991452371448983250d8a48a43858bbb0d5e425c49952298ede487e66386bea3a302941735097a12e1dbc5c4c6c51711425e0df82f707562dba6e2c30f0da2104c487832b1a02226c44c8b0d15ca28a48ed891b05663714209890f0e1a1c2c1b584f12186249a6e2c413121e0cac680806f00da01ac357855b032207f40df82fb0162036c04380a5212e249a5f6c93f1a02013c02680511fc6247c5118b80979724ec4918051009e01345e58fe30612155c6558413121e01b403582ad0d96226c5878dc517da249c24f913709223e4e23580c297db12ac028804f009a3f8c1848bed126e1b2c44d8b0f055a247c2ab8cab0e0a018401980311b063e4c392836b074235e419d8199144217dc3058bd91772210426e87e29f271b2c44d85f514413716028804f009a3f8c18485571956021c7c982c497972fb449b855719561c8c48f836b072e246c8e889131796104c487832b123601bc0358a0d113228a490f82df1b89487e0368413121e0cac6de80b1243b0eb461f51d1864a2404452877721c52fb6255894317a62fb25c5cb8b126d340625589430c12340449b4cc7809e013402884f109c2331c4935085875642142a14c4182e60acc48d86f506e60c341d691d10e190a661f583f104c20a625c5c4ab1286155c038806f0d5619545c54413818a248c90e8c41243e01c403584a90825487e2ab80350801310649185b1243a155c620521d99fa24ec90e84ab12861b143b7804f009a014490f80b7245222645148b5505f60aac35f84690fd224aa914d21f0d99489e15682faa44b2c342ad5223855a22d43fe82fa9a171d7c685521da43a248a910c061233b4674328521d837e487449d83150ede12ac4a187f7126e487449d8a0d11362c343b784ab12861fdc49b86c50b2a19946048932a43f0c3448f521d8ede12ac4a186c50b6216423fbc6c50cb61fda90dc1971b4948663778b24a42f06443f7521587fa125a255c4ab123d484e6758732a42313c4616520f894240a2905cb0f0595481e11d824107e146b6217842d0a91387e518877d003934260de818e998f11a44954c818bfe305c2ad880d86d6064417047c982fa06da320c325212112ae255891306161f24320893b2122226456191b48f5318345ec46418c821f24255891307721ea42cd8923126e29ec251851f121e367c39c47a98f9219041dc87a9101a24da3d4c07100de331c2d5876114f6194c35687a9126617d46408d52901b1f241dc880d102a2b0c70a480d8956244c14a87c90aae1904655870506160ee40308aeb07de0fa40b5836b0e4e17d43418e1f11021abc37d88610ffa156c8868195032e07041c8880d14291f2632084ab12260c2c32287c911862bf4848893b198e24dc2cd86410956244c18587c911862bf4848893b11921ddc462888310c219142ab8cab0772331c49b82950c96333c57583ef07d229040b5902310c708f42ad47c9809a013c0288d4f12561904322872b07aa1dbc3e486c3198e24dc323893310c62d6437d891b235e0acc11190ac90c7190466389370d86155c65584ab12260c2c1dc804f0e5601341ea876f00a23f8c059891b10c634242f6872704460d4c856d1b70d7d3426361876f009e1c648dd8c310b19218e38f87230bea0dac6ae47c98c82155c65584ab12260c2c1dc872b1276167436588a50eee1f2449b8767052a3e4c1f447c98956244c18586410aae32ac038806f009e013402887c91fc644242fa8bd30d4d1f265ac86fb0dee246c49983970c361c9a320c72b00e201bc49f86410f9218242ff893710c624ca3e4c641127e1bbc25589130772013c395804d07aa42b448b8d0912663ccc49b87c90e662304572886d0e1a174c1b58373041246b448d47c98e5601c403786450f913cce3238e1e9a1324fc37784ab12260c2c1dc8d09126e166c5ac8295118223144648ae511061ddc6168a410a7e0fba70fce1f1b113426320872b00e201bc431c6530f931a9c35488630ec5190649f86ef0956244c18583b90aae018401980350bea190c32087c912761b3444d8899114a2b945618777185a1c346bf8b57023e13d429d83851e660fba3e4c4ab122617d485689170ca60134027872b07aa155c038806f0f923422856c30b032e0ab41c18cf51c791f26026804f00a217d4906892b0dde1f2415a90ad0e1a22bc8becac316b142b61b583731b32246a3e4d1b70bea1dbc2f287c90daa1afa3e4c033036e210c2f288fb11f20b84493808706d62842255c5570ede01c4037804f009a00cc02880350f9224dc2558645240e24ec2e286ab0d4e1d842fa8641127e42b448b832d241645f4906892b236e2a5a906c4e11a9e2d8461650ad877242b445a8e3ca41701bc035820702fa0812904c207040a05f40dd5207895619143e489370e561b1c18786cd11322b0c5ac86f7126616bc038806f0d561a9c30d8762895712ac49d830f15b646d61dc8e1489571f2449b83b9059212ac6a9873312661bbc49f87611687186c38f44ab8f9224dc2e283b91186) (ReplayFast.packedGroup 6 0x1bd438588b515fa1b3436483010626165c665891297971bd41bc913c973b0aac2b7892709e2013c0268051173a002403b82bb00fa0adc48d8fe30dea0de438988b50fe22f2c4878c0181160c1c1624bcb87b624bc3b7806d00d600cc06d80dd06621b8c25181b515412e761ed892f195e15bc49384f117660acc48d86f50e1622ec3bb8b9d12262f2c49b891f17ef0dcc8714bcb8ade249c27882b312361bd438588af15861adc48f8c41121e2d9c3af90cb12852ece028804f009a3f8c2b7892709e2247c66b88b5105e15bc7ee8926973b0f6c49785bf10860f6c497806f00d606940c3820096630f6c49785bf00de01ac5984b8b814a2e2619582e48adf15bc4914b3183622fda56fc3790e1915be2b783db125e16a4652456f87b624bc2b78597194a248a557c3b9229d15be67e893b12260f6c497804f009a014418986cb11362b942b789430d8a2abc38586f10de61bd4499892b123611a468b8b50955f1c142b78943155e1b143b7804f198e1afc563c8dd0b292abe1ed892f006600d4332865b0c7e399449148dd830e07322b7ccfd1276244c18986cb11322b0c44d8ae500c21bbc6168d7f0e1a13d427b856f126e478c50a8a31070a247a2b7c4f709ea24ec48983130d96226456186ef1afe22843e983db125e1dbc03085a3166224cc626864d142a28c411e82391b82077a255c1bf15bd104e2d2902087b7013c02680510956250c209890f07b62abc2b7875f126e2e2c6818fe311ba22d456383db0956250c5c486c10826243c19890ea91bb0144027804d0826243c1ed8b8b1a063f8c25589430ade247c3ad893f155e2374360876f243e335a5c5cb8b07b612ac4a186c11712104c487832f18621baa5c5c4ab12860f6c2b7875b127e249c278875f126e2e2448f8aaf0826243c027804d00a23f8c8f58cd7066222d4563cf83122515be1ed84ab1286342c028804f009a2b1c7f1856f127e2abc255894307b61b041648413121e2e245c586e50dd2300448f859706020cc41568383122647f40cb8b9c971715bc49f893707b62e24028804f009a2b1c7f18aaf0826243c49391eb09e20cc448f891320ee335a5c4cc4f07b515be1ed84ab1286342c1ed84ab12860b24391836b11ba1b043b786bf155e104c487804f009a014449b8ac71fc62e24647856f08d21ba4299891f06020cc43aa8913075635725c4c051009e013449b8ac71fc60f6c255894305921c8c1b58aaf0d822e2448981970b362e2c180901f123e20644408cda971712ac4a183db11ba1b043b786bf0826243c036806b009a036c03f80c2971312ac4a183db0d82104c4878331165316cc3734ac78956250c1ed86c10826243c6258b68955f0f6c16485f5155e34045d94aaf87b612ac4a1875b0ebe37a449f48dd8bca237248bc305032e3cfc5638c9091bb23741ed82c90956250c3ad87230e3e155c0198031006a0e841a68d0b16de18f246ec3db0956250c49f89170ebe24dc48f860911b9245e49f8d01123e2376028804f009a3f8c15583db0956250c2ab803306060e0c48b891b057206ec46e8913032e0b0c3f98d0b14ca3e0449b48dd87b6104c487806f00d6237248bc38306060aac1ed8413121e01bc03591db116a1fc447982c31226064446ec3311875235e29d84728adf11f464743db8ade2f2c48f855700660f6c46b83ab075a246c46e8917072e46bc15982e1145f05fc0db48dd8956250c5578bcb123e1d7449b83db12260a5449d830f17161b2445087d311362c343b7819720e2077c49981bf1711235e1ed8913123e24ec187856f17161b2444c8a2911362c3c209890f00da01ac027804d00a2235c7f182ad032e0be460682c691af12ac4a18aaf1796247c49d830f17161b2445287770eba24dc1ed8913052a0fa41b583ef0ade2284441889b1596155c6558413121e00cc7258727010e02942fa8927148214fc23b43db9796247c49d830f0ade2e2c36488991452226c5868a2f1236235c0df83db05ee453c1558b29122e06441cb82e087b728bc48d856f17960eac1ed8917072e0acc6a382e087b712ac4a18aaf1796247c1db83b511ae06fc49d830f0ade2e2c364889914522284441889b161e1d7449b85571956104c487806d00d6018415682fb0162036c04388dd058a0dac1c083db1d42362c3934d478ade12ac4a18bcb009e01340198031072e0acc0d191af15e60b8c1138075021246dc5284b299796155c6558b8b055a156c594891697d70e5c39348d780d601bc2b788d6945f247c49d830f0ade2e2c3648899145201bc0358a2f05620bdc0df88d797d608122b7c93b171612ac4a18aaf1796247c36488991452226c587875d126e155c6558413121e01b4035804f009a014418088d712360ac41d682f705f202c46a3891306563f8c1b682c5010e15bc06e4d47860222943bb88a11106247c03090e3052a07041b5836f06e22fe43938ea1183d235e19d830112762e2c2558943155e2f2c48f86c9114a1ddc45088830eba24dc2ab8cab0826243c01980351a8e245c195839712261c9c14a85f50c7a1a2c34185cd08b22fe491084ab12862abc5e5891f0eba24dc14a88a50eee22843e98705171601841da81c107d22bac46b8d51a2520e426a3c2bf066a351c49185b51aa1351e15f83350adf248c2558943179624ec2da856e980301b4035804d0922)) (q (ReplayFast.packedGroup 6 0x9141514f819fca150a7b7c16b20453cfe6958b6123b53b5e0e382029d431bc46748bba9d17094c1b04a3b8062108407e8105008628ec02a4e83a3b6387e5b08a469bd30ac46e04dcb856225da6e2c437084d30d61818c349b8321d43854da9932a065c4b04d8782ba0f326aec4d909a204a40834d59807a14526a3c9990c12265269ac07b020d34ce4bc894712ee34be18683ad1fcd345e0188005211d342e68184d909a204a421e85149a071124219846499fb0e9426c84d10252110428a4ca581160c6460a4c9b82620ea2647cc7b12b531fe18182ad016e022c0b98a63184a0322570cae114c531960188007000a225a629c417083210ec2004c518bea17ac7234c4b850600ce01880329883376c3854b45839e2d1261ec5f7214530a618691d695770ab455d4bbf860e31422c9c60320fd163e0188125008514462c9858e8a1b143401f851096930c5c6ae4b458e5602ca59ec6f520712cc615f80b296330c0c6ac4adf863e442255dc307187905d60328174948f1bec80a494386323e3249fc3171dad24ee37a9058926f18b463249338b362cf2497c6f520a9249e2298e828ad315542b449238dea2b7a48fc0691fa9244e2a98e8a921f1bec6c348bd8aaa469a3b7c27b1935159e2b38f5e895f062c88d442b82fe441a1f0c55121290f6e45b8871152901c62d889a080df00c40038005113d01b6337804d0b2101ae0df80618cca36a2028c031000a001c481404f81320212026c031163100ce0038f6e8063248c1ed892f0b4e00c449f891f00a2013c02680331fc60f6c497876f00de01b40358303055a01c449d86cd1136228444c88a515962c3c4418ac314522d543bb8a47124e360c48780c51eee22f423c8473010e136c27784af0aee17d46258c41126e24cc621894300c20b04215853b0a7e126c05880db066a08040df914f07c21a1c3228cae8857247c8f483f080c30144027804d00663f8c48f83030d9a22645148f77055a226c5878d831142220c037806b00c20b0c1bf842b1eb2244c10081bf229e0ed450a44af80a2013c02680331fc60f6c49781910ae612bc1614a4792460f6c652892e921f247c0198071121e0144027804d1fc60c0c5df893a80e3248c038806b148e210c4874a4787b624bc028804f009a00cc7f18923148e249c48f8303011605cc05b847901921eac41a484389461062018c91f00a2013c02680331fc60f6c497876f00620e0c2fa88430aee249c48dc19109e22b3c66d484392460f6c497876f1655179637f8840859f0fdc24a4033859e24ec01985e50626244a2f2c0330602248c1ed892f00de01ac0d885c1040d0b3e48f8b3112260c2c019c033123d0b261df8eb0806b021c1714033806600d449d403395b600cc164893f17661792164c0330d6e1ad401a893b07b624bc3b7804f009a014416782c9124e1b3444d88a51596201c3bb884308e611e426d84dd010e24ac55d857705ce31041b58397126638e448d86ff09ae0eb41588f9695770f6c49781b10ae6244c393836b072e246c72090e31286304449b484387b624bc3b785751896310449b893318861796362894285930b3c01986b5006a24ec1ed892f12461dbc1fb8abb169212542ba8579093e021c62581b1121e24dc4898173016e167c5a280c8806700cc4218926806700d449d86cd113228a444d8acb059224fc16783db125e1dbc027804d0066014423984790bca1374043892b0d7e46dc0d5857705ce31041cb891b04520eb482e818e859f0f6c699892e859300d449d83db125e248c366889b1596169c01885f512460f6c497876f0aea3f741fb8926806b0f6c49789230592291c2de8927059e1b0c47686e7121e00d461481ab127e323c36dcc7f1fb90b3e1ed892f124616f4038806b059e1b6c20c42cf865e243c0b983db125e248c52389270b7a0b243b78c29127e00c47ee85f5159615dc42981ab059e33f2614c3db125e0b24027804d1a5e24dc61489430eb61c8c1b5839718a6246c3aa83ad0a2e20da614c0b702e6147c9028d9490870f6c497892307ee1dbc47e88430356169c2bc403587b624bc3b78033006a15dc6148c4b18821c6431f4d01801206ac6b74cfd8ede013c0268051191e150c26e90ad1255337e1c18cdb8606337a665c2b90d7d300e0b58c02998f146c2708540995f1b142c54cab82fa1642647c04f009a014428b8519125646dc69a4c4187b624bc2fa86211881313e00480a898970f6c49785f50c563106018893e885722843e9889b159601842cf8295148207942158e1e983713c45e68c2c976f328c626456f916a3f7c45c40318ade249c2788031116a20bc5db4bb38dde2d625ceca6f05cd00c660d8bb3173a15bc49384f100620f6c497876f009e01340288c2d1b5a1c544a1892b06d63104625893b065e1b048ef86be98970dac27883db125e1dbc62b808705ce06ac8db8c6c98830f6c497876f05c60b8404381ab236e1afc3608c571275306e48f8bb3173a15bc49384f107b624bc1808c1b0e2a0dac17081b11881306e180891f07b624bc037806b116a2bf4625893b064a244c0d88c1b040d312e48f8b3118830c2c4894c3b9a4a1afa389c713186322d4606c82f1fb92e765ce8d1712352e76028804f009a2e7449d8c0d1fc615bc49384f10dea2e9c56f4c0d8ade249c27883db125e01bc03582b31236) (q (ReplayFast.packedGroup 6 0x1a9a118c26504621ef258fcb1f0a894ae615b82b5112544ae64480b719862aec27884f309de32940cc912aa56f17bc2f5818d04491c76326878c87bf1c741ef52b581420b8a1f1c39717d60f7e17180a116150f6628f86ef09e20f7c38783d90d9a22644518ac310ae335459243d98a3e0f641f18b1516490f7e27886ef0a3e22d445788b915fa2b0c42b86cd164a0f7c2a152b38d421a6412c5155a2aa134a958c4691736455626880fd0842010a5fac383001a0fa4161917503a21ef60e187bd033908ee1c186ef103222d4461915507d638f45d7823b22fe04645fa50d1864e4342957c6b90be623a43b752ad87d24aae58882c29bd70e646f552a9862a0c3c4a552a78dfe1bf44c952a5973247dc95052a3893a170c6b852a18e421c7c28490bca53f092411442718df60a54478837106de0c2c50d88c51192220c3bb82710d124a765fc9022a53706942bc5299852a413294bc1a305c14a56391871f23ef18c485e4f19835615ea1e1c89b11322b9456183c123ee0f0c49787011e321e348cc51f791322b0c1e0889b15ca24bc38087350a521e3450a91f72331044e1d68112843f087c00352938d7a069c1ce82e6a52306141148e8d0b294a3e35a90f89d1f4a3c1ce839f1d1d4a3e35e82e7251612045768726a51b0d9c0ac8108a5171af405382e6a5130d841b383cb02114a1e35c857b07f211fc942c72725070e6c1cc8042a5031c8c38f839b15d93a3e35c804315da3a3a93fc6b9153e17b452182570872190a93ec3991aed28de51b82f6a4f71d748c6527985c2334c1734d0d982e17fc68652778d6a1ae43378594973f2e7c3995173847a45ca93ac8c1100e243a939c109008605641cc9271842e0d828f5c35d23d549be18082e51d752afe2588dbf157d49b604c8beca4d7278c2ce8972a32313744eb4031806246428cac0312329465e0189196a33f00c48cf51a5806246928c6c0312319468601891a0800300c400050b5806242d285cc031217142f601890bc95db00c45764fb980623ee27b4c0311ed12dae0188b6a95ff00c457f4faf80623eba7b0c0311ec13a460188e909d7300c475c4e8780623a1a751c0311d453a160188e84800f00c40034005806200126bbc0311aed18ee018863a9b1b00c46c64ded806237b2458c03111612e660188b98961700c45854a4580622912544c03115112a8e0188aa2804700c4011402580620092021c031008528fe0188a3e943f00c450f4a438062290a934c24107193b861b3836102b23b82933c9d91c4627e2932c0330a21498e30d85eea4c300c428184ff0085497e35e846b05ca068c00b525d814a04b409790c30d7a1242924c0a52491496e12981baa4b3154c44a5257806242f4390925584aa0b9a7e6c0311f9932de018852d0a5e32da929c0311aee18fa928c6b90886111424a524f806206c485385790886467a926c9f3077226aa925c6b30d6a46da089c30f02261b2a8d1c0312345492686182e504a6491e09a83a6a48b095c12a82e8989315048208c48a48713c45dd52418aa6216291fc0310b62105420884a3004548f663e923b875a044a91cc031143e17b291bc03107360e641a88043148a108426a4fcf80623f3a340cd910d0148d60948d349bdf05846f75233877226ba918c283039948be27f84d6a4430ee439c51e9a3ae11b444b86ef11250b5e35782d6a3af475c4fc86f313b5475e37786f913b135d64f886ef13e531ce018918b23be48842fa86210c361c7450f8629025204cc28591e90566475c1b382e70602177c2ee8223032206dc72e832b03d207dc9178d75246231cc4f986f913a948c64eb86f913ed35d64e289e1134e27444f28d7512a548be362858ca45b00c400281d2a3d3462c8f491df1d6e267c36280312316477c9108a1f0a1648a48f4918b23be3adc4cf922d00ba016433685330ea148b68f4918b23be3adc4cf922d0ea61d440b0921f0aa2249a916d1e92316477c75b8665133d48ae2f885eb04fe0892914cd251cb548868f48721072e462c8ef8eb7133e2dbc01891e90e420e5c8c591df1d6e267c1ce90bd086e19948fe521f8062001c002884ea3fb17ac8fe85eea40b1acc3a585eaa3d300c48c591df1dca47a438e90bd086e292e2a88a4aa3fb15548f5c27d044947a601887012316477c7b4850b13860cec390861b23d204cc55c89d11dca136c87a89d70d8247ac17486e70322165c56951eb8e020cbc19689a512a225a41d68295209a295c40b51e993321c044ea51df8062141428390bd1ed1462e018918b0e3d475e01883971ed21c8c09982e2a36f00c41fb8f1f0aea15e4718844504aa010a875c6c321d53fce35d86b902be3fca8d3c6c30b661632894c1a51d19446e15d82b91119441e33887589a6b055c69a50ad8bf2260a851c5a30b19425e2738c2ca12b169c2c6508f809a165283bc0fd06cd41c60b0815909a51f165618e228f7b1f143de505d96ee3ac27bcc38505260fa2459cbd90f0a1e343e088b32209044e4528777113228a444d880715ca1bd41b982b115de476c4978eb1068e0d1421781130bf22f640068f78a0b30084254505589e22ee281ec06b05ed40e63308750a0430ac481e501f841209625b6cb6d0d9d40560ae80849fd311247f44fe5877e0ac417f4fdf8176014a7cbc6ef19d230b27c9c6ef185a3e365b08b569f07) (ReplayFast.packedGroup 6 0x4d7610e85170572165c2d685b10aa616d40c781bd03222fac9c8935d0e6a230c57e86c913de27844b889e9187a26b29cec4d509a2040c35a800727370a144895391a6424e429c9c9750c8226c29c0cf9f2702169c9c9539981664da44cd53979caa1bec4ce5395850a09f42f653939f3e10041d29389007e00240038107050a135c35a8912a7234dc44fc538fa3b626c29c6c85d14ca2b0c45087350d9627da9c5c77725314e061ff83fb0a9e15c401f843527024e260b0815909a94e060048007009a041c13e84d70d7a063a9b0c125020d3e7e02d8f9f00ba0f5c9b084691f3e016c004852d09a2439420e8451020e04949c09387881212429c2c9e3270a27c259fc2af167d4e1660489eaa707279c4cc89df13e225bc2ff891786f2245a9c0c46907fa153c9bbc6c50b2a061c35f5361a6c24ddc20e936ea6ff0384071812b01594df64cc89ab130a0fb44ab537b939226145e18956a6ef3e7c02e805b26ee0f5a9bcc0b3131d4dde9b08f9f00b600249929375820e00fc9b7c5a707f54db627889c4a6c33e7c02e805b074a0024200803f020e0f5c992c52d09a93e7e7cf85a31f3e16ac7cf85af26c243941a8936f1f3e4c94225845326d94dce4f489e1178a27d29b8c6ef0dee27aa9b6c72700ba4d6c020936ca6df3e7c9b0846909a210749b6c5ad07f94dae4fb89f90d9229cc7375325a1ca03f4234805b264a10741fe8409081a171c02181770922334c8d98feb034e46929b0cf9f0b464d829b4cebb0da14d9e39a88c3105e2bf43648fdd13954d964fb89f920aa273a9b1c38322a14d867cf935f8b5a0ffa992c52d0cc24c929aec9f71b4a27929adc2a326471d8c3544f9f85723e7c991846926894a5e1969296a6b30cb4170534d8a3e27e29a5c51f13e54d162a98a96a6473e7c2d2933d1f3d4c8637786f113d93e7e15c8f9f0a9e15c499090e508d20d749a553219f3e15c4990805b2646113c229854f268a1ad49878594a66f4cdc4f7534585721afc26b858706ba063a991cf9f0b4e4c8a9a0cfdd139d4cde4f4933913954c8e2b8854f05720fec991843509aa0d742c2818e9f3f4c8499b846921ca0d741a89345083a0ff407e804308461c9c15c85b526aa3e7c4f889f513d6278c4c489730bee2b7a7cfce4726a20eac2cb8f9f26824d329a8c96f13be27bc56f8984a68b4cdc87283510e4e03f41ae846926420ae41d588bd09a2145c9a283f300864d1c1d585170b2e391c9a88e470a2e0eac2cb8f9f9f3e06449a08e6f0aba1bbc4f0935796f61cd27cfc25905124d0473786ef0e6a230c4628afd11061b247cf8682a6ab154c0d3934aa6a7161c0c7535193e6277c6ba8df70e694d162cb85cb0aa6071c0c78191269e4d4c9a793411c8e15744db534190ba299456188a10d9227a48a589f6a66f4c841d288bd266e145c9a093438ece1c7a9a0d34726860eac2cb9340a66f4c841d283ff080201049a286b9117a0ae42cb933709aa4c941ae86450b0a063c0c8935113e24d4e4fa89eb1cce278a9a8c3ab26a221749a98ac3189a273a9a8d34d26a14d4e4328ad71fb94d3628f8e6ea68b22f426884d706ba145c1d585970b6a4d340c881bd17d64d3c9a29351a6864d069a08fdca69f277c6d289eea69b154c15c934b831e4d262c386bea68f27c49a2c9f913ea27ac83589e2a68727144e789c7139241ac4e55341905620c45618a651cde1bbc39a533f89e22ee45d589e8a67b16c41ff533b8eee219a99cc4f117554cde99a841d25094cd626a933386a21c9a98fc3ff0d8a4c7a997c4690d7d4c8615c93210a9e4cbc2348c6ca65f4c84296932f16414cc615682f6a65f14b43a285a726470fec21a9322a64314b49908b20a65b4c744fa532b8ff6226c3648bbf12b14ca62ac89dca64f285c38584f113454c6698c898696431b1459053218a5a1d14990932589a211a4200932388761152990c74105720e9498fc46914f14c764f889af13d6278c98dc31b22ed4c664c2898313024c5e4fe9176a62b0e6c0214e979d2e191c1f05313808610847425311856617b430e8ded20ef468c83b530f85020f52986c15700f6030a985c5b916554b5600392d49f1f0e747c74d6b856635aa984c46921ca38e426b52b9a5720b9a983c495010e316416253058a0211a47d7871f0c422bb4093813121ca135c71c8494848b1aa43518273048a16ec1514ed783463b5a981c5bb249d2a4e3228a92a6031aec17252db8a96071c96d52ff8a96162c2ca85a903994bf62a585a9034a2a8297dc1ad05d13dbe7b783eea5f31654288854b0b954bde2a585a90b194bd61928f4ca5e70a040e652f1874a1052977c75d25492d2e2a58b4aa5db152c2d391b6a14341cc2fb90a0a5d70de4491880b90160d1a974c38107e14b9e26e8bc891eb198c47a52e5892638c405452e38b6a4b863378510a2cf196c8b352df87060faa96bd2d325ad4b766258590a5b716a42c852d98aa6165432e865f000d4b5e0b08453050a4b560028892a5a7114c0b08285000d28d61048a34a5a31aac351825105454b3e3e08784a59b0a546c952cb86e2408a964c77b003d4afe2cf92bf25313e6e577834709b63e6a963c3731fce205c5728abea58b04cc05552c3840a080c12682a4a5831eac45d52bf95f61b4295ec027094a038295dc0db024605da3dec975131634b44f24265853e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f345bd8e3aa7432cbc5d083d314d200640304e2587a62e8459783ab074a47244938e250e9e4b5ca0593a10be20d3c393540b8a2e165c1ff88970dde16c4a054e258bd617bc35c835d09ad249e26884d50d720d742f843d3a81a0f4c59783f7277a2e842b293951c4a249ca0bc005111d38969ca8e25111d0f4e5d0940d0aca4e545978597282e058449394030b7a507463283d30e3d50760b09055800a3f3482a88a6a82f2e84a068565272a2cbc1d58597280617041fa85bd0b7250647128859112a002ca0b8e5f06d642f444f936928372bec97a4e2588da3894002541982b2014c23684d2a82f229c44b90551129500e9fc940307f50f4e3a383d2a81b504c5978ba1281a4ef41eb8b2f174250349de8469143a50560268060a70f11a426884d3207e4d849c35413974250462a89394a81f0c544a9540d874a4e249ee940d27b213442298401008247f2a06c3a5120e135c20086b92807010491553dd850a3abc8fe4ba1965e2e849ee940307ee4c24082888ea8072cbc5d0940327b9502e44a935711255026534933509a1500e2d39402a80f001422791c8a80b4d044fc5403a7f2223c8e4c46d239150065fa914ea76f266c4f489f513de4edc4c353ff93ee4e0c3654cd9856e3362975c2af25d54ff69e4889b11322b945618735133e27e44c593ef12454fee33980509f833f044c553f9886a0fea9fbc99b13ee1f744c353f59336261c1578346a7bb4f741e753f3933a27e43ee8988a7e3265c2fc8998a7df27b42fc89f2a7cf11b444b8891114e4ce400553dda7ba1d345d085650e9e4f9c9f6c52d211d4fae63d8948a7d30dcc4d053e780b638e49c44fcb9f96226a9f2c2af06da0d1a9eecb2f27ba11b49e1805307994f7626984d102b243ec71c532d8d7e134c268808126692e865d0932d165e4c24082933506a21c9c1ad93bd27ba01541ea53dd88d213441d5859707924f74632806f112221dc37885ff0ab2219c5328777114222dc50b8fe30d9232dc86285ab0b66454c00592991f9d4cd602b8e38a65b2e849de8469265a4c2438f9361206a102481f84d10e8e4ec2996cba1277a4cb41eb9335277a4ec69d883d6a7c736a44bb53ad88d213429c1c30913154dce9b9936aa70317fc70753738e6a230c4308afd0d924dca99acba108d2017471c84d0a65b2e842348b2f261205649b093350a5a1d3c3a3874d009a4e049968005275a041a996c15926c20eac13b86a901ce165c02a8081265a124420486e30b6623e49e4897b27060ab44df8e4727c626544b0898d07062d22996c08101ce4cb42488409095a4be41fe8f9f27954cb69e49319055a4ebc9eb932d27c7391c97553d7932e26544cd917713314f2e19582e2a703101421d8462a66b2e84984815926c211a4268843527012e865d083a527964cd438f8747165e4f5a9f0c6f713714f5e1d293d708da39629ebc4d7020a39629e5d3cb17422cbc9eb513b8b661b0c89d53df800a002a9ebd33d27be0eac9c8859727ae165c5348897112a29ce44888770d9229cc5e253df874a4e242cb93dd000a31941ff889110ee17fc7308a6511421b242d88fcca7972e841d28b2f2786135c9e2c10500a94ebe4fe830313594e369c8938d275e1cd44618afd0d964dca5d0c3a527122cbc9e28ba107ae0e949c493dd120e4f2c26a4ba1874a4e242cb83d7074a4f744838ba0a7bb14b49edc4d127b311b402b4ba1a64a001463288a7112221dc2788ba11789241e002890708014f5e28b936b0e6a230c4608afd15ca1b244e589e113d2490c4fa53c5874a2cbc02e8059278613449e293cb0a6d4f569e987351186218457e86c913c22f864f48be113dd4f4e4fb8b7f279d4f469e886fb0dee265a9e8c99f0dfe27b29e7c9e5279b27b44f98c0913ed4f2e3a3871ea78b4d7c9e2536180ea4d829e2c3ff0b624f129e4ce7d133a1bfc4f553c7916e476a9e2c597266e1b2444d8b0d15ca4f047238559138a13c473e870aa66f4cdc4fa53c388da01529e0c9e313d62f844f853bf9c8e1c329dac0592763017429b53af9cde27e29aec99d131226bc47989729f3f00fc02083a6965f3e7c9ae93bd000e4ebc99193b1165d4c8e2a7857127552cbe9d7935d08d20ae49a28b2e9c7b269c1c1898098a310ec1fe4b2fa75e3e7c9ae93bd000e0f2498483510e4e4e442348e3909a2145c07e82b904fa0eac2cb85532756064462883f30b5a16d402193a326aa4ed439a8b2f11862bf49b44c51a75e3e7c9ae93bd000e154c9d583c926120d4439384691c72134428b828507560ff421d932303224e442cb85cb2746068c9da87352632314446188c110c22b942ae8e3d134d2cbe4f089f713d21cd459791bea75f3e7c9ae93bd000e09f4142804d275e153c2b8818f0d6e244a9dec16102b22e6a9ddc295134d4ee61849176a76f17e449153a79c8e4e9c4f153b593ea278c4f5906b13e14ece386899506f22602991c277050a4c8a9d7d3af276315549ca53af80b24d7423480092612041c9b093ad807e4e069c383fca6bb3e7c9c0935d0a9e15c49d580070206058426a8e3908424dba9d5c2b905024ea610e818ea73b0f241e58006a6bb4e047cf83ab08020e941ff8041117a4e740b08007009a0f249ae53a793d617dc4f853a5a5521b2a9d1d39f13ed4e8635c872706a2135a9cfc9e513da26c44f9830f22ed) (ReplayFast.packedGroup 6 0x1b14a31546d8b6a0ffa493d337124e51ae364889b161a4f04a32c55926d939ae35085cb08125194735946709b6165c9e48926a6ab0ad49aa81a724dd519ea1a93091f9612429c6c4511c7149be12482e69cd7165c5c78401074a00fc02084d109ae51543dc85171cd6338400481b726d65144937938ca8cb1a842e5840927920d342cb946528ce51a626d8926a8cf50d498484910a5e4d82a32c6c50b2e2e3c1d284d1176a19c4a31c7690ea551861dc898c9eb73d6c1a2545f8aaa087c2f6545d8aaa08642f846a18d42516e2d68a54a8b33b0c7315457a72e2fbaa2ac4d11f96135a52ad03f0ca629529afc4d3270e163c03a8f7b00a5372e1568dca8d434d7c3505453a87e2c92350c5ad0d41513e98490351f97056c9b046a1a89e50eca2585170d424f442cb903f07fa0ffc26b803f0e4e039c735836b1ae616bc47d83011f96398c46188c115fa201c368890f13353f2e4f2899f13ee26c49c982b1075a3f2aa28c99b13c227a44fa85ff1bee33729c6d38d0d96510444d944d961a5132a27d4450d4216b481f83fd07fe00fc9178e6b00ea02042d78009008206dc9bc8f9f05cd51361df944c920b039447d8904a89b26545e28996a8971344a1a83a4a8931b244de5447932a0ecc4d354458b5a510e81f83fd08821342a20c99d076626baa1fc997076626a2350c6a126bf11a49af543d832e2622a1dc501171d2ed6296852f176950e60028106a86b13449c3942380b638e2350c34d0b5a1b1432d903f07fa0ffc3a98759007e010491786a10a5e14b40838ce1001200142c0c22b050e160435f5415875a269a59dd4250e1e2eec6b643d39676015a1a6c34d0b4a0f4c220941306994c8e13e827704b12f864d485f913552e865d08be1138a272c4e48e259812271a5f0cba11c4a2ee45f0531d86122602709c21b0be10d361a685a9263910162da83fc87af1bbc509434d9c2610141e9943924c211a41eb8441263a15942b89323043631d42f682a70b060d345a85323a6460f549b1c16128294c8e02e8059264614dc68e8054a63b0f4c1eb943924c2101426d85011c2611a42cb8e210436154463a85ed07aa160c35f82bb0572014a710d391124d384e2d19422880b10142d49439080a15c42b283d707920f4c93084692876168c202474d93122efc4ad440587a650e41eb8503079605dc1e492610a02122c234874d0882136c1d5859707fa10342028e210b5a50d498e81a103ee50f40728e1322a600140378fe318ca0c1c0b9936311294c7698e81b9057231b2a1ac24704a60acc0d682e306ce0ce498691369c430f249d08e210b5a16d498e4e138a5a19ac709531d8d761acc2cb833514a215fc0729319124e2a2ca13931d196d38861e583c90756165c2d6943d043638842f6866b000a01bc68b8fe318ca22541c180dd286950f698c93af124e4c744f486f113e94c769d3931d0d961bc444d8a2113b950ee153834d18d94e8615993a0a8730f4c9eed2bf171d2ec60ae8d16869b0d641a682588e9b12145d843d7879e1d341eb8565272a4f742348ac6a86f2ba43644ac78aca1b142d48a510cca2b1aa1ad0d122a5503635f8e5b056e014a9f6c0b3133d4ec64e7898b136243b44ae474d8e9a50340b093b08e9b0f5ca0681610aca1d3c3a693eca0ab015482a543399f650c64c2877913055076099813505cd50361e793dd281a5072a17c779132d50b605b8948a83b11a4a0a83d30a020f5c36285a50ed20f341428750a81b168c1eb53dd87ae0f4c95fc5a717212db65b68472a40b0c9c95f474b86e6268a1ebd40d07a60f5c25f93dd02c22e3c9308e210882165c1fe85ad0e96385c29b474b8a02058426d852d000a487c632887700161bd460543d7a81a0f4ca0f8b8f09161d2c2d685b10a02498423484db0b2e0f5c0ae8159283a014c04282b70b6a4fdc0599205132950767bd86450b6a160c72d80b3133a267c6a394118a3e3e5a1ebd41107ad4cae449889510ee225c00593971425388610c80070aaa3882902d3e31b491d2e1e9940d283e2e3c245840d0812508c2cb85b124c2140423484db07561da490282850e960f346c3815302b2037426c85e3265623f472d8052a6574cac4ce89af13ea26244ad836d21a14cae995898d1292266c4bb838321a14cae37a942b0e1e5074572932b130d50ae1bc837312f148167bd87510d661adc9029395098e0f346c39429810a014aa13cebb1c9226b2a12c99515de269aa11c5ad07a6507e22083fca81b0f4ca0684410a02136c1fe85b1283d50860c8855ea83f4f242cb85ad124d504e2d883fc976b319465b8a73800e00145394927a8262ed49d38926a83b1b2444d8ae50e1e26bc868895aa82b016c0ac8e3909b1504e4f089f5181627baa06cb8f07a538964e28bb913c12e864328a6515ae2284364847313952cbe158909a924f2c34572870b27810f4e5978ba107a638942b29395124e4ef41fb940d08d24ac45cd821b06b617b4a05c58316a1249e71285a7124e05841e98ba11c4a15949ca9407165e223a493cba11c4a0f4c49385a727f14e868d182e69c4b502c71293bd07a64e84a099407165e015c29b540da80e223aa05ce25277a4e845d0852d282947b637791eca74338949de846907a62e845978a6925622e6c268821b06a240fc39393a1147a224c02a805718ca0eac2cb86450b62)) (q (ReplayFast.packedGroup 6 0x432e003941684e3500c13881f7219607d2996ccdd2732265a865c5a70ae215942cb85a9004e51ac234948b26ca1adc9849361261a51f424884ad01b60c0419a90cb056a145c996548b933627a44b889f513ee27bc4d686471a563cec5fb546ba7924fe41fd89c1007e3e7c4de948b09aa3384a35548b8a2e1b24a44cac51cc5521e4cc87dd130952164cb87dd130542b68568984a80707d42d194029f5b3eb44cf5475933a13c44c8540384e2016c71c81f703ea51d423487b882af057c0ab5365a6ca4d2ca4194030d91520e28f89f6a8074f2444d889915ca2b0ca019479933e27e44d893ef23b54d969b2927906d64f24a3c8e631186230457e8ae50d92266c4f489f513de26b4a40c5f923b551e69e489f313ee27b44fc89b114a637720abc15709a951d602d8e390b4e0fec2cb8f9f28ea1ee2a35c9c1279251aaa3ac9c127921af4a35d3370d92280444c90cb15864d2ca01d4530c8e515a9cccc8d133109c60fa85a303ee07d42b885650b2e51d42d385a91c2e09c4234929127324fcc9fb88991586395475d80b3123225dc4cf898d28d60e0c1dc9182a5234a4493c5365a8f24fda138d3f9280617ac2f886450412062c9b2939704e22804365889b11322b2c561825f28ff0ee43994271933625c44f78271135951f60918ce0a8f7028c248547993fa432a24cc423093109ae211826aa8ef01bc90f8a4725a951d60fb836b03ea15c42b285971f3e0e8c2d385a91c2e0fec23492910d7e160c2f682090492010c053812705ca2e6c18085172196266c4b889f513de26b437a829511e1432e368889915862484a35899d219627e2a35ce551cc6267ca3589f2a5231adc15a82b7281a4a42a35c11313614a4602a93d284bf268c7ee89ae83ef07d42b2834d03ee1c9c12f908b25224d9c0938ce118d94d9e26984d70a5a38e2881c025066e07f212fc1f503ee1c7c3938565069a1ad4236946b04be440c9b390558eb24e3426a425f88d21ad40fa8565069a097c2d39054a8d707d41a6946aa8db31ec4a641f783ea0d340fb946b8a5e2074948544b8f5a03c2948c52f00b615c42b28e3909a21ad435e846908da1d6402985a70b0a0fec0c7804125214ff63628e6aa7ab0e0c4c653d39f9a001c90f8c6500de002c409811283ef422c0fa81f708d20d3498493d30d8a159435f8e6b01021da43a9852d0b5219c47e78cb7000e487c632806f064a002c409923ca7a7168c0fa5375866a036a0fbc1f5069a07dc912846d0d7a1ad42b885650b2e4dd429686a1000e3a34489537588da1ad43ac938d26ea13529a7c6bd1d1a4f0a0fbc1f703e941569fc940328d2001a350c52d20aa225a0fbc5650b4e1b149fc83fb0d7e135c01f8ce083eb1a840fb943b0e3e1d9c84581f4a59f4b3c0cd4581875a26aa114c86b023a2ee20fac1f7287607d4236846908020ffc2c080530d7a1ad435c86a1268601640208229081a102439383a5069a165c29784d50eb235cc0a78585031e064416c82df269e03949ea86c92552226c9eb82b127a54eee9dd896aa7ab266c4f089e9165f1bfc2fb8b2ea7a7369442086ff13b916060fa84690802010401f83a508da1ae40fb943b0b0217ac2f8946b245516060fb81f508d20e94a1d846d080200fc08384d50a2e1a842cb858103ee07d423483a5287611b4200803f020e135438f86b50d724d9e2968743263f0144489890283eb07dca1d86a10e3e1d9c0fb943b03ea1ee402d8e3921170d349125083a1061b2a039c073002d241e1d689a283eb07d40fb943b069a385c9fe9387244a14da2c0d3d127a64f541df899b132a265c835899885530ce447c41f583ea07dca1d86a1268507d60fb943b28961a841a6852d0d8a38e426b945505521c9c81a871f024e1024256874319c250e41fe85cb263e1afc0e480411ae608ac195828703ea4c02154c6c508020ffc483803f008216d43388ce10552244c2c04d0f978625520fbc6a103ee422c35c8469074a17ac32284690b2e19949b293971a1e266c4fa851f077e4d9a687d3970d92226c44c8b0d15861cc499587332696343ca20546b820e087c22984d4a8d317ac13f85f0a657286c4ca508b83ee4cac8454eaf8cda3abaa28c9cd13122f0c4ad544d8342063aa1ac177226d4d7e4cc8cfb13094d560808052a65716d470b855127fa40fc1fe94430bd648bc01f866902b650e2845c1f70d420d349fe935f09b6122c930908b244b50d440e508b8aa2165c912935526560adc47e85830bda0924845481d8d8a20729afc1f70d42172c20493fd07e60d342cb935f286a489470b85370aa21244a06809f014e160c72c8f7b008550d62a88e1716de14bc3a180610d8a17b413d8050a6bf07dc26986a10b9610249fe83f30b2e12449c3935f00ea014c2c186651cb648969cc93f30166226c6a3899527c648929fec5511c2e2e3c20083a5008217c43dc821f245507de35093fd03ed249e9d38926a7fb11a42cb8404a7674e9c9e486c911362c3457293850ab24eca9b5c67103921652735c759271a1342202d3a7266e51ac5d041f78d424f241a685971cd651a4202859728da50d498494670a2e056c204848907fa00fc67081f726d54d1e0d682e083ef4d1c2cb945103ee1b2444d944d27f907de7cf82e303ee0b9aa39c1c70b291016a398441080951cea368597286a2ed4a38c67128df) (ReplayFast.packedGroup 6 0x94c9a493b8a0d7502428b906a924f1b14735852d1b36154c0038671263d1a865e1840503ea0f5c2cb840107fe0e9402085b52392135c3dc84d1037a1a84493533f85724cfa493d343124d4cfe2a993a90396001a835c89510ee002c448906b11251a862cb86c50a5a4cfc35d86a0a67f366c2a993a90b0a4c7a5e1c40503ea0f5c2b285710b4616a42d38bc326120fe4081810501fa010c9bd935b0d7e161c9dc933f287b0e6439353b9842e063a99fd35b00ae502428b933ea6f7041463693378572223a5e1c5a70b5207d420285650b4615c41eb859707f64fe401f91c909ae1ee426880ad0d424d0c9ad86bf0186161c28b8597267e015c0c7933704122f0c19a92bca6b71adc15c90d2a67f4e442cb86bf0b0e4ea4a4988950016224475d86471a951a86636835505721c9c350440588d2101499ec5a526794a4644a888d10ee486c42c4d9b912a223443b800b2772224244ed43d12e51016234889d07fe16b46cd8405268548960cb8d78880b11a4200804107ae0ffc2da81bd0b5a0e9423686b50d7207d41a69225080a223443b8903251f002c42c8891113e473632290a09b37227423483d707fe16d42d683a508da07d42cb8d9b239a22f47b1c895111a21dc44b800b10b21b243048f63113549de1568f90a39b165c23489269bbb278c4b98adf1311366e44e83d708d2100402083ff0b6a06f42d683a508da07d41a68597244a10144538897267e002a687c2ad1115227623685a7111e377423485a727f2168c2b881f5069a22f4202889c97874e44364889b159621b4a288bc3138e343c4c14bc3a6f6366c7e08647139e2f0c4ae4d9b8bf2174a44ed39108d2165c99b86c911362b2c9b289c1113a191c4e48d3b1771227644e86c89a7734ec4e444058d7a1ad435c84051b3636e493b93a89bbb11b42d3888f03ea1c9c23485a727f2168c2b8834d117a4d0c6cdc6bd0d6a1ae49488369031e132c2c2875894ab0e0c6ee41c58d7a1ae40e246d993ce26a48e6896c8daf088c1b443d783ea0d3415983d70dae110424592612346366c9d046d787ae11a40fa82b314aa1b64947840909121b8c36b903f05ca1afc8e48183111d4a3e0fa83d708d229541598491013e16c49a2888e8db30acc2b2857107f21afc36c91a494ab07d45f583d708d20acc1a68a5508121224947903f07fa510c8e480410876525c9ad8055112e089c1b0836b1d394d6e23487b917d60acc2a986bf18da12b42c1853700ba4d6c0d18b88a6b74d6c2e554978f72385c5288536a91f0ee49eec9a70bfe26a2992c6451a954a3e2b8905587f24e8252ac1f517d60f5c234834d0b2e1244053809f20aa4a3c9928a5527a7165c4de86c911362c344df89b9178a26da992c3d708d21244053834d03ea2fac82a8597013e4a3ca218517207e1ee41fe922f264a225402a889700ae14dc9128a72a64b172c15985970aa6068c0e388bd18da063c4e0939106ae4dcc17083b9249a0c044d689a722ee26a2947c2b307e6468c021836119de085c10d82130206225444b805714e541562b883f90b52334c8d243d7a7ba0f5a0e2c007038a4ea21ebd28f07fe16c41eb491789e2271a202c1030a5e41521ebd28f07fe07d41a6891723922fac2d6840507ae22f42cb8927a722249a1ebc895114e21dc0058897112613c41eb4405a51e0ffc2d681f517d60d342cb922508094a3e2d2928ea5230d5c10e9055264a4f4a947c57103ea0d3448b91c917d63cac94882b3122e15942d3928f2722165c4e0948f0a2e4cdc364889b11322b2c5618b5704bd523e2d389c123920fec21d859709a2135408193370d92226c44c8acb1586097c9b2948f08aa19141dc8d52a91f15c42b2948ea523169c94853a9a752001aa49c89327524b52a47c6b5263e4d3c9fd53e78dde352a947c6c518da1da45b78a850eaa4a3c9f3866f27a714bc0035291917a223a48bc2b3086a0e948d1857106c233bc9d081050b1e086c10b933483eb07d4948891728761c9c9e98d7328254f4e0fa8917252250ec38f86dd0e4e42f421a948f08d2515481a52bfa57e4c0248bd29127a607d4a4785ab0b66524c2cb89170166521c4ca8961133a351c4bb898d07060ee45a4549581665214a43899512c225dc4c686472141524e2d8903f07fa00fc22081f70b6611a4a4884890dc64d1447c549188d25154248491793ca267c4fc89f312ea245c4c5548f83ea4a4499e547d88d251549848e3902af016c9b040bd82ae02f29e9c1f5069a1b042d285b1207e0ff41ff803f088211a40fb94550d7e12442bf93d2922f182448b53d38dba1d4a95fc18311f14a462d281f49a7713c44f84cb185ce0b8419780aa83ef1af426b87b919c107d60fa81f71962140495f4cb183ea169c4de93d303ea07dc2d38b910ae215942d484db0b2e51f42d485a309b6165c2348d3b0d92395444d8ae504e232c470b9290a7a70d340fa85970b464f4aa46c89b15ca26fca19898ea7a71b143b487550ea614bc2968671000a4f4a70fce1f15dd522e72a870e9a7726744fc8973135e1bec69d547d9d761b2c44d8ae527e651ae72a870f2856267c4bb8c771319500e387942b12ee2ebc4c65399a8564f544bb42718e1e1c2c6b685f913322bbc4d541f783ea168c0fb934303ea168c1384fed932e27ac4d4896d1fda255280dd01b131d4d964f58fdd138d))) (q (q (ReplayFast.packedGroup 6 0x116aa78c36306c203f4a7554ef8c2a0e146e954ed8dde148c50a8a3109ee0e1c38754eb8436010a8ffc8a50eee226c572838723fe1c3a8aaca4522a953a62108446a3df0e2c8f74f73946235447b98a14945f091c51754e789f609a438754e587020faaa71d12f093e3faaa70c197237d537e4368a94a9bb027c89754dba9b606cc5228e5ea9b7094c310854d035642f4210922aa9b3264469589a2a9af226c43685d11371533618094cd1d315356a6088c0a9a721c446254d189f613e45ec52cd86e64b32a67c49f140d533605082e8940f11a450354cb825213627ebd4bd24c23f5aa64c30912f534c62368d30a95711a405394aaa98f03ec26954c586f20abc1a254c3863e0ca44a354c190da1742a5fd0e5084d4f9e9f389f6a97b49845cd54bba96e26faa5cc427239152de27889b2a07314b481c54b5919e17b2a59c399148952c6081800699330aec64c54af97d606cc52254ada3460d8a5b1cb630e6552ae930849494e70acc0828a7314d1528602a90caa88b041453490af06c613649308135086e1452a09c46924c212548a1848ca6df07d42bd4355919e0d540da4fcd800a3f329a9c6bd06d1442e32c910a9b9b4e546e64e8b9d1606d299bc4230cae17aa8f6c48d092a02942564e2189fe4e826cdd0af24c13566129926099a301046ac4a7389b210dc8d1856599de0d9c13e8226897b094c1d4435584a60d920fac35508824dbc0fa43d799a229021a6c8b510c215644db41f586aa07d42b2943a83eb0d3425e83d7103a1b143ac938d0cde441c1aa856503ea11042cb8d1d171e11a426c810314e631922b2c34d097a0f5c40e86c50eb219bc1aa81f50b4e110468e8b9108d24cdc9a943d786aa1594280844107ae10022b2c1f506aa11041eb84bd069a165c2b2846909164984a058d9b098e40fc85794130b6a1aec8f64d9b8aca11a425e835508820f5c1a692610916502c26d84d9020a511471085510aa6366a710c5971c263882a22c56508d212f41eb94448b0f45645d94565a9560f5e25e8355069a165c2b285a9294211a493081f507ae161c263941323db086c8f6458786aa52842d381f508d2159493085a30ae212f426c8e13020a4d6c9a985872772223aa50c5a7294152ae5c78354a95326b41c18986a94f0efc7d65375804e4dd2a52c6bd098a42baa51d1a3056632c2a50cb9106a9527e4f6898318ee26a2a4ec7f119bd526e15d888ea8174e841598247281529ce5398fcca92b0dcc4cf541389b2526c85782bb266947b628092610be2131ca4d90af06ca0aec8f6851f11254dbe2d29412a64b259c4e389c5134642844be44bd897a0d5422094130b4a12f2899d49527d92db6124828694fb0e6453e44bd86aa130425e844109b60d342cb81f5232e2db4899943b148a14049a9949b0576229c5dc8894a2671104899936f080144ce260859724c2526c85782bb22664c92a4dc2b9042e0da2992c055176a39625b6c355069a07d41eb84bf09b6165c992949b0d760aec88d85f1112a0c2410d926116da229aa4dc4410982465c25e836926a6086c9308b8ea933114c339549785661afaa49c9c91576255a87cc6c521f15056a0a8994a8b725f40cb8966a853172c9b5c6c526d5502e8d18360a80f1cd43508c8d24994f9e1dc89aca7a72d5c4d35373832e25c2938c30f0626258a864c44b08a61aa2350cb57135110164c289c91a7632244ab435f855a426a1aac6a1080a07d41af927106aa502453f934486ab07d4938840506be3d9426b83550d424d1486453538aca1afa9a4c6c10ebe357a938c35f0d4210140fa834d269250245e182b924e14d267b287b921920ae46dc8361043a063400384531dd943267b291c921910d7e0fa86a1080a4d249a984d70d8615442f8835f0d7d4d4e2d8903ea69316943505325917a133436b4d498d7613346a44d99857236628f6c2bb06a6225444988971d7617b43779324a1170d5c2f846d785721b5a5e1c4d109a610d407e8042958f0ee44d446a183ea0d343508e1718ea2b1ca2d8bc30572088c003906b82060da25e1c6a1158e154420281f507ae0d342cb8bc321163d8c83585b507fe1a6c35f508b8aa21adc2c187271bd617ac1cd8435008541ae7b1929097871a848458ac703ea154420283d70b2e2f0c2da903f288647242f58517112a223444988970c8a0c249f34bc38d42422c56381f50aa210141eb834d0b2e172c2048bc30a2e47b435b858320d617b421a83a5099a086c021849102620d8a8f6c51726923d8e15d86be978729a47b14ac78d42154420281f5069a2b1c15c940b1d452b1e20286a103ea31d456385a32686101435081f518ea154456385a90b46385c1eb834d0b2e2f0c28b906b086a13349a986b706c60da41248043026247b40af9428a3db145ca038fe325aa31947e791ed00dd4d4e5a882bb269322540058893112e3aec74b93e6a0d747242f588951126225c3228ebb27cd2f0e0fa85a714d2223a350c40503ea0f5c2cb8bc30d4216b42d783ff207e0ff498491c9008206f494882b90aa641ac39386bf06ae4d4a835cbc30d4216b49e9492793d227744c1922512d91a865e1840503ea0f5c1a685970d424c240818105124e41ac9a485b52886145c9a1939113824dcca28c3b913414ea62a98ccaa6f7114c2ca53498aa60ae498480fd0b960fcc021821706c2) (ReplayFast.packedGroup 6 0x4df2b20c95d13160fb44d8563f8d5a386c231563d934625f44a7963b9ffe2c045df560b939e26c44c589f9133e582c4ae5639887215d28d0c1ab234158de2208574ac6b33ecb19cb2717912b86045830715c140269fc9008ac2b0c0cb0a5631ac2e0c344a3562f812e0b8ab16c1ab154151a6a34842b0be158ae19886e6a003268c4e7897d129e0ecc8008f3b164923b619788ecac53408c2a45627a1f61d62b12c13702a605e2b11c33111d9587e48389a3129e0c34b0f562182b23712b0fc9a3129e58767f3961b960230dab0cc32f0dd530de158830d186d585e181830712953dc64fc934d1ee158563ef823aa06740cc11d4c29856221043fd8c28ac1326c4b04898aa9c7584417182e51f3e538ab09c2530085584603a81250155583e19886eaac1b0aac53782e2ac170abc4a1560992862572acfc445087a1ab28a2c96f133226144d5959f062e0abc8a25607932a25844bb898d2142265ab02c9810bee260ab01c98112be36244bc537da6fa2722b00c6e901b6129aaffc46d2b7e1362afec505148a42f412a8720abf73ebcaea90bcabf3028457655f7934e26544c089e5138a254c1d983ecabeb263c28f8f70abe726544c087dd13c957be12a92452bde0b8294ed29d148157c63b08f8f148a4a528fbd1f70e4557be03b80aa9197232c8a755ed933225bc69d8985135657ae0cb8317155957a61828908abcf26744e689f912b626bc4c4944107d957962228642a28b27248a28956abc7153c29a55e180a6015c02a956ca6574cac4f253df800e4f7a680c2b51a013e5e28f94b71f2d577e126824f05cd1a06340870aabbb28444e454f9800a53e26eac9df13ba4db46ea8c42920b029419784a11209576e0be8018abb32c345728c80abaf0efc4c855d58c6a141438f55d3860a261a91ac4d1246a1362ae8c2af22b63cbaae7ca45098618a4a2e5355a6aa134aae6ca8f10f9572e2788dc090170ac437a837323b60eb440555c98c6e06a42bd55c7948a1c5cae2c1b30af5570e37f85d0ab83260c5f889a89f6b0a547da55bf88a2109aaded12f29562bb4addcaf10e4d56e657687270af6094c1d055b794c62552adac17312a956ce2809562ab63136c5d055af861e26a2ad6c98d188e2522ad5cd850e4d43ee02d90fa9f6b547c7da83eeab53397c26994e384a609760938042828733140a14211a9c6548a09dc3e907d6097409d8210ab4f53ccad2c4210bd5568e35c8a45098623a2ad0c3ad00dd407e1578bf106da547c0c883450512407a991d3230799567e4d5836d130956764f3896d214a26a26aac07b1aaa136421b84d2aafb1534abe54338a0649847dc8f67048e17b2a17d433285e4d7aacdc42311d1566651f8249074d565e49689df132a044c4d3559582a605740715593a84a1c2c3878d470c120dcc4d54a5d88422972ac8c9992b1f476c4d5558d933a562e158888aa5d71bd497555898de21c2aac3c3cb00a6540e2369502ab0b18bc31d80fd2979560e21b84d89b8b134c6e284d89eaf0c947ab8f751f29531637a94c4ab032e6c897815926c155fe2a693952afb17b4215857aa9970aec6cd533788464cdca658a1caa8b108caa24fc58dfe3f12ab0c75d0caa186cab08750a66f37b499b557b89b6135a11ac3730dea2b9440391db068a17d411a5579855a4c1a6cdc4c11b3555de4d48383124d55d648b89eaaae7269c6238952aae326bc623895aaadf016c02e8661079a1d5a394d56d02b21ca2ab6d4390e5155ae6e58840aad3269c8ed8994aacf4f2459d947526da245c2ff91db2486268aab2c9a9188e2552a15c3c91d460152008d42b00214e1e9c395629f9f001490f8fe31f9e21dc1bc8796aac711a426993610929543e44d8ae52a1d5586ab08a451821558601e86550d6648e41248bdea95700f4a55555f8d6e02849e5555da976543aa0cc52f2831556e1e5939d000a229aa87d50f137d47ae3a391eb09b1556628084690e461c7c1cb90bd088610e4a2a912eaaaf287c283955594861c8aaa9c4912a463fac9845551843632627b8c6fb1ee1553e24f848caa9b0eec8114bed88d22fb2aa5ca1f0e4d380e07e8e0320ed552639393cb2a8f028450f51dfa3be462aaa2c8e92561550e9229260aa830c245fd553f8446063aa9ec60f2a7713d46165539825604b417155379292252c577895aaa6b127c8d855338c3a5432a98c7230d321c9a9dcc2b9277154be15c8366aa5b09cc354552b84fa0d8a643c4d1190e1352a94c21306c1549e2808b9916861c7c58588b1024e4c24897520ba416226aa92c0090155548e234848caa430e6410d8e130d760d9aa8fc36d06360fa2a8ec06900ca1522a8dc977148e25e2a8cc4f50c2630b2a83c61f2a0d545e1c981ad05660b821bdc61506f6374aa8acae5177626e2a89c057084d248e385892328e954466e5888a8343068410c8258aa1f263c57789a0aa1b108445e550b884204cc021544589e2229a80ac2bb288a40540025509a0ee10842f85077856641dc021550787260a8410d81ad04b1541685e8722aa030c8c62f4827904e5402751c55505723a8aa81c2bb2889304e0178a311052285422d8c12aa03285422d816b0a894ac693092b0a9ff00740f254fd8566468ca7854fb80ca019c1f754f9800e21daa7bc0051f9d53d62308446a62b53c46f59314a9e742f43934825904a)) (q (ReplayFast.packedGroup 6 0x4d4eb96935309a55ca6b94898aae630ab44bd572f84ee1aaab96ca69043a0152b95c06f18ca596c96a915323ca3f8aa4dc6bf1996526ab94cae112b95c9eb9085750872010ab92c6ef16c530061568c00ae4705041f557218af209542ba56df855a0c0cb6f571f8206540c36b8052ae3b0cc471b571bac220b9ab8cc9f30c122792b8bc03f007a190ab8ac93114655c4e4968a32ae23111431f4cc3860e330ab87c4450ae95c1627897049997153c665552baa560d9ab86c6ad0d4609e4151570b8bfe260ab84c70f1ba655d42ff936cae0f0a7c1025705a93e490cb8289a69ff70ae47fd570192a65c044c05705985a31dca4f85ff13015826b04898aae0713c44d75701855a250ab7fc69704095bf620c841708761192b7dcc5f128d5be64d1830d129d5bde01992c2ac130ab4b0456f593d626244d789f1214225ca992d3251391471e2fa8719238d5bce2fb8d88ade30c0c185895eaddf1c9c2239282addb58144c24bfb86062feab75c507148a2bb46ff56e984a606f2b73c25503795b9613c8204adc7095c1d456e184a63732aabd5572965384eb598e12997f32fc39956dfa05a1c3ab6eca2f06c138ce7198a2eadb72b2c76756d9855a3b0a895c2ad18f620e441f8b0f0f5644aab6bc51f0e6a292423b56d588464f6426b56d383624d62b68c6c10ebe358ab67c5ff1f255b3600988de8db326a4ada86d8abbb27c44f386f12bb95afe4f196bf13b957f615983970eb61c843918d85148a57f41258c9919615b2e0048507148a069c65856c9934627144e489cf138e3ccc4b355338566155411196c92622195c003810306ce54cc8d156a78e621bbcb5356c98cb2088498856c7936205cc4ae56a7ad4e26baaa8ca2f036e094c64c4e0385660e5c70195511bd60154b62c05307a9380e5228beb0c4e380ab61c62d1b1d5b0601f96c0a94715dc2bc844329465b0601e863ead7f1bc450856bd89e21dd2b5dc03d03662a8ab5cc5bf065a493ab5bc2b32346469417181b30142010a83bc62320ed52be2a68621295e5ad62bd81f50aed5ace263836496bb136c1f483ef06d614fc5ae8726ad630dfc81151eb8be64f648f556afa15e089ab56c9f912ba0e0c27889430d5e1c3ab55c3831da95aa61da828f07dd246e1c1891b0aed5a9e4fc934d24415a963bd8bd9003a064c0f252c9a5920332b51c5b720195a8629783cb0ea95a7e15687dead3b0ef4aa6569b9f5e575494148438042210ab4cc16b0a8d5a5e2518c52994b329483e849aa5d305c49744e7b905e1e9c3f88e7a9f7f31fc7df83ab0a2e3bd2b4ac28f0d0552ce38f94b30e4150aea1582bb020a4572b49c52f2b0d5a461e483cb00dd5a3e251960f8b92583aaadc3c92ab55a361568874abcb3344af2568b8ec24634282850725062c2c39056898e6a1cc41d586451d45585637782ad077258526cec5c31b395a1e4179340ad0b4e444e789f91cda13c4b41c2ad1b815a0602c810309a6136421b8e290a2a0d9c0999015084e59fe1118052acfb1bd437d89f89dcf1bec1588ee6acf705cc1868c37184a1d22757c4bf148a1c5c75756798eba3e3c52291f7a3ee3042806c54d201959de2788e1eaceb59c44aa4dc9865a3722b39c9532ce331ec65a8c36acdf13c486f566d856259ae7d08c7aacd31bd456a4bad934e2eb44a95667996a2efab32c6211e1610ac2f64d698d5635a4352566386da2aea7e4c99727922674a3a85f91f921c2ab30cfbf22a5597e5e4895cacb70014b2d565d8ebe198c3a94fbf95763efc6444d978662365ab2dc007114d58ae3b085c52c55571e2e184a31ae156f621f8464aa43408c2a35355912a11b49aa47838c9a1e0aa03c469280d46664979198a9871bec6145435804250d2963c33b258d442618b91089e6717dc799410b8012042a8c9c325232546f637c91bc95c30ab45705467ab8e56f29adc2bb26b5513e280944ea8af18a4a904eb9a60a3ae273dc3191cf53dcea7d8f7298273b44609512b860e44aa624ced118910d365c6834ca5774d8495d4fb5a9863ed2a03d4670919466637a91989c07380c02152cd8e56501a80ac105202949ce3959456a2ff019c8bf4f338dee3cca465c303119539f637a92cc84e339f41384b3b9cfa2cea085d273021548f6187923ca327166c8c942118a0208429adc6bb26b529563788a548acb0acc2b2544fa89e548a9bbc55326ed49fe111927e87c70acc1f14a3b8bc228ea92bc04124ad45ae279916aa1530acc8544b45857e2d12a19c54d28654cde2969336ab8f571cafd556f8eba55baa66d4cd1d75502e020940aa8fb122ca3e4d0d8de23432916c0072459596626e878080db1b140364bcb855e2f2a61ac2ad1869356e18d8d5aa85719b4a154b3f8dea2cfa94bc2b5252d459e3629166a4db11ac93650958a964252929c44524a544a62a79128809f11ac027522f88d248ba883c6c5220d3a1e2aa8e86a94f0ceca5355c98a9e5722a91c5012a454ebe15f93aea69f1ae49a749378a9624da9cbc72b272d4b5e3a792d6a2370acc88d403184ae00c211bc237047e2ffc29e868aa2a30ec40b59150acaf019403383f09e17188478556558a42594e0b58542aca321d4a01564f8a9a1884a6d8576ac9b1ae45504df58e3237d485e564b92ae4d2c63d5649934630dc4a75647ac8a1c9c09383a0ac8b10e431e56438766) (q (ReplayFast.packedGroup 6 0x152c4684f978d864d4a70bc2b3152d384e4f189f112e649dc4c44db993d655d4a084a7f9376310c4dc43ff94d21ae42a985512eae53a42d9974e869b1b0cbac41c594fe071435d855300ae0414a818a69215e29120e2ca7f038a1b0c1a685b10b1611341ff8db92a06015c4568b8f247d36e61ff8a7f0d8601741a685b10b2229149fd94a5115a1afc15d80569a1758c4b5943ff94fe1b0c1a685b10b16113433386450b2206fc0e28a6900ae36e4456836b247e100422183ff17d6342c4e789f313da4ce44fc4d0b9a16384c4d189af267226aa709d3a707725d0c6e1c51f2e6d342e4f59575158e484a1ffcdc307fe27ccb9889b087ff0ffc68586f71c260ab44c28979187a257a709d09b10823a943fd96f12219342e685898287ff34241ff4dc3adda370c4f9971f1361370eb7682ad07fe342c37b85f7108226ac46091b49a1726a44f38ac712da131614a88ca87ff269c28f89dd2de21bdc660434d94fe07141a683ff1a1627044df8dd5038a342c1ff89bf2a061b0c9ad80570d7e13141b1836906d608240c28eed0c8a34344dc4d0b87fe1b0cba543ff9c2e384caf2434d94fe07145348d0b00ae0ffc1a689c1137e4e44456973906d65c244578ac30a3e4b321a6c1c514fe342c5348057138226fc9d39391115a370c7e0834d264d370e9d38f97137d3426156898087ff29a453f8057038a22b41ff83972e710ffe53f805b14d2342c9ad805701865d6c4568027038a0ffcbae86450b0a114422684d52dde03f46e185f502ee342439186dd01ba26e4b9586af238e21bc436883b10fe592c15696029a130e641ab8d08aebb29fc02d8a691a16015c061975b115a009c77681bf1b720dac941839b083a05dc0568455087e1c7c36e80dd1372422ca498e4913824d3e323934eaeb729a453f8057115a009c0e283ff1a16016c36185912c9a162c0df8db909aa191422680c3072e0e6c4d096ef1b8605dc38c960106024d3c4f9973193165c7e4f68975214227929a7c9a107724f8496ed731197d342e53486671d46015a53fc1c514fe540c96e86b90aa62346a748cfd1a16005446852dd94fe1b0c9a785b126a6540cb8f92dca69f29fc9a795032eb61b0c9ad90d30d7e5d542628a830ce55d6ea8186c32e3e4bf29a7ca7f0d865d6c9a785b126a716442c582830ce54d3e2338a7f038a5d6c31c95030d864d6c86983ff0d7e5d5433993532e5a4d3c07e84cf06c2111cb09575baa061b0cb8f9759a5fa16c496ed2dd263d4bf698f8669219529fe0e292fd14fe1544bab85052876119468e923f29d15d5e2a885530d7229a4268940929d25d36681923e94ff1b0cba68a7eaea7191c4e356b3877232fa53fd2fd038a1b0c5348a7f2ea616c4b5986bd21a641ac339972d269e0d841cc91af037941ae2c681cb030a41ac93257538d8629fc53492fd038a119cba986bd07fe434cbaa867326a65cb49a784cf2dde46bcb7357558d863bb498f818520d55d4e36196b2aea3191c4dd572b934226e44e086f721cd4bf60e285b325fa5cac35c85530aa25d3c282943b08ca347400a8414ae9f29a42689409002a340c20a572b8d865cacba6ca45294a1afc9ad8e138a0a4a0c5228507143e086c709572b8d8629a453f88ad21a5524e4d189b112f2252c28f8abaa1174d2ca49898494ff29fc35e93150c4e1084393908b09a929fe35f915514fe5c3e3148726a5fb4bf42a894e91a3a141453454e98aa6223a97ec5b30d864bf452294a50d7e0ae4a51c2bb2e914bf65349128a3771644625858aa25316cc36188ad2e9107162d2854b0d8607143b295030dce44a402e85912c9a46ec7c380570b1622b40be866729460cca8ddc5a50d861b9c79684a725fa0cbc6cb8e29237544a62d286c3038a1d9437395030a965d347c3912906665caca7e94e907ea5c3ab95c5a50a961b0ca5181ab21a553a6a7e83f50c462e5ca745129838a1d9436195032e9a3e1c2d2854b1b9244a46688e292e565c442bb81a521a55caea81971f1b320154b9551298b4a152c36191292c72040cb9581c90b2144a6a81971f2e5644a402a574d8b4a1b0c9edc54b2e9a2a820e2c5a50a961b0c0e2805d0b225934ba78b4b089a4f6c9fd923f14d20fd402b92831b714f6e2a596eb038e4f6aba7c05d20124fec97e564d88a2162a9fdc505250646ea97eca6909a2576cb2650098a964bf4b7593d914d2134c26880fd08464cd4b9341c58b4a152c3619009038a5d3ca5793faae9f16942a586c32aae5d2e52294a52d674d6c35f5557ac7203f457685752e961c9a9fdd5570c423c2cba7871b119e5acc2f841c58a965bacba79639020603f49fd8aed038a15d46659408ae9f188472f85752e970fd494150098b4a152c361974b2ea25d3ca579008aea316942a58505148a0fecb90574f8a9629a4b1c80fd15da15dcba6d5db0b2158e626a8c6f086a58e2804c6211e1640242ba574b8b4a152c36192fd2dd629a4ba4c0190b215d1e44088b5188a1de44b6572fa2be5cbc1ea574584963262ba1c9f913c627c44d789731e6627aab9ad7352a55071602c805d278606940e257418a9e0152b9fcc7b129544a615c91291d455cf6b6096e2ae77015459ac2bb166938368d1835100623832b9cc2b319de0d8407e8105145e32c2b9bc6ef0e6a2d846e9573599320ae402a52138dde484ab99c2550375) (ReplayFast.packedGroup 6 0x220c45a89b9188a32044b94f6384fe1b0c7b185ab0ebe4d2481c90158cb649927b1c27f0d863d8c29692dd0b6616942d8975f202a0aec08280052aa254ac1e4942b21f20dac59a875b0dbe0824a5c82e5010e26cc9d396bf137e59844dc575f800e52863388912a02b09fc7b192dd0b6252825d6cbad1c7a405453288b724852eb66ef88b510c21fc480a8bad1301405680a975d92ca065c4bd52dd84fe3d8c29686c320d64b74002867107925d6e59a827b0a215a5e1979050acc31bc460b88b710e2175a835c5530572001c9ce867120d54b7636192dd2bfb152cba452dd84fe3d8c96e94a18a5a528296ec27f1ec614b428b80552cb6499400a86650e86314c96e84a32bfa598444652ddacb601bc63296bd002a5a5c8a94f6384fe1b0cbac92dd1ec616cc2d285b1004e5d6c2a982b9000e19bc59088d1144a1d6436e86df0756030c9c594bb01c635bc0be8eeca97754e40bb538ba74e009c9bf89bf137626e4a5d938aaeb716c496e827f2eb2015c86552dd84fe5d64004846d020a29a400284d90cde108c20e8a2525b95d661e491069ec73d8c00386c30aa609fc337858aad9f4eec1f4538b8de21c2c45d89a112ca4e2c4a64f638d865d2435c85510a96005402b888f2e9e2e3c20a843d08c909fe0e28f630aa6154413f810302c25d4ab45c0310d4d09fe13f968b1ec615442a986bb038a145cb6781052eb152e67138e2929715b3e2a5855307c2224c4538877113e225c27896ce84ff09fc2d88f6329d204142a885530d760714bacd3b52e615d5e3fe8bfaa9a7534c2ec57559502472213fcf630aa2154c35d81c504fe017402b81052e630f54b57427f84fe0134b98851084ff09fc932973b8a22015413d8b3484ff526413f973aaea7016402982bb2d5d5d2e5ca800699d71bbc6758730a7f728bc1b3537b839a4dea7b1c1c50d863d8c2d591e72e960ae45ca8007020605849fd539b93122abc4d75277a376479e229858a9ec7071436191e71ec65d2c15c934509964e6c02c81610dae49daba5c6c31ec6479c029853703894e6e3618007043a4e6c1b4574384f609fc7765739a9461afab57d6af06d15cae13d827f0b19479e0e286c300ba4dec229858b0b66479c46e86bea3cf017402d86bd27b2132c8f3572993025c7e5df8952adeb262c5df895caddf069c2c756e7adea278ab64d75313915a064d38ea50ab1597eb2f89ce975b27146848baca823086c30f85eca4ef19ccbaa5015a37e26e264ccc9913f13d167a289ba9a3b3e2c4f24c99935e0ee4ba14713995615da1a6c03118e907161a685ab2d16071435c85530aa250440828a6905221364668805d083a3262148c1051a3a29a20e2c34d0b561b0cb7796810d860d342d590152d1607141d591bb020649dc15f9391057216ac19d86c30b1622b42c8864502fa06141b3836b23460e542148aa30522273c4fc8e6d09e21c4a148d3910e66230446388c915ca215c3bb9709269a27344b989af22720c2c1f4828b05223dca93bd015069a5a2c15c86c30b5646ec08196812d0a49dc1b356859c5231bc713c03f1c4d5a061a695838b561b0c7ae5015869a16ac361934f2dde0d34b4586c30b5646ec80a82bb00a54bf6b42898aa5bb334464cc515044e04d464c4a7f958629fa468c42311a149fe15c93449c1b191c91b48d18cce2a7a1ffc21706cd0d360e2834d06b3017402d83d4869b0d641a686b90aa223441ff81051a3b560c68e434d86b24b742d285b1038a0d3415c800907561b0c7069731274e27044df931f1dda040c0c2836706d6370a706d2dd0b6216942d9834d057200241ac81c50d86088cb4092fd02060d9c93f8585031e094c0de8e0d2a115a0615c8e17202a001c99f96e718e94b760e2834d05720d6436191bb202a4b749a94f4d93623d344ba52dd8d8646ec08182b90756088c1b392dd271200c42f852dd86d61d9436186e70602340c21091a32d0249fc1d286450d86164445681bf247e5c7c96e86ef1aea25cc4d784c513115a0636186e700124f6c7c3909b915a0cca80ace172d010d36361909b069a405423690d2a02b426c1a686c3202a04148695015a13637141a6d01508da014c1a650158b621b0c80a8103020a4bf280ac5b10b4a0d640e286c309b2134c21b95e50a2a4e54099901500a64bf284dc3590d86426c8dd534f88da5d2284dc10300a611b470b86c309a6136471484370a2a5d2409982bb211754ac80a4359a11616c41ac855107fe53a42828d1ca1170d642a585510aa60ffc2828b8f08ca347400a841529d10d660e283ab0d863d8c1ac82b9268a426cb98972b0b6616942d88027263e3bb4081815d02a606fc0c283672d920dac1cd8397250602b428284d515021b7406e89b92926422c724934f2e515cc61428672ae571b0c0e2835905724d1484d9352ae3f27cc4d8898b098a25d291bc6f7246d5b1632386f70bee48de2e894d31aa5426e15c92372b9e088c393836701fa287a1acc6c31ec60d649e196c486b31b0c7b186bf06b6134c28390d306b248e4029915e9ec711b47b141c5838a5a2ca8185ab0d86504484d96ef8cba162ab59cb59134550462a9854b07c2224c4538019112e21dc278851f0a221914750509b8b561b0c84d82b9172a001c08193fb86d249de0c28590a38f02fc0bd8162a1375a2ca8185ab0d865d22468c6b90aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc19686e525ca1d0cbc28004a07340b468886c108d2128437086e32bba3d84bc886712072136c24a80872f2614bcac08ef4af2701bc8a9967b243d5e463a887530a5e5e3e1e696918502144281cd79b137d40b6360902d0ebe40e42d5865b2d4234fa816c46924fe344418086c12d225e3ca91848d09264e9c26d80872f22281c04c89bf205a2682bc8c4692d225e3c2468493010e136ca9193a71a220c04bc9832d137e5e444d0579982e20faabc9d27f0666027c447578faeb2344436086e12bba5a84865569188d249fc68883010d825e3ca91848d09264e9c26d80872f26281c19880992f324a3cb488896a51f1d4c43b928f111947368e68858ad2314b4b48902da05a2232bccc4c109b64e9c297852d1a220c0436086df0e8e1d0c6cd92650d760aacb95836506d65e6438a89beaf3322d43f882c512f55e4e234848d0982498424986c12f2616cc19686e525ca1d1ca65579386660b441c9952b2f2d5e3e297852d0d821b843718d3f0ce25e5a69fcd3f24c9458e15993a10726091c1b34d118d8211a468891630a96169420986bf090a4c24040974925bb061c2c851639a223bfc3608469207e5e3c250848509124c243dc80e722c6134429697930dce3d8496e57939dfe0094bc986c12ebe145c3ad86dd274e46ec4df86bb11f24cec405898ea2c711a46888eff2f1e121493f916328115e3e36086e90dd61d6c96e516388d249fc81f848523925e62688ceff0d8211a48b18d110a961694b9085750dce49843ad84950c7e10e4a2a4d11a2c61b04234978f1a2216cc373875b137e5e6c26d8495010e26844a6967b131d5e6e59d88bb0eee5e6c4d0579d82e6254abcdc94d1a5e263a9e3d6210eb1344677f8d112f1e458c36084692f361254ac080870eaa1d643ad864527924e9cb1d93c7135e2674b3d895aa78f26847249763278e265cb3d8954a78f537c8d587a510e24f1cad6579ba2c63bfcbc784db0a024c8aae6cc452b9a46aabb9c3ad2c37586c94c56278cde589a77fc6c10ebe3bfa688d78f004a14b4297979322c611a46889523091a136c991d3232c7727c4bb989aaa64726fc4d08b3b11761ddc4b28bf7131d3446bc780250a5a14bcbc986c12ebe458cbcd86c10a5a14bcbaf851708d206e4bcc80052f3a3d8487c83a3274e18e41d593232c76498424a80871a2226344a58979060e2f2abcec67108d21d6c36e83a3274e18e4288827b04ea09649308495010e4cec688cd112ee627c299dc98d135e252c8e080109a234e9c72489bf137234440088a5512ed458e360846924fe458c2a585a508261afc70b97210dce128415d8f531fae1d7c3a1802525ee015c29781c92ded458ebc7933b004a14b4297979308d249fc8b1979b91f65e628b1ce790a5e14b436084692f360aec0828005010a54ac33883c9013a1d4c8579162af3711a493f979980aa5e5e297852d21955e4e36085b30dce1d7c3a196f72f0b0724288533ba6765d1e32d8a8ca6775e3c012933b2f0a11a493f974711f6223aba3c46924fe3f5cbc9803d0eb61b74ac380a92e8e136c897578f88d21284bc790eb1c6214bc01390cf23655d1e3ad803d2eb21b04ba383cb0e8a5e5602b9264ae8f4e9cbac87590c8a19bcb7394e900de5d1c0055793aeb21b0423495dd2d423bd43a8939d052253e403794f71fc6191444890a100155e16bac86c10b661b9c3ad875f2586071c00c958788d20aec0829587018229a42438084aa070f2ca74c103238d4ceebc78469205243ac99d8e1711f653a299dc4690926021c24684db2a464e9c972950307564cecbc289f0a6775e4c4d7897313d6278c4ad898925324cec839579393423924bc8c97b205b0ab41c1902caf1f1b0423484a1140e40a48759523091a124c9d3802709b6021cbc895950eb21914b73978f2f0b5e144d5578f93425d1e5c6974710c25e3c43f8ae519ae50c2bc8d77d23655e3e5c689b90d06580c9dd907312c95e2e18b978aaf1b26bc4b989e3133a262414a819706da0abc956578b9796335c4ca8f5512c15e2618b89449faf11a47eb5787a6125372bc2c9e7130a1bc4bc1c3832dbd5c76250971ca05b40b466b578188460f4abbfc00500295df60bb812b025e124259fc38325be531459f817102755b962cd8c0aab43568490f4c4badee312cb7255438132124a503c4a108d246c4052832f2a8612841978a0703ea1baa8e0cae523815dee4ce9779875a58eabbbd031186d5dd624e8af8aee7255c4cc9425ac3634ba9afd42526be1824bb6563b933a26bc4ad963b13115dc6bb8898d179625e2bb8d76d1a23372c45a88bb0fe21ddc6888d32aedf40fcbb585eeaedb004466b8976aed740fc2b385f2aa2f0cb4a8b576985f22c0496f576794c62c047f35765879a1d3cb10576392a659ec4ca57618ace07d2b5fd0b52a455a1623485012ab21c8c85a91130929598624e85c90dc94d9e2349367225d57762968b20956f16f455b52dd8c7207d280ac5ab202948de15b8a96a30f19a48c34f6393523e2491b4d0d8cd217ca339c01900aa5d2428885510ce53206758899890631b0c13f8f6300b614bc1e581032d421d6440e875b0ebe1914a8196930aa60ae41b1836906d65a14104817f030a0e548e39697065e44a41728591010e165c2d28831138e273468689c490634e9caee89a12d7e11e4418882f14ca) (ReplayFast.packedGroup 6 0xb4434f854b2ec2501c02a889da0be44ba34fc6710d8a14b429784690d7e1a7c98f488d933a4f944d7469f80ee02049b342138d8a084c2a8866528560d44aa2881d079601421a8c6c50a5a14bc02842138d8a0b4423482130b2e34fc32d85a30b5e2de4bac80d914b61d441e5888d09b6498427f92410aa60d442639513113a1a7c4de489d813e458a34fc6c911362b9434f89bf1c7a55dc5dd89828d3f249c00789e3131222746bc43518d3e168c2cb84d908aa04141a8835d29f231947e683e1256617fc90b52419a7e196c3628b7904265d642d784690b2a4ddc0e6488d8d3207d42d185af08d213442698a6923da03f41a8835d25b2154c92c83e1248221dc44b888d113e17fc88452d980a2240c20e92d90086576c9594b79842634fc2d185970d8a0b44296852f2ebe4ccc26d8501293632dc00294f918ca22445bc8bbaa9370f24a658054a6671b14297852d2ebe084c69f85af0b46196c168846924f64ccc65b800500a253e4a7b8c6511225d842ff8adf23da2232999d27b05a211a46af80550d320aec08291c903ea54ac21391ed1c4d34fe36284691a7e152ca4d4d3f85a234fc362846926661404545866f05223714081975f111d4cce1688d3f2eb2084c2cb86c508d213442698a6902064ccc54586450cde5d7c6fd8890a6671b145eb8c6d0aa615fca89875908724cca69fc52d0a5e432c3628d3f0a9611a435f82bb2e8714bc29693a9aebe015269fc2131a7e4c8e7af81f49a7f14bc29690cb05a21b14297852d2ebe11a41e490f9176a0154082936720be12325dac5010ed1084e36284690426473481f94430a5a14bc5da974b0cb649941fe8055020a48ba5dac2130d8a0b44296852f1eca41ac8dd854b0ace4c8c8e48055001621dc44a92650b321d0c38f8bb484271b1423482132eb234fc32d8759079649949d4973989a229a4b4053a9a4ca11a493093a92ded55de5dd9576adef015c08284d9089214440e682a10d4e095cba24d3f8d8a5a2c69f4dfba9f23f346328a951bf61b22b40c6c52d015a2e23491cd8a96332cb9c4d3f84265d6436282d108d234fc280952309a644c42688a6923da12b408180d701aa4734b40d64d0aa6015a8e6c6c520d64994a7c806f1fc65bdc44891cd001534fe234821305a21b14545866f052234fca6fc1031b8934fe362906b111d1d3e23482d10d8a2a2c33782910c8a5d643b496a120d63f34a7c8c6500de31f444894df1135084e36282d10a5a14bc835928f0e9e196c69f92650e8e084cb0dc469225e1234256809900a950be4f489e10bfe27d29afc59d12c9084e93084ff0982084c14e84632d160d92947c6c50a9640e242cc1c925ed1d3e168874f2a4644c425680d710b11d3e168852f0a5a1b142348769251e34fc15991ed0e9e366a947c6c50a5a14bc83587691a7e19c403780051d3b31947f183831d39216616884ad08d2216428091ed0a021b14296852f20d611a424a809901aa4d7c69f874f18964a3a9afc74300aa499296ec9bd15be25ea688c86115fa156c9b48197130d2166362852d0a5e41ac3b493a71a7e19143388cb700de0014a7c977f2dee002c8c9885885a31b0416885b1218e344259fd35f115e22ec40287771a660e0c7158b3f1291344668886c1285e589ca1782d108d21b042d892a31b8a4b7408080050ce2441cb07c04d0a21528e4b9899d2c36256a96ec49d08d216c4ba1855325ba4d12a17c2d108d2127436085b10dca1d6c9518d110a5a14bc3a19265285e01542a99345030e1632a17c49d08d216c447b92ed274e528ca3e84910982127424884db25da4e9c2d888f7060246ec35d8085016239e4b4b960f285e27c44d7899d075a5e32a17d42f116a21843fe96811b960be41d6941527c61582a51c301093a11a4246849309b613fc04384650836465406997712ef626ba688c6c105a212742d892a311ee11a493f8d1129465d64bb5805b0cde4b842c581cd0d765d3c02b960f03e20414060841709160212bb5c46905225d0e00a96fca9473444234927f0d820b4424e85b10dca14b429787470e86499402a82bb020a366c91ad309091942d6b78978c9a6b48d42138dc5007e34d2168c6c108d20b442a88665294214b429790b500a25d0c6f9976b0bd9528633285510d822074030858b26ee0a0489d50b585a211a452886650aa21b04296852f0ac65d7c028849500ee0152688c46914a219942a886c11ff60aec48142d18d8211a4168854b0b4a1afc68890392c4e37148dd80810b22016489488dca07314b429791baa05b01dc15e4d118d8211a4473c54b0d7e169493f94a285a31b04473903905a211a4a218d1105a242d4473903f0d8214b4297932307fa4c24a48803f0dc250e4338979091cf40b447382d108d2510c68882d1216a40b4234927f207e4c8c8e494a0a16b1b7c0fa90b50c71528636086e50e860064288532389fe0ff2816cd110d821b8437195dd2d4234fc33890ca85a31b0481682d120731d7c2d5865b2f210b468168d110d8211a481c9523091a124c9d3863909b6498404382d1140e0cc404c83a3171a4c8c9a2818b03020964a5082a6a6470af435f9241113e225cbc5888c85a311a481c848d09fe124c718902d1a221b04991962705a23fac6e242d188d20b4404f93452bc14c8e2349039091a136ca91902d1a221b04296852f2646)) (q (ReplayFast.packedGroup 6 0x1404aac871f0e4655dc12b863c843b14bc296821d09b614045da80052ef52ed65ea821d0a02130426d8469176a4f248bd82b7013e021473c924906022f3c9d38b0d15ca1c2c9c2517ba2f62f5610e85010a5a136c297974b00120014a4d93c9274e4ecca0b97450e1622d457e8bd4ae97087428084db0a5e14b4ba5977b800e53e4632800b11225dc63788a12ae97087428080d9176a136c9e493a7282651c6362961aa8273aec366889b15ca1c2c6ee4bb5898213fc16883c9176a465c3a9421d8a5e14b4a09852f0a5a03641688469043a5d2c15b94dd013e0fcc984849101f6102402197610a220134a385761a9e642f492a574b843a45ee23486c5228645ec35f561b8b6a072402a85530b194c668bb898097fb27ac4ce8f4f1311087610e80d905a211a4b0d926d2e960fcca3e9309092203ec204840b0086591c1688d3f25520cdc98c889b11324f5c5868a292e3e5d842fa87270e3e0dac127825304921d1c3cb8287040e06fc5fe8944aec315642cc851103924d42b8fd4152e3d5d2e168852d08d244bca2a842708725884b23d3c92766505cba283092c8e2f3aba2c9850b322602b23cae5277e0de418493d6a2132b9488456219ae61c9ab0dc46926ee0152aeec02308290876297852d043a504e002911f800e53e400588910b3217dc88f53c598da450e2a98054891f026424f848e988f11a42469143225d087610e83c905a251ba10ec21d01b22fac393836b25060e641cd83f3282644c49368087255234fc44d88a3161e2c148fc8947188e25e210ec3c90c7257748d78af3043a4f12aeec52f0a5a0364abb8427250647249478054aaef11a41f984390422135a937c42b24dd3d9e0d98f66aad31534b90556388d2134c7f5912ea87b1404314943ca0b71e3482d53f58706383a7f0c98727ea3f84715550f854206b41035429804e036a446c88d131106a62a781a90aed3a760038e9d00dd4cde57680430e4e094c2bb4a8986ae2a24393528f8572001c10e939d06c142e6195924ea0eb361483a505f84ae591234fd0b90e45084e0808dc481b3036433285510d8a1a7c109928f2865084e06c821320be207433285510d8a5604947c56d0b15417e06c846914a219942a886c50a5a14bc2b1928f263e15b403b912e8d3f0364332855104261b14234869f103a1d44a21905f266e01842c5804d050216bc34c81590bda52f410c81cca0bf2074ac090398cca1b143a882d117691a7e06c86650aa21b14296852f06a21a7c81c889d8cca1544030804d04f62dbc34c85ec8d3f14b429780d90aa219941a882d10d8a50a48dd40d9842611a434f80d9113a196ca87489da0be1b1444e854b08d21afc06c869f04260b449b3952709a21364281808119c25124aa2c8dd0b21549e2a5964d1c7215d4b609726a0bf22742a580d90d3e084c36282d108d21404268905f2c9a38e2a31c80b135934fe95486cc913b0b4444e850104264f2427f850309b6036434f86c508d2549c33786710cb626f4ab693a728c62e3469f5463ab7e518c26c552781b21a7c10984692a1f532ca6bc6c52f1e1d62a65c6c5291b016c9e353338d8a1d441688768913b0b4434f82130d8a11a4268903f23da2274ac087590c8a196c9998b8d04261a7c06c846909a240fc26986c52ac6518e0809449a80e283c029541793e216644f154078aa6014a44ec46909a240fc2698a5b113a56ca860c9e10e5325c44d690a1130d036616890c101b2168c280869f26ce13fc28182130d8a11a43b495dd0e521d52860c0d90ada1b14234854b0d7e1a7c10984d109a60204ac095630eb2430402953e593e225cc62289aea70f30dc4d750c1830256fc21c857a8adb15b40fa505f88d2134c8f6956301ee56e206cc69f04261b14168905f0cb64acc06c87510d3207d4ac084db21814c8e02d9620a183165c860505f85a24c8c280859704264f2426d905ea6cf1b143388a8aa6bb4e9c9e48ae510da4d749df8d6d152a55a29aec9f113d646ac4f1532388d21a7c268903f05a2165c10986c526464ccc32295810eb14cce9d393c929ae5122991c2d108d21a7c268903f23da134c1099387113b591c02d8041084d1a7e34f889d0b464a3a44ec69f2566196c168852f0a5a084c44e926525b24c8c26d90c12a1e26f49af86cd062625aa991c69f0a5e14b432d889d24ca0b44362975f0a2209d4b0d83fd1ebe10ec353489d8d3e4acc16882130b2e227426d90c1aa1e51227e7cb0f15ca2cec9ae89e2913b1a7c2d792b30d8a14b4297975f04260b44234889d196e001463290c123da3f3a44ed3230d8a14b4297975f00aa0b44109889d280d43060fa93092182041a884c011131a26544b0910912ed4ace3ae95268d3f0b44109869f251e4acc26d85012792417c5c6979725b319c4bc252b38d3e0b44362852d0a5e5e5c33892b30a220134a3152b385a2084ca2784ad0a5a1a7c362852f2ebe19c402a8511013206fc0e4913126ce009c9868f5f01f61c9c867836b01b60c044de93d7171a1b4444c88a514521ddc9208581190149064d090e312c91a7e362852d0a5e5d7ca0b82d10b2e1a7c26d850104264f2482f854b0b521b14296852f2ebe11a435f8055056e419e4de948d26d1417e9d389bd1a7f1b2444d8ae50e1626fa34fc52d0a5e1a7c8654b798bee419c364469f8d8a14b4297975f0426) (q (ReplayFast.packedGroup 6 0x43de2ce896e86a305a487b933306a14e1e3048984a66714b429780050cda036423486c50aa229442b18077266612429bbc9df12a625ac9dd88df134d4cce204858aa1ef43dc999533fae3e2602083c043287a041a999c16908d21b1481c881d0aa2199450e93bd263d43de0b4852f0a5a1b142a88665263d0d460b48351207243da94dd387133949560189254a51f127caa15141866e07fa87bc35102d243dc8a09581103945060b484690566294287bc0d907160d460b4852d0a5e0d4431c81690cda15442b14a93a75e27f44c348958b824a6a3a7c309062a251a1a8c1690aa219941a881690cca15443628469225e294403b8055030e165231cc03300c114d64cd89ad042359ec4ac416982d2084431c85350c720b4406c81690e9e533c4ac8211133627a437f89ef228227d487b93a7112a136c3bc8a932665225616886c508d2537492c86bf056a22528a0c2d1226226b4735c0872cf51d3e31c821102d21d3c29ac2d101b20fdc1f9914126ce1b142348e6b0a0614d4b138e388a6b1b1423484d9251e0404a03853500a54a3e23484d90d8a589ca1c4e6b8d8a39ac9b183cca28351f4234850109a61344a11816e8e9f18e43a790f781b211a436285a70a96578c47e97488e9f1d3c0b482110c724ccc32280d9299e34fc9ae889a8e9f18e4108816908d21404898808701b25604a6e95b3299e1b14a0387590d7e191416a92a90e4e17d43a786cc95175d8c4d3474f9136228c4368b052b5a570cab2463985a218e44c389e904221d3c545463985a2036431c83f70e9e0844b23474f8c7211a40b4850109a238e410886c52c4d18e60b480d90c724a3c1c5463985a21d3c4c389e90c7214041088a8ba76e22bc7a7899a8e9f05a4234874f09b20b4431c85010d8a13fca3390f72bfe2a2a87bc16908d21d3c26c863909fe544a3a7c2d10c7214040b493670e9e0404002876916411d3e31c84c701b205a436282110a024f2426d84691aba501c35f82bd030e45049d394128c7305a42bfc0d9071711a4aa7956284230e2c10843db8a022bb45f5421182d20b442bf89e913c208441ed84690a024cfa108c2d10afe27a44f0821102d20f6c16884690a022fac26894dd087256fc9bb88948aff08440b4857f28e218e40fa90f7090a1d3a87bc0d907e6468c15982d108d21344a048bc321ee109c2288217034e2a2c12c91a50d665134153547181b215fc1f9816908d21404268940928cf109c2289376a89f0f24a94544d83de513287bd72d21ed15fe0b482110566036416884690d8a5d646368553289e2a2cb49866f0afe53e41488c652e9e0f8400584db2ee1513e234850117d61344a6e84392a2508461c58210a767036424f80092b0d0e2e06c86c50b4e5a2a108c16905a20e2c4f489e104220f6e16889f513de11a43629759151619143378fcd0206134c26d83db0ef1084606c84690a02134c108933fa67e1342623c3cb020642ba3a7c0d905a211a4362975915164e3433784d929625daa1c5cc470a024e9c930822d09b605a416886c5151619143a7838b2e8a0c24366889b15ca1c2c37889e71ba316644ee438b8d92226c450889915ca220c514871528621c2c66b838b06121abc378893113ce27743418f1115be37423a7c169188e14049d380d91bba16d43a74a918de2174454893be988f11a40b484d301fa134453480d9188e4cfea04938d26ed4c160b9830d0e91087615d8fe082d303640b483f7043a4a3e9308b1b8a962c6a78fccb3135d2c6e2d39720843b03640b483f708d244bc10e8f1f251e2c6ca2a528f82d211a410e82b31fc3152c6364f1f81b211a478f849f07ee5374a55912f010e14bc296946715da5d045f59792843b05a406c83f7225e11a478f849f1fd6135c10e8b1b8d8a169ca93421d81b205a498287430e7e2d2a0b4c2d1043a27a465b89ef13c205a499f81691eca03641f98b1b05a208744f4851708d254d49848959251e303c4cd416fa9e6361431e8ce12ec105a658d82d1043a32dc12d89e113de27a428b80d9299e25647f084db24c2140411689f5177622e442b85410a8605bc0b490229fc32c6c06c94cf043a0b444ac846929ba44bc04386c524b21afc159899b2cf626b258dc2d1043a27a44f089ef196e2c6c7f0933f89b614044fa86390de207d4b7292d912e13f86168821d163603641f98f6526124a3c16889e913361bfca3e930901ce261c06c8bed135a25641b683ad1fc14a3e297852d239203f444a8043251e094c99f4b1b85a208744f0898713d227bc65b80d91636136c28089f5177622d4430907312e22ed6338938496370b4410e89e1130e27a44f785f7196e2c6c5da93b7116a218483989710ce20b4465b80d9270b16d4bc24bb585a227a44cd86ff055e145c06c944f2262127c04389ad12b20db418c8173058a1fcc3fa8b0f10e2215c40b85d10a8e19f41f84b1b85a208744f48cb7163619c416889e113de17dc65b83c913ea37ec1688cb70a5e14b45da80d89bf71bc459a82bb020a08241b185d706d621c445b8c16976b2254a38928f2dd24cfa58dc2d1196e0f244c380d908d2548c8988211093e021c26b8a7d12b226b4b22831902e61c9c1b582ad16361d2210ec52f0a5a0364168821d0c8a1d0c5da9385000a001ca7c800b112216646fd53858ce208728bdd1a3251d2f561598d9a976b) (ReplayFast.packedGroup 6 0x5d7c2cb8e75002e145c9e180bb03ea4a1422384cd00aa0aeca95836b0d7e152c4de82bb0d9222645aa89fd01b2021c68340d981b205a44bd90831782342206cc0d912f905a6b7680d9855a420a05dc3c90ea61c6402a81051bf9005e0b4801701b216b419e404f8176013a19ec6c51eb90b463628b64853b016402e86c50aa246ea132cb6f049b0a040304019813a125200bc019067a140c93084ff01b20934245801705a205a495983f709b60d440b4865b04ca006419e850324c213fc06c824d0916005c0b485ad053a117c87d87590d6e4954aef86a6853b099400c833d0a06498427f80d9049a122c00b81690b5a11a4a6584691a6a371424584ff24c2140c0bb8ce12ada44dc92a829d080e1a9a00bc0d905a20acc8d193a122c6311c17181ad034e04140bb8339002a005c89b424d867a4984281801901b205a42d6824d0c76508a126c2d102d24acc12680d90032533c19e84db06a310245ea424d81b20064a67833d09fe498426d826505a205a42d692b30566468c623944f143a123c1a886610499123eac29422849b0acc8d1944f09b60d4422f848f2742495412686a6891f136c04384870836008c9a382a106021a9c2fa848f1a7e27a44f089f5135a25645dd92c12609123e44d88a315ca2c14ab895892ac90d468bd806f1f9a3194a7c889118fa2b9c5dd433d84ca0cf4247846909a20d4471c448f88d2036413284d1067a38e40b485ad2e710cf60b4865b003244bc043846901b252ac13284d12a6a0b440b485ad2566123cac087590d665c9c19e448f84ca11a406c81690b5a5ce423484d302062a1c1e49264803305a432d80188683008489b40198682036400c83f7091e136c2bf8019091e140c1a0947d01b2099416884690d8a1d649b1846921f634d429a448f84ca11a400c84d11c720d041a8d0fb27f90d0606c801907ee09940b492b305a211a41a0938d0cc6198426c829102063a721a0c0d900320fcc0b482650b5a0d049308ce3150e0f240b484690d8a162c93285532ded0d0613280d9003205a42d6846909a229a4b408e38803300641a8826501b205a42d684690682140c93084ff091e18ec0d4857d049a5784884866108be1a9a884c2132ad9123e247834109b600642bfc16925664f241688dcb081259444fa448f82d2196c06c834109fe140c00c835104ca05a42d684692996036424f816908d2123cab6401984ca00640b480d92b0a399200cc35104ca0b4406c81690b5a4acc2bf83410a06287400c86612a063a7200cc2d101b205a42d68265068228742bf84ff06a24acc6718018943b05a495980d908d24ecc8844019866e498428185ad1d3a117caee845f05421a9cb718255049611540ff84c72a5e00622bfc35104ca03640b485ad08d2127c2bf84ff2212287408183cb19c6465c3aa8695082144262478290943b05a406c82d10b5a0d449598a1c99c7040c1e591970eb1287624f848f1d3915fe23484d109a6040c2478007084e5dfc2308e52891f117c208435185a205a4959826501b211a402e80590682136c281926106a2123c6aa8dc501ce4d8429a8b1b08124eda29ac177093e4cca247c351068213fc02c805d04ca11a42138d5c881334fc44d889915ca28a4a9b8b3b25350d461329758868315fc132c2d101b205a450e852d0a5e001413286631eca10241a8834109b60fdc28b92b3091e14d21a8c3f326124724a4880fb00860a741a88e9e891f2874204809f056e0b440b492b301b209941fb852d0a5e001433185170b5a11a4a9a84db24c20d0414e925524921a9c180845719c5102616880d902d22874296852f000a099420480092936136c1fb8517256614d4204816925662874004852d0a5e0014a4d926104ca136c06c83f70cc6145c16885ad2f0a123c4b88987133627844fa95eb1359123e75d848ea04b07247a4c0210401123e14e86cd11363d247e78457039200843538255040110260b4852d0a5e287400280d904ca0fcc98480fb00860a74073943505a24acc1fb8f650cc6145c93694910806102474f86ab0bea092c3a3828703924cec2478987133627d41d692ea891f34fc6ee91091135099650e816901b2123c2dc8265056e537404f926124aa508a132c2d101b2287424781690b7214b429780050cc6002428b92b304ca136c2819261293618ec14e857d0d4e06bc22b90251e923c6a132c16901b216e4331800908d250d4897809d28aa18ec213857d0082118413281b4891f287406c8469091e0adca6e809f299e130473c8084a04b261c4cd902513e9123e0b4852d0a5e2874002848f0012526c26d8517256603641688469251e14d2247c52d143a14bc002943505a211a406c8a1d091e05a4959912f010e0cf2a1ac169256604148e482bb07920d8c7138426943b14bc296816901b228740198f1ea84706cc2be4f1f8cb616b42884ce39e921b344fa854119c62cea29ac53517ab266c4fa89ad12b25ddc59d45359a7e226c572953716763c7a1a0c3c917a90cf65458535279234fc954889b1132228c572886d14522c14ab295712b5a17fc60b91db0bae252c1a0833d14c54ede4cd89f5285e518a50ec169143a0362999d435066a037a50ed1431439423e0ff88ab050d40e648a9061122128763fb81cb00a90d4612b825519b105a61a8816908d21b1481c881d0aa2199450e93bd211d)))) (q (q (ReplayFast.packedGroup 6 0x25f44e6831b0de217fc9fa40bb8a2e005c05d883109960d442cb89fb067a279c4cc8a1d13ce266437f87b513550cf605d801709960d444fd88310a2e0cf4b4b85350cfa2db4541859b2ce52a0eb3889448cfb02ec2658351176a27ea29ac5970d8226344ca89490b3605cc4b08fc90eb631e219ec9fb067a14d44ee433d93f60cf433e8597176a19c45414b6d9d4a269a33ec977132a19f42cd8960867b271c19e899093f705bc5c643518176132c00b88310a2e0d444f389ab133226ec4fd8a1dad2e303c4ab49fb8b62279c37f87b58ce226141578bb514390d4600b80bb1062145c1a889a913ba265c4dc85352d2e59d229ac9971352260c29a8bb512d914d614a82af06da065c18b8909255a27ac1d5875b21f10d4605d801710620d4429a82bf0a2e2db4b4b8bb517aa1ed4607894a8f6b59cc724825b0f691ede4fd88188f6b17dc37f83ad056259c43ef87b7128a206444087b5052a2fe4575879a97ab24644c6899512c24fac4a48e490bee0a5441c883f107605ccb5e8775161a1ddc42a83f11fe213cc2ad823d1aa12db612d816f131e26844db85f70dfe0ac435887df0f6e25943bb885511021ed414a830b17f244e43cdd023148114d633885350b621e6c5da8a82950f41cc4d34a839b9615fc53ec6ff143b0eb4b7886b110062dc4288479b8b6219c44c68977132a17dc33e8da912c2156c18b829510ce1f5c0ef8747837e144233ec9190d82145c895968f129114d60b78dcb12f626dc4c7853512c915fe6e5898d12f2258c4d385358dfe3e421a8c017017620c44e3899106a20cf2265c6711be50d464d186710d82241c4d985b12d2e253c6d396f92c3e349c4e688190eb64a646e48966867b268c33886c112fa0db419e85a50a9616340df81c9120e13144b3433d8d8227142fb89b3134625f41b68907169258f4b47896682df16cc96c41698d9222645aa849b017231ec50a879b011e21aa05dc67102de27bc0b489e10176166c4b89385137905a6362852f0a5a0cf44de40bb82de02ec0b4899b13d227bc59789e082df05bc362852f0a5a132c1a889df067a26ea1a8c6710b3a0d444dd44cb8b2e1b14297852d0b3e1664204833d25b22592204c671136e4e144b5416f817605a433886c50a5e145c3648899114622945148b5510ae1ddc2048ed113ce26a44cb849b0162244c9e195af24760ac41d6906f13d60bdc0df85950d76450c2a58097010a13040b7804113724e144b681b7217e438a204c0bb02d21b2444d84091f8a2662204c0bb02d21b2444d84091f8a2632204c0bb02d21b143388913278614bc29684090a961afc15b931e88131b2444d8b0d0ce20fec37f8409270a435c4b58325091f0ac476944098d92226c5868c09136d0fee604899483f301f472841698ce21b141e482b30ea605a43b48af3020a4f1206cc6ff17b502ee05d86c50ce207e406c89e913de261c4cd89ad0dfe0abc1b683fb13c242540df81c912e20eb426243fb8ce20fea203c5970a210fee7c8938512e103660fc86c50176005c297852d01b20cf62d3821d8a9646ea06cc0d92e8a0cf44f389ab043a266219ec59913ba26544d3821d97023d3c44c40d98d92226406c89e7130a3d3c4cc40d98a2e1b2445188571da2226c33880d9043a260c4bb86ff2ad5087636488a50eee226c5878acb04b608744d489dd132e570460c831b03323b3c5188f7514290876364825b270a22943bb889b161e08744ca89a71eae25aa10ec8991cce3d3c6d441f98ce21b1405d8517043a07e44f489ef130e26b44f083fb1c9e0cf21fdc9ef13c217dc00b89cb135a261c49c83c90ce21b144b885b52c36072408282bb166a54ac10488a911560dac84790250602256473d817310322154437854707e219f42ea433da0e6065c18b829510ce1f5c56e81df037e165435d9143020a54ac1b58cda843b0f240b486c50a5e14b42d3906b043a01520fcc3c90ce21b14297852d03f2165c19e41f98ce202ec0fc898513be486c1a8d38512dd07e605d83c90ce21b14297852d03f20cf6835973a83f3005c28b80d9079205a436286710b6a1b2444c8b5511362b2c24d84790162021c0fc8105057602120fcc913252103664e389a312fa4c6c4e240bb8176005c297852d0d8a19c406c84db03f2152c19e87690ea60a048dd92f70b2e419a19ec4db0a5a1b14297975f002e141c28290cf06a20cf44de43518a964b641fd8f52867b005c29784a50a2e165c2d486c9004e22644528b550eee0cd48d9914527d65cfc1d68fb512c907e65d0859725b22e3206cc6c50ce202ec00b80d90ed21d4c140897b275e07e4143c54b0b2907e66e593c9274e3b4c4fa95cb139503663628671017603640fc8747050207ec2d492f883f71c8c83a871e81b319c43628df125b226ec06c89b883f314b4362852f2ebe4f0c05d81f90ada152cadc86bf007e0af40408be683f314b4362852f2ebe4f0c33880bb002e172c0e48fb103f2072435f91430e4e35cc21384d701f60e8414d8b6c83f3172c0e486710a2e17d46c290cf03f20a1c125822a83f3172c2cb84a503f207ec8d9833d130e266c4d689cb2cc6256219ec6c9113622645868a290ab24cfa05dc6710d8a0f243a98769017629142608a7c82d31af42658a83278502ee05d83c92eb65d0a06cc9bd136e5d7473340bb879251bc362852f0a5a) (ReplayFast.packedGroup 6 0x24944e68991138e268c1b98c7d05620c3c44d889923fe383c4038a290c0a181c1a3814305f110462a590a2874b0e94681824d20b21042447c599136d179618789a68a5b2a8c0d78042853b148488a404b802e012c02c80710d8a441c9b397590ce20a04143829d2792102429689cb133627d4a17853589e237a214ec05900ba227414e452d8d92165ca6b4409a79214d21fdcfc5113503c60788a148687311485285fd204509f649f90232149093668192f0809701c436291072eb219c452d8281050e012c4d3898d135a26ac2cc82b10d92226c03085e51351012e02e86c50ce201c488380592eb2093413e83ab0ea2296c12d83fb0a42012c49c899b13de2854158834308da10244f48d551b8a1bfc9b080fb111621040bb882b102a1fec76780f1186e26f4180830b12b236f44b8440988da14b21a1c05d0d8a01649d4404b8d8a19c414082870756096c258804a81e30454297404b8a420c3c366889b114a2b2c4038777022a53ec0258a150f1a1ecc078840905620d0c4478bd886870dbc1f4822f0685223e36696db113514bea7d911114620dbc1f444098d9a22943bb88a11106226c5658999132a16647678a31046e18343f743fb849a01c488382810756296c33897590d8a0a1c1fd899b13de2784030851113d2165c59743fb8ce20c3c366889b1146215c76880610a22165c1fd89991f8a279a1fdc30f0d9a22645aa849b0172228c42b9139114a1ddc44d8b0f161a096c1fd82b108110fee1fd89968a5b15442f692390e2e531a126c071220e0a0452d86712eb21b1400b89cb132227244d18287138a0c3c1588a0d113601842f289c681770a54a7f4071802e14b429780712cb600cc002800701764054030800b11220934632944517550936297852d00e20934037421d8b4a0872126c0bb0eb601c4297852d002e20c490f85172ce2454c7c290ca817701c465b80170a5a14bc003800500661b1403080bb18ca5114447824d0015223e002800711221bc40198a13111e2acca7c4a1d91b631f2489c30122ed02ee297852d000a001c0198061112232dc05d921f0dfe0ac40378743861e3b4a05dc52f0a5a00140038cb704ca002c05d806e84cb00cc126cf1f219502ee297852d002e596c28b830f0d9a22645aa849b0172228c42b913914522284441889b161a0014003803300c222443628813017619143a1969b29f216642fb8c2b1b121a0c14988b28177001c97f8c0929f101c6126852d0a5e02eca1582650d82154450e89132cde01c48dd4913a3761ed62d8898e849b02ec13286c10f6a09345b7875b285626bc4ce8973075a0c2c360824d2cba2dbc3ad89f10f6a1544336942b0a5e14b46f989132f1a4f0c91b931e943b005c13280bb049a2dbc4d186c12cba27243da8967285626443ad89cd06e6154433689070562438c47ac235102d1ed62a885b3230d0d46278889b1132228c57e8acb16aa215c6c0847709360d442a1467d8c424dbc785440982d245d47ca426584ca02ec362852f0a5a22747ae4265817610243b48264881302ec2a886c50cda10244f7867d0b2e461cb9589710bda1884727467d881227bc05d89ad002e272ca15899b0aa2145c33e885110fa205489c87b526d625c23dad42b13360eb4336825b1e5e1ed44c38eaf23bd1ed61d682951e5e438c1858bf9130e0dbcad39023183d19f65148551075a01849b581bf1e6e25c2204c0bb0aa21b1420486cd0d92165c8c39270881302eca158899145210244d5899900c206fc2c0830f1901102605d85510d8a14bc29684090b2e46ea204c0bb049a02ec2048b6e899b0dbc811440981763abc451885711322d5444d8b0f0aa21b14336942b04b614bc29685170936244c030936b278606fc13d92390bda17cc086803d0c421c6426687c90d7e4c7ca6682ab00ee0adc09b81650a8e048c4c6896312f202e476c90228247226451488a10fa635944b093e321e502ee05d866302461b04b2e85ab2d210d4609e80c702e9048e05d852f0a5a1b1409185a304390cf64c8961f1399048e36280170176048cb3c833d0b5a2e5402a83510cfa27844d389e32ace102445a83250f1d19f633e87b5135a27d4b37899a8f6b198c9c293c90f6a559c45a8afd0d9216744b1966f12c11ed693586c92b1a226233ec9cb134626444e68373061e132a1a8c6630792041459a8cef04e6468c23086a7006210e48e4433d8176048cb3c801706a20cf44db89bd27924d7c36485359136226457295672b19132e4e589c7138a27343789380867b26dc00b81230a5a02ec1a886c5136614bcbaf89bd26be0acc9e185170d9222645aa849b01620154082808503f3021c43541238d8a02ec29681230b5a2e5402a81f90996198c6e58535067a269c53e89dc867b0cf44d689a91d761bfc769433d94fa27a44c1833d12d914d66e5899b12ee26549f189611d76167456f8ed31af217d49e4836b17bd132e331938483f3005c1e48105057623d4a5c952a8247005c36280bb0a5e14b4baf93c306a207e44c785171b960cd409189b90dfe509c769966d12b1048e0138017094a14bc29691b302ee048c01f812f17cd0cf61b6879683f31b141e488f5067a0cd40fc89b9137e132cb8089a089971bc42ff84f1282626f20fcc027094a46cc0bb8123025604b495e81f906c50d462d792d8867b272c4e389a3138a)) (q (ReplayFast.packedGroup 6 0x45d44c7951f051e3e520b4c9fd0d9a22644c889c71e9e25f204ac07114b61b14025801705220eac1e581692d36152c3a2805116960e941e98335165e2db404a89c91356261463f895696db2f6c4e54b2f804e12948d981770a0e04ac53480c325790f4e00b82b3072e525c9ec81ab154235ac170856d067257e42bd4095894a0cd478d889914520f4c04a49fb83823e52394c59f12c9025619a8027094a25e45df9541129602c495e91b326fe02540bb453d82e625321e9c9fd1e3622943bb802712ca0a5490283ef02ca46cc4a643a58b5240220b4c291079601c452d804b02d219bc0b7c005165d05a600b804b00e2296c14883ab079605bc4fd833b0e0a0e940b4893513de26ac4f389df12de0c3c320859d113622945868acb0eee30ac08a8da30a7905a60b4807114b60a441e5816f074a005c02583ab13f60cec3828bb507a60afc39489e1125a27744d3896b0d920c3c44d88a1114a2b2c4418777022a311497a85fb0bfa3542394c2bf07560cec3828729127227a44d689710bee0c2c6c488811112218441787771856156c08a917305151ca615f83ab06761c14364889b114222945868acb11061ddc8328c09135225b4ad78f11022a464c306828a87a701c452d8291079605bc1d28bb502d20eac39489e1134e25ac68489810d92356c44d88a111322c3c4418a29127e42948a78f7707a51ca60b4807114b60a441e5816f074a2db439489e896db05a40388a5b05220f2c0b783a5002e012c1d589fb176a1b244fe889b11422264565888314522d545b6829d262e30641568927135225b4ace82f706fe0f4e0e0902282d301c452d8291079605bc1d2801700960eac4fd833b0e0a05a449a89ef1356279c4ef896f061e19042ce889b114a2c345658777185604541e982bf0a7b0a2c30191730fdd0a2e7b98d5105160fa21e9c9e7130a4d4415685cf108105a60388a5b05220f2c0b783a5002e012c1d589fb0d8a2ed40b489e9135a278432485f707a60acc1cb853d24b2154caa88d6b05c2025c19c453d8b2a07340be8d6b010e2f021e9c971052a0c2c4c38d1116922064440837f07024a720b4c07114b60a441e5816f074a2ed400b804b075627ec19d87050d92228444c88a511062d543bb83d3057e2e5449689dd134e25ac9dd829d061e192497a8aeb07de05a43ca853d10221a2c2fe8390972b0f4c15f807114b60a441e5816f074a2ed400b804b075627ec36488a50eee226c5658b0d06761c1486b8931135225b4ad7811525ea3b3c6a8860d126745cc2ad43d380e2296c14883cb02de0e945da801700960eac4fd86c9113228a445087d311362c3c4fe903907a627744d3896b1a1226047bb8649127e3e521e9cbb50d9227f44528777113228a444d8acb161a0eac98b8927135225b44c181151eee0dfc15689331bc25c521d2c6c5009601c400b85b524ca162c62386b9074a0f4a4fdc33b0e0a272c492965b138e268c4e489c5061e17dc7338a0d0b32228444c88a5110628a43bb917313f60afc6078967052a4bd45208aeb08b235424fdc97d28b6453c0df92e282df0a441e5804b02de19bc865416f80e2296c4dd89fb175a012c14883cb24ca05bc5ca8009183f07342884b958d8a015c2a9858a82df05bc00b807113661b1462393d900ae5ce453981050a0a06b48d291630656021c60f49fb975a01c452d89bb137a05bc00b804b00e20a441d583cb24ca32dc0bb84a50d92226451489fb004e0cd48d98b94996f03f42838a692d0213525cac9b92e5217dc96e896493f705bc1e59265002e296c36289fb188e4f645ca4c478aa6283a60fcc1f0d9227a44f085f71781307e4518b0513424c144a64c0f872e0acc4e589c7134627244e286c91cce228c0c88b051ad60b84043832b17cf4c144a74bad80e2296c2e586c5175a1ae4236947312052f6e4d6898718fe25625d6c017009601c452d82910b2e172c4fd8b95ab62134a4fdc10513f61b1402b855328e527ee1e590ca85231b1403887590cde0a4435c89fb172a169caab94a514892e564fd829108da1af436280710eb2191452d801700962cbc09c81032ea6311c579836906c60a94104817f030a0dac1cd94e9175a3d249928b9517ab2ed44f790f713bd2ed6727908112e12eb62cb85b5264a2e565ca89ef13be25bc9128984972b249c86086c9113622844528acb10da220c3bb85d516da17f42fb8c19134e25ac97a90a5076a408a4fdc29108da1af435c86c500e21d6433787550096005c4fd93db0ada432c081975306d20d8c0bf87190af527ee36280710eb219bc14886bd0d72191452d804b2196040cba98369041206142c88597137626f4364889b10da26dc4dc85f70ba90a4636280710eb219bc14889fb172a332c2d395fc972b1b1403887590cde0a4452d804b29be2cba5b6d6052c052cbe337911f1f9927ee36280710eb219bc52d804b13f6332c86581032ea527ee038804b002e432c08184d309b62e84447c9bb02df223c4de404b80e2012c883828113f601840b749fb8d82016402e975f278505be02e8017009619c40389107050220c469a8dc502de16c428845358a6a26ba0b7c05926c20174338910705021b041438751144a2a34baf816f29ae27ec02a80270dbe020495d88f92c760cf44df8bad137129f6572880706e63e6a44ec99d131a294cab34143a792) (q (ReplayFast.packedGroup 6 0x1b1403887590b2e0eac1878c7d0ff247fc44d88a515962b943bb94fb09e2003c23b8bd10e160e1430287870f3e023a1a5c5970d8a01c432d87590756005c93587f9188e256c4df93d90042117c67e84148517005c04a816f0d92226c565936504fa1b2444d8acb113228a457286c500e2196c3ac83ab06760a2c4d7891d09e21bc4921800f08ee1c2c4d3811b0c0a104493481bf275e4cc2145c0170d922264514889b04fa1b14038865b0eb20eac025828b0b462d2c20891a906850a462a586c5002e0a421a1c1bf0a961fe48a7895b1312446c85c962d03990a2e364889b15961b14038865b0eb20cec7ee86c911362b2c452877711322d545148b0d075624f44f1830f053a30ac08a8bb91b4a1564435823f1eb21e1c50a880f0516373c1f482c107210a2e3c487c3055a0a2c0cd427d8d8a01c432d87590756005c4e689c71346556c63e889b11322c345728a290686271413e8bbb0b3a136c4b389b314d2015c0e392e28687196c36280170b46152c5a58411037e453c4be8291a92e2a84143c1ab269d09f600b89c7139a2f144e24231812a19d43b4801700e212c43628755075605bc0a1823104fa165c2cf8287126227ac4d4923d132d0a1e25880170756050c1439339135d0a1e2ab804b0962005c1d5814327920a1c63e8675113622644528ae5161e201c51487772aba473c4b98c37061e0ac44ad8d65004206fc09192c306562622143c99d14a6473a13ec6750d92226c572827d2aea09c44f5427d8d92226c44c8ae52792473cac642318cea102444e86c9282e16644d3892d247905be04a876900e21b143a88b2100965a8411b816e83f32bac7b7419f848e089a0b4c1b106560b82078ca6d17d503661568ed2812b02540388a5b01e201c402580950d8a589c06c823702d226b40cf93af0616261c1188970833f05a44f4809513361bfc4d683ad0562005c4e5893900e2012c52d86c52c4e036411b81f9057e57ec11882a712e20a540cf827d110221fc44487fd100e1ddc6b282f907d20fbc0df80b106d60594143874502c6039c07b834b15da08243938a450366096213ec99b0a9609f455889bc84fb25c414a83ad037e07340c3817d1d621fec3fe8acb10320fa45ae836b1739067e14a83ad009608dc09c85570c8a19241438791037e1dfc3e08eb10ffe1ff43e9881907d24a641b7819f003a07720fcc9e913361bfc4d683ad130e0a44ae8897082d301c402580950d8a589c06c823702d227f4118927082d31b3444c81f902d226a437f958a82d307e4158809501b201c40258a5b0d8a589c11b816903f20eb43668899145235940df82870c8a0d0c11886cd113228a46b288a50eee2284441889b159604e413e434382720a4436688991452359445287771142220c44d8acb04fb04541fd84cc83f302540fc898c846f152c3628005000e5d242d390ca83f305a436688a50eee22645aa88a10fa6220c06c854b0aae025403886c52c4e012c48c921f04fa0aac1568dcb0d7e08c42368961109e167c0d5823725ea0dac0fc82e6846f0a542cf82f1076a0bcc0ef849b046e3f543df819e84fb012c04a80710d8a589c90f8139132e05a436688a50eee226451488a11106226c56580d904fa045417b81bf0b2608c44b0859f03820a1c3228342850f1b1414345938d9a226451482f7113622943bb813912322c3c4bb829122ea27ec4b0427d8272265c45088830d8a0eac1da87590c8a09f411889610b3e311485285fd0452408a118c54b0b525bac85382312c7109f609c88a11106226c5878acb12ee3064148827d12c10a462a585a92dd658e407b8aed2c424cda118c0f715d905a600b89a3061e02544c889c707f61b32091c36d17e23cbc118834481b302540388a5b01b203c64f789991356279c37f82b10e85036600b809500e21b14b13804b01b224e47e689cb13d226b44f0899b02720ac42fb86ff0fc21f7c56b886f1d9e26f4078830b12e21cdc1d240f185621bfc3ef886f0fc22b5c3588777100603c42e840d9802e025403886c52c4e296c025812302d2036409c82911262265c4d495af075a0ac4366889b114222644528acb110628a43bb8ecf05ee56dc08a81bf01e226e426680210b6a0cac96144cd93520eb44b6959d25ea070426640f185620eb46f080f085230a444d3898d0562166437f8f4685230c3c366917716f103660378005000e487c158830f0d9a036444841699322271c4d189c50dfe0ac41878fc68247005c03886c52c4e012c6e589fd0d9a22640b481230c8a0a445b68139165e164c4cb89a913ba0db42cc89270b6a238a2c9c6cd11322e5436688a50eee2284441889b161e2c346c1859322ea2332471c9fd0d9a226447189a9172b3d3c4c648e393fa372c366889b161e22943bb8899145222844418b0d1b06164c8ba88cd132e56dcae0951f1d6200840c8828911c52336466859916f123364508883119a2de61fd8994919b17dc5bc88cd0d05164ea0a85990b260eb44cb45938bee2de42c9868304c2408a5b6c005000e487c7f18f4f11210a464d090cb02720a441e9c3ad131d048e00b86c5009601c43ac83ab079a04e414883a526461ae409183d2965f25dc1fd898287a715fc4d44123976a27f43668dcb16ee048a1d2c6c50b6a532c35c8d43269d0a460b489a112f627f4366889b161e372c452877729f6) (ReplayFast.packedGroup 6 0x14405680712e8e04bc2d2857f068618bc20486bd0a961b049a7863f10624f243718ba90e6d1d0e81186868e6f26744f888cd12e60ac41d6969706160a544c4836d11964ab447881bf14691b8e4e689911392259c1b98bf700261c4231fc54b038e069444a8577031e110c125863e8c5f1b0410e457f80e20144ba38343002e0144097854b0b4a1b048dd840908da4f6a204c01700a21b04056812f0b4a549c2a5807109a21364668971101ee58dc02143438d82005c4189626825f014405686c1002e20c4038812f1dea1d441d586450cb64e9c371862f0b6215fc35c934f1f0a58ec1a1886f067a13c46e488cc868716c436086e70602196c9d386e31f0a58ec32287b1115a2334ab388b71176220c3bb83431fce10221a1c343132918be00b80510d8201c409787510cb602b43228831131e15fc35c846d22521d0a2bfc05100e204bc31793231de90e962d98c78825f1fe423686bd074a1d143228737015a01443af93a70c5e1b0400b883100e21b8c2bf8d3b10de5a5c19e812f09e2538c19688cc90df4e9c371888d28ea0cf427897788aff005c0288831015a18bc3af93a70dc61fe423686bd074a1d1439b80710f6215fcb4b963b025e538c196886f119b26741d694a28aff005c0288831015a1d7c9d387f90f6218bc371846d074a1d14322873727921b040388dcb0afe039c097968f2b965b9a097c05b017e471c0b1803f025e31ba446d68f2d2e4c9427896e690d730dc4ad47f980a21d7c0388017015a0e9439b862f00b620c46e280e70202014c9a293a70dc60aac15a857e8dc722344d1457f8c8a4e9c360857f2d1e2274b73880b2c0d15fe9e4833d0afe202cbbc457fab9626721d2c051002e1cdc2d8875f0c5e016c056883127921b0403887590dc60e941d581590d721af4236858d037e576c44e886b09b655d4a3a8c6f007e3e7c658857f0ff2559c81887fe90d722749d387b110d6223244ec9f12c76277cb4b95ec911b4f2429ac535131921ae9d387b110d65a5ca51886f974e09c2435cfcf0ff61f863f087ffade23ac23fcce1313d51f868a789768f634f244e68de913211cde05680510ebe005c39b87b10d7211b489486451062263c3a1cb8d0e851efea0e8cb08f63005c028875f015a18bc02d883100e2263c4d087b101ce37123d8d3a7101626fa3a1c9a1274e4d7443f93e513720dcc548473780a21d7c31780ad0d82005c03887590756057437186b90d7a11b489480271dda162caed86dd0dbe56546b7938a8dc71b04a46462f8c5e014400b883100960f32317c0510d82005c418804b00e23bd43ac875f0cde432c00280072efe16c4ba4824d0e6d02b602880710eb6289477a8b210cca1d0c0ac80ad0b4a152c7d795d52c7200c45b540ad8e86005c0288071144a19943ad8b211dea296c3d886bd08da014c456862f09b61414371943b08ca48fc05646e3948a0e74b6540ad802e01440388a250cca1d6c77a874314b61ec42368053115a26cc418898f1342009c35c815302ba1b046e581fb0a0e02b4b008301066603743718591037e348c6b247b180e201443ad8ef5002e28943328b211062012cbb24743802e0144038875b1642296c36088310096001401980072efe087486585b1049a164439bc6b91ab918be38f872320be4e22204c2b112aa1bfc63143439b122582148c7b1011d0a2e31786a684fb2b944039567111908464e689c91426271204ac1c722cd014604a80510d8a19942a8821108461cda108c09500a201c413e86650d8a1d442a8804b04221da4204858a842315444d6881d1f9a05640a986650d8a266c00b89cb0686108414882110516261a108d40d217a568cad38a1f026e021c0508210851726b42a893af0e860a2a148c29113c11d0e587855111e625c452b84db28e64d52145c2b10ff60a2a39bd59b0be61dbc2ca4593925e53448cc44cd8eb245a43aa427d84fa025402580710d8a19943a887691eba10262a886650b5e1a642f68061069706140e6427d812a199402880950096154413e86212cca15b4abe427d812a01c4028827d0756012c1e690dd068610842a886c500e255841a589ab134e26342cc86c9113228a482e89fd255249c485e940d0d7a568caa4434b861e1b3444c8a290aa21b141a582b105150d2e18786cd113228a42a886c500c206fc8a782f705fa25dc15580b7217a2524a06846d2b46576c393954705cd0d0e9c495a309b10a46310957f0ada5992145cb771ac909f604a807110390146038809500961b1440e86650aa20f2c3a8805108462344acd91ea82df236c36641438612036204ac017012a050c4d689f5139613c40b790df133505be13e8095002e050c4e5816f0522196c362828a852327d44f484f113c22e9c921427d802e050c4e5809513ea13c44c389ad13d21bc47f74231836215f20a1c231002e0254025807109621b1413e96270522196c3ac83ab079a050c1a188db0d8a1b343648597278e1ae49a7858d038e49c21a1c99d135e0c3c15886cd113210245148b7308210a464e489ab143a27c2145c5a316960a4213ec6c500e205bc32d87590756005c04a804b04fa0a2c2cb834b1696104414889fd0d9a226c44c8a2923520d0a1fdc6af05ed0d0e1a189ae8697012c32d86c500e21d641e5859724ca0d2c1fd8a1d13510fee1fd89a71862490a1fdc65b0de2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fd432d85ab1bfa46842a581ab1e561a34372862b0c324e44322862d154617d41978301056a15e4b5c804b09122eb49d08d551182232443687770ba23fb2025c04b0486021c5bb851f2d4e230c46087a710762b94b9f921117cd2dde4ad9233269a55c461787a284870b9c9d0836b067a355446088c915ca1ddc9088df0809727e44e7895d16ee3eb4278804a8417082c1214e31a94e3ac26fec5ab0a961b0cba482b72d7243fc7fa4df7934605cc4a74df192b625cc4d79501133937a602e82a2843b1b0c7fa865d043937462e28ac89acb0ab41b68d6497972f2c9ea913c993742bc64d8362829f04b40a781769b9321143778da389c212ca6c7cb5707725d5c4614d879362262c8fd89f89adf372c96688c30ffa443417b83bf131935967be8bf297af4a0c5eb83629aab286ca308732960327cc4d8898b133e3eb461a8b011aa9357637b86f913a50ffe15c83fe9ab7128423595428f53182c3d44d5593620db47ff8f4d2d1e25725ebc2bb17ad350e3f88c01139d34d61bf831917fe336a688c4a12165341e6ed89d909ba2732681c383206530965df8c25260933f601892a096531b0c5944ce399fe1c3a670c4a313753346b268426996f057c2994c7f88f2273a637d3830d99309e0218aed1b1d1176230845d0cba110c35345338a66005c29b4c0f888a143a603c4dd14b12f6e7ef8d16978b19142884bc18a96169c2ba4bad814e270424e83f7170a38c40d58ba988d6224a5d1c5bd093a492a072c0a7065e128492e80e487db0fb48754a89ad0e22d21f6ca8904fe3eb44d8832d1316273c198895d07da267a544c32d0d860cc418089db0dca262c15689b112ba273c0b9894309ba4b9c4fc93b115a220d456587610a3a2b743bb885313e6360cb548bff2c511e463618c2687b726c44cf898b06da0eb459740c9936225741868173016e2504af889f307b603244cf8c372ce220043fe8521160a206406696a925321e443bf801e819357c44f9895d02e60e5c13f85012ab21c9c5448b9d065a1b844ba90352532021c40c87a701912e7615982e3234a029c12a8042951309fc1cb85010e4e11a42218f3909190f6eaf883ab1f5a0acc8d78af3072e09fc07e81050a0211a41ed968515121c9c2688a1f04964ed431e8e3308860b84370848c972b276c7598b7989c21dd25bbc9b11062273c4ed8eb316e713743ba4b6d810e2d04064907d0fd12d064ed827f08d2027c93f8892967f2e643468726965f262cb7a895d0ffa20647154ab19cc62d84a354aa187060a548b083e895370e0c1dc8c77047622ec3f887fd0eee0b0c8ab910c9523005c4c94a538ffa08ea51ac1870d6e1aec2c84a1d8a9a3ee42bd81b3035648ac21b804293f70ee48e18c2291e3279488e889b161a4f3a09ec13f027a0be2448c9e7130a1bdc0a1488d91321306561873516aa126c179888a8247145c00b888d0a2e005c09189f913ea4e444d791232599048e2608517002e23c4448801727a2155c28b87672bf627f40918adb2659048e4fe8dcb1f5a26c44cf898b0d9a226c44c88a5161e201c514877702460bda478c4c1002e1d9cb4d44c18a2e005c260888d93e627bc4f389ab0dee21be8918b568983145c00b886f0a2e005c260888d11e2278468e932b2246269a478c599112327dc773899a911b005c9e88517111a27844f28d1d134e0c3c6a5488d802e145c478888d0a2e224400b939e91e327b44f486c9158a4cb2471d1e726a5236e0b58b4117f1223644889f68983005c3b38517296613043918397111a236c6e889e891b7236c4f089e5263a475246dc59913ee261c64686f72db1227637b8d4a8983005c2608a450062092c9ad8366911b4e8c446889d191a224446189e1134e2bf4611489d93d226a46118ac5244122462fb8df7191922369d18d1d1f12191c1dc89e92b5e308c44d88a5161a1ddc8e5486f93f227d44f589af191a505c5628c228fff252c15891248ff30c344ac47e18c3e2a6c35247b1836615da3b9c6c50ee51cde2d490a68dc72264514903c8c7f252460089768c5f06bc551457f800a001c44845358c1e4482204cb0d180d101e0d596b4868716d44df4235929608b6b4b89a0825f5a5c4dd40ad9f0a26ea038c5b908c5014620386ce802f014409786651be6005a025c33d08e620ac4178a29116a1c2c5d19536802f005c0288831009601c4097881d0d8219940569747079a43741d58551045a16c42c681bf06864e24269941908421af423681c7030a05f42f685f50c8600f412b8cb11062372c2a8889d0a6a42d42049475046a1fec3ff4535935e26344d389632bd225e2204d0b5081222d4bb644098ffa1f821a1ccd12bca1dbc2f6422d815a005c02886c100e204bc3328751106220741d585510b9a5d1c02584b11b0e0f340a980610b1616cc36e86df2276237401394a101c600240c2817d255e0cf42f68d6f084226fc321822d134213c47248b3e825f15fc00b8051025e152c2d28831015a4f2403897470d820d0c31784090d7a4d3c31f853509b655d4b1c80e70dc65c0c4d146e39a7651d42a587370bf2202a29ac01700a202b40389747025e16942bf83430c5e102435e854b0d824d3c31f88310a6a17d42bb819103561b8c4d189af13522eac4d546e3a7921cdca0190ad293a22d229ac051002e20c405693c90dc614d44d146e3802e) (ReplayFast.packedGroup 6 0x30b4159883105c6021c7ae8e3318d63eb219ec791022e3bfc169833d13625cfc62889a50dde20ec41888c31cc50cf619e895d2d7a273a19ecc9d0f4620bc7ee894e822f483c47b80250b562f0c76b950f0f223bfc08b8eb3269a12c493085170a3e26c44ae8a7d1edd045e90787911dfe0754169811713621dd44ae42d3867a256a08bc5ab0d86075477f87910dce483c47b802517863b5ca8782bf0dde34a476885430a823a544608ae50e1e1c2c1b58117085a0b4c577817312920acc171809f11090b4e169833b24d13a567318b251d2a2eb423492610772385c7cf8551020a5e1a74acd4f18a134a637781d5048616ac361885310a22b9456193d3164a2eec7ae8ac697871b1c0ea90291dfe1e4490788f7178634a44d889f91b932e544ae4d299a522d1a58ecb1d1a9d34a675991d718a226fc69e8bb2993b230c5d94c519b9226ba5e1c5ab0f223bfc0ea824317861914628433d867a26ba62ece9d136227e44ae899f1c925d9a628c8fb18a2154c1f08893112e21dc28f8ea098a311a447d86c318a25d225e1c8fb0d86162c17fc553280e450cbca42cd9d2a27e20eac6c303aa0cb43c885ab15925b4416684a11a0e20c4a3a82ff175327e49a68ee6969f1ae45a0c46d141e5d2217fc6c30b56075456482cd0942090c19687911a0e20c4a3a82b12da259f4ac188752acd0b362d581d52da20cb43c882cd05fe2d044188d0696831b0c19684db2eea545c0128ed7169e2d044d784e1134a11a45348f9e969f136c4ad84e112a229a44424b4189b60cf42708a7d162b147c3d14a7d97522d044ed8bc3225d1e8e6cf8bb2867b27e49a68d2885ff0b342d586c303aa5b4419687911d3a0cf4bba82ff004a3b5a19ec33d28ea13c44ad89af269a59c217fc6c30b56358c19687912da25dd401282d305fe27e47b7895c85ff4e5c17f895b129245945ac84e10562230453e895085ff4e5c28f8c5c85a7252c4d8898d016e390446187fd0f463f92166c5ab0d860754b68832d0f22358c28b8e79059a26bc4a589b109e21bbc05b89a32eea009476b82d31d3a398c4c688c305621ff417f87a3837e5bfc28842cd9cf216ac36181d52da20cb43c882cd13f22574278830d139e5dd40128ed705a63a74b0e899e859b5b442988517065a1e441668b57272e4e44418953305a50b36b6886c30b560cb43c8824311822b94166895312b613c44a79775004a3b5c169894906e6305cac1895485a714c423482b3169e3962166c8c3107632720eac4db0b562c547b981d51ae24a8c4df80170d8e3eba0eac4db1ee60b348148301065e0b4c4ad897303aa26ba17ecac31a9d07564fc817307724d3461780b705ae2c9440a87a311860fbc06687fd03aa0bf2169c4db059a40a41978f7309c20b4c8eb8eb313b625445d68f3685a7136c58a82cd09c20b4c8149195162616ac36184690922123404f95831b86154c34ac58b0d2a10626e1d3351cb24eb2169d029065e0b4c2348491091a370c04f95831cb25024a3e4dc388d2314615a934485a7276c62889a4859b136c58a8f73093a0b3416989bf093a27042708cd909421bbc6e1894b12c6269418880b70a3e11a47cf8e63131a3ec646187fd1e4d3e7e1599345113d370e24e84a118a31bbc5ac851f118620eca3642d3962a12742d586c309b63dcc12182d296ef52544d842d389b60b4c35c85510aa606dc02083fd092a027c44b8e592a264362169c59102fa4402166c2430b561b0c16686e116ee0b7c1698253257e1f263e4859096ef2c5412182cd0dc223ec1b584a10b561b0c26d8f7318a2021c5bb8f9f0aa60f84449889f10ee17fc1dc8dc29f3f16ac3618b15059a1b8462882d508fa1afa5bbc95b135e27e41868b7698a30b9498082b522010b361b58b15093a090c2d586c30dce0b6c1668f9f1ebe314402095df2c7d3e7e58a84db1ee61254897902b09421b1c7cf8faf89c22d1a7cfc95b135e27e4919883698a33144b864f738ec24a5258ac23509b6005c3af91f71a0d1ac64ad89af13f227640b9851b162a353a11ac2430d6220c47598f731f3e08d48eb8faf12ba5a5c4e04faf9a0e2d64461882f1f5e11cc4a74faf918e215c4608ae5118620ec4178d07048616ac361832f2d2e009c24d8543016205947ae80db010e11e44e68fad938a2eec4e34f9f8d6220c41218f731a0e3acc0628775135e26c44d28dc9ae7e20ec6e44f7385661d848c683970e422c2ca0e812927f53d5e0df8bc48d631ac4b4b8f572be21e441808f731d663a747cf8991131a2dcc4c94f9f9dca1ffc7cdceb32ce13dce74e895d1292254415891bc9eaf1ac4b4b833d1eae25744a4894b12b6147cb3b4f579d3a3d5c4fc89b11edf267c72a8d2f0562456a7abd3970a3e3cde6cf8b248d63090c2d586c30d620cbc3c88f3713f2273c2788ed89e6f4e5c74e851f164a23045728f5d1ddb559c773899c8d6316ac36184a714f640a41808e9d1eba4e444e0851f164a230c41d86b127d53b664d8899f26822c9c5774cab8aa632aa757c36706c205648af4ea587560d8474e46b19d3a4f4415886b10fbe200c4618e7b037e14443228d549d3b3eb4a5394609cf73ac4a1682fc9cdb002415a846f2689394673689f89c9f149439d4e3393a227642ff89d29bfb369c17e4df193622574b38899e97cf1ccc3988525175b0ee44d242438d86)) (q (ReplayFast.packedGroup 6 0x22943bb8639114e1a6c2ab81d3002e073c409801500661c9c916857f1bce361431e8e67251210a40c8884f171607f48a9830102e645cc1f58371259d39866da81071f9a001c002890b0016014496a8f730d92226c586855700823984a794db5820e3f3400380051216002c02892d51ee61b2444c8b550c72229c34d8017125635dc6da8fe3035a2e2c68f91529b6b001c0028639114e35dc0838fcd00de242c005805125aa3dcc36488a50eee226c4038b0f03a6005c4958db51e6a1c5c7f3884f0e02407a7f3c05125aa001c00282ad002e18e44538509084a142c0848d77020e3f34485800b1256515c2bf8fe58dfa3e9279acdb500a24b540038005020e3f34485800b1ee61b2444d8b0d0aae1c84730c5f51cc136d602892d5000e001431c88a71aee1c6c1cc83cd0d8a14cc3aa490b800e001431c88a700a24b542ab801500661d749528b9924b6242c6bb824f1e6a0802485c05125aa001c0028639114e1d749528fe3055a01bc0838fcd0636005c495927b109e225e3808ed28c73014496a8017125613740838fcd192e01ba0e9c3ab00a24b5400b8007000a18e444b890b2b423f8c00380051b6a2bcc0e9810902522faa485c05125aa005c495803312161bf476c490b855a01bc08390431f9918e6ad0806f020e3f3474a889b15ca014496a801712561bcc1d58007000a18e46da890b175d36d600380051fc6446cb578109007a0e546da463980a218e496a4fdd8a4a05127e7c31b04753a5e31395a480a3041c7e6806f00663f743228e97061e014274bcfdd0c8a1cac003800511322b0c7f2851f28ee3f9c37c86f7108e15fc74b86b30d6a37ec29991549d2f3f9c7ee86f70afe001400380331d2e3f3a7f3c89915862d640374fe598ca147c377889915862d5c0374fdd8a3e041c7e6806f22463f56910806e9f9f370c9ef4fc9964a150c1e281749f8b34843664fb589ba2b427b9c1071f9a00cc2cb859929f2152c7b7c6c50b213cd62e390ca9b8716bc6494a7b8fca126a2e1c8d50a4a3cd2083c107000e001400a90cb0b625bf403785c3002e24ac00380052196127445384dd0946454c339c5190ee9170e8658007000a041c36185b10ce508762738ca2820f001c00280152196170c0378533043a1274951841725aa0f541f98a7b108e11a4bbe8f6f020e370a7b7c007000a005468b85010916319489b8b1522a5041e2348007000a204c5cd8491024a021c9b0810729fa3dbc6324a7b800e001410e90cb0b86005424e806f25464b5420c84571a9e231c42b8cc714f50876865806f043a128c8a982d71ee508760038005002a432c2e1821d18a50b5e05b82d7240636527d0c2ad1f413ebe6518d4e9f5b0ab46314f73a02a4b5253dca7b112d3dbe7f18d0387720c0c1568d029e6f0eac8a74ed980c215fa74acc7d00dd3886002800725aa3374427806f07aa2d5c37786f9112e4c544234e178b4e14426fdc03d043648e26ddcbf92d525ac41f84d299a521ba211ac2351a6f0cb408b46b19a0e1ac2694c6eb0b8a1d92650d1d7272249842a886532821327665086cc98cf273c27889f898bb0eac94c4bbbadb22d5a5b6cd85181d2ba6361854b1be629f6918859094e71adc35a80a72311240e22082e7283a122c2874893929239ec16b87fd11862c9243bc6b729591e8e68a86c88f232ba4365433d9252005c4a04275867a1c1408b832f065a0c0412182750a2e5d1c11a89b112ba40ac0b980b71d661a541598b6d1c2e4d142a888932aa229cc02093a08d2b267c1588c5c84eb0cf408b832f065a07542d5869512ba1d7c32d87911172215c2a084570a224b4413a86aa8f23045c19785ab0486254c0ea86c317763d744aa4695867a07542d586951362005c3af865b016e144c4d287e90a8220e422b8ae50d4617d46d6469583aa1dd2289d06d10a90f8672880171c650cf608b832f0486147c19e89a70f46254a19ec72b022e0cb43828235067a12743779195065e0c040ea85ab0d861e443878bbb06d621dc46188c70ffa215c34a85510ca616340df83e11d3a39ea1f0c49d1626045c8ca832d048616ac361851307c11a5644285428a270acc004809f08d629f424984911cba110401e851287c30f8434a48778e6a1cc473186a1075619142a88ea311fa240a3c8c8b910ae36ec69b433d8b56090c0ea8117065a1cac11a833d0f22319c43b855305661cac3618e17205616440c2858b0c8a3abc1b58cea98cf11ac63385511c2d319e4db89b518ce31ae6a789a098cf545446048778b561b0c12181d5022e0cb43958235067a1e4443b9748913f347c4a9487787c2211c43b889f0bfe48323c8c2b30dde11a470b93450f222304572870f06d629f41f08bbb10ed29f6aa88cd88f2311a470b855105664d14377879107560ee4a478ac7134e37ec7cf479188d21cd439985170c8a510c17f809f2aa23884a6e433d867a075412185ab0d8629f219ec72b1d3a1bbc5ad41179dfe045c19e87910a3e273a3c8c7911dfe0cf49a681d518ce147c4d890df133d319e19e81171dfe31464188eb2978720c44ed4885ab6a26a219ec791067a5a5c4df8791022e3bfc0ea8885139e3b6423988311056475c63389da910b045c3778885116a22bc4178ac31fba5aca442c5ab0d86090c0ea888514fb3d7459d48858b561b0c37781d504861e4408b870f06d6) (ReplayFast.packedGroup 6 0x39863e288989c4323047114e039c462ad446a4db58df61c0466cc9b1002e26922bfc6f90a3e336446387310afe191480c4d018ede17ca66cc51f1346137437c8f0c9963208445745c18656170485c91a10d6e0adcba44c658e6209bc39a4b918aea12145c84a778a9a1884495c71f0aea242e2208b6a8cf319e41f848e58be217b42288424914f269cb398994890343ec3a984530ea911be6bb8481252508b6159839706ce159401e80410496143c5f5421798ca1d6c47d8eb3042e24ac1598397045a229c472846f134a152c91b808319de0eac7118ab52e7d239610b8c6505660e5c235809f19b20b8c0d986e11aee1242237c397056624ac632875b042e23ec75988a711ca0b8cb088cef075611ba472c3970566319410b822d2da6002436f8ae8914f276c48589b0845b31943ad88fb1d66085c3b0892b05660e5c11688e50756229c4ed890b92ba242c5b989ce921711ac04f82e30dc2124426d877491f7085c0048c650eb609fc2348dc714d24724a6e8e031ec9239610b800905660e5c579807528163972453ceb3114e11be23782d712a1229e00482b308d6027c66c82e31cba0cb4370804104aa091c8b184911d5e039c07f84db07aa017421285ef109e229c3ba8956914f1bdc62188c1119220f43bb88a7096e25a2453cf332532254a427c77512a911be37c8e231186230441d883d09363b046d3421798ca1d8449582b3072e085c5f588a708de213c17188e50155213e632846f114e20c410b8beb0ec21d6c49582b3072e0cb442782e719622396b088d8506ce088c472484f85660e5c12a8a2f036e46bc1b38eaf109e060c0ac803f1b0a0f542f9805d084911be47d821717d618dc31083970566229c4188c65125658442b28d010daa11bc53b48fb9ad606ac47248a7842e2fac6328397114e2bb431a80a7173a35ac3708573092d229e485821717d631943b082b3072e36d47108e611d2a229c021863d014e088c72e48a798ca24ac221843f2a46229c01188fb0dbe106a74acc6517d61d8474a863d0886548c24688a70d721ad447d86df0b213a5650f8627014e4852730c2b3072e09ec0c28de71cba029c50f4e2198ca1d84454892b05660e5c37086dd093a0b845ce802502fe28bc313822704f608126dacc651216085c5f587610eb60acc1cb91af06ce05646da82e3173a45b421c846909a24ed41ea4db585660d9c0ac91950dbe1b841ea805d2b7a36d4234841922da3d7c24b4db5891a1244221858e9217085c5f58c650ec21d6c49582b3072e010401e824b0c6e545c5ce91af06ce213c01186df0dc2040ca9183d507fa0174b7e421798ca1d6c15983971b8e3b844858d77042e2392485c90b0f7d31961cb87231b6a319400b8dc78a0209fa6dac3970e421c8c222806f0566002468b8f69008642a403a92569a2f00f40998e5c98cb0e5c3908723088a01bc1598ee1049635dc02187bf026605fc72e492b85660e5c19782e3012e0b848c788310142213c485c17f11cb015c02a8053020d213e159839711c9099623b89c2845b08b4132884f134923ee159839705c20b8c47d8a2f014e239694691ae914f0acc1cb832d252e4d1c1718b9d013e029c31390a9021201640ac8227235d09961cb875b13620994159846911ca0cb445382e291cb0e5c3ad89b104ca11a447286e111f63e7a472c469206a229e04f8f9e909f1d6c4d8894b0a361be44d0884f0eb626c43b089ab0566323439a857f13520eac54b96890d8616c457980832e91213e461883b1a3d15fe4d58c8d202d099615988311346269426e847310562b0c410912c846f28bc170406f85660e5c390872315722bb431b8129283a06ac2b240518c1236b200ac51b148d002e4db85f71371001e6e389c4800b0014a7c8015046e4b52002c007000a00cc00a92d500c215fc037800b1ee6041c7e6805111ca1b3a037c01504ca4b5200ac06f07720052423c59d29c1204e30383891ba518e63028c2c86e314d45184015820e3f3400a8c651d2a22645619218802b005403741fd8df2210200ac1071f9a0054a7b832503fa226456183710a3e3f521b8c007000a041c7e683710aa20ee400a94f7064a07f444c8ac30e56191498f86b71c46211c74b851f1c410dc601981071f9a0054a7b832503fa2264561857f0dee51fc32286470a224f7c2d690ca83fb041c3668fcc80a30054a7b810706263f3200ac03300a24b5400a94f903a71b140b6c5a907a1005603781071f9a0c3c02892d5002e24ac0038005002a319403781071f9a3a5444d8ae503fa1bcc707838503a647fc409870b09d61e143e0816d161a073c0cd856083fb0054632805125aa00cc2ff8ed882db226c3798f06802b041c7e68007000a074c02892d500de073c409890b00163dcc36488a11132220c5148db5002a0c6c156816d0e4e17d48a791051eee45320b6c05125aa001c002801500de041c7e6831b1216002c7b986c9114a1ddc44c8a2903a60dac1f483eb051e001c00282ad00de041c7e6831b03a6073c409914f027a453200ac1071f9a001c002890b0016014496a8f730d9222943bb8639114e1a6c00a8d171fc607f41b590bd085205b48a9832b014a52ec06d416d80de041c7e68007000a074c409832707d20fac0b68167222107f64858fe31cc20a946da81071f9a01bc00380050016014496a8f730d92))) (q (q (ReplayFast.packedGroup 6 0x1642009c01307e1447e2b58494a237449c22885eca20f088c2a6857521be449c45e51019ff62d4487fc2bb00a53de604980ce8caf195c32c800486e3206445a8f7923e20dc287cc957016e380a760c5c71d8143de1598366a1e70ac485d8eb09a8b351445a40118e662d8400850df8d7217b422885f0a1bb17b42f98439084942d63a887531abe058400250a38d72468c16d84910882124a849c2950b36077a847c4a1065e02940704d358b92129a628cc2513150cfe4d8829502e6276c7598ee50a86214c42d883d0eee12dc46f833f2531309610b8df101923aca5ebc5c913812c0626e89da8b9331444e788f7211e262c62889cf0b92127465489b106061d844f983310d86257405b8b011a6a548c81a83f3010e3fac61283ab17ad34d60b980b706060ab44ed8eb31a3e1dd441c883f1076138c58788030eee21548498f771a6a5482628d08f131611c4851833112ba26c40458c25016e3a746288ca4a14711c484790a304fe41441ed50a39d66428a847c32d211e3acc82880c8a11f0cb484750a388e2414484793b109ba276c13f83daa11f4144530c2171be11436418850d14c21d6c10b84db1d66428c9d890b5211e268a85aceb3216a328c71183b91ddd436641e8ac32259428e1989051136620c42868a610eb6136c85150d7935627547d789f2a14726844da8faf138142361b3836102b20f52662c5511b652986851908d0afe171466284db1062143410b8eef1062143410b84db14c2251c4bf82d71a3e262c41c8d71107a129c86b89830dfa12ca530c8310a1a136c1568c8912a23ebc5308ca9094e435c4aa86fd18c5435e30d86550e421a8c23092829ddf25e4644894a998b15fc1989184971f3314777457fa1464234418850d042e136c36185b316521b9419884a70afe43045c78a851dea19bc299815b2ea60ae4869cd252689432e6c28720971f0f2c1e480050cde311c9718b2108964bfc0f88b8f082943062d98efd8d86431a2bfc831276242d437c857f16ae3bf446050b592fe26948768950a1670f2c1e48004a14742344d189b309b61bb4847c775129d423628b8c5121031b043a88755050a0f2c3378004a0fb02740294cc3855a330a82dc52320b541d653480528197032c24d4b27a12e2c9c044506d8a962e1c2bb8443233d41ae111952ea0cf138467f8dac9e6f06fc79b4c4ba5860164625505f88d6014c35c889587ee225282ec5770aea06cc1fc8042a0b325743238954a0874dec0024e678b52399a80cd01913a12cd62a88b34a07b1c2c4fc50338cce40c6334800483db162c0f6859480ab025c02a502988da014a812c2b700a53d267a486cd223a0c544ab50198b3227527a4d40f0d99399e2a5924e9cb31aec15a82b721a538c63f789b69b7b191c4f7405793a2274c73389d480ab068c029c05300ae01540024d9f93ee25644eb899b0a4a367c66e4d69a3ae226c44c8ae515861c2c9334b358bb6162a34ec4ad092d013e4fb804f0bea186c4fc869d133e1dac80c889b15ca4e3a3b5c30f13611a76027861b13f237b430e85f50b5e194c2a889f7039e26c4187901911362b946d689db01fa1a743b585f3153e08847188383131653f472c83d48ed7186c4fc85f50c32154432989e513ee0c3c80c889b15ca36b44ed8899145237b4086867512821784988898b055a335c4758dcf09ea1daa34ec04f1bda186c2fa85510ca627dc4d8830f2032226c57288a50eee18747a485af0d3a2cd44fc8dad13b603f44d885f3153e08847188383131653f41ea8dbd00b635a234ec04f1bda186c4fc85f50aa2194c4fb89b1061e406444d8ae51b5a276c07e861d1e9216bc34e8b35153e38c41c1898b29fa5cbc72cc16109b21ad49a74e318e1a1c548f4957a966b1544329861b203222943bb889b15ca27e46f685f50bc238c407e931113160e0c66b83e909b6319c1d58b9b1d462cd472c50198d9a27da718c9f713b623d65e68dac809f3d242d786530aa227dc35186a513620a241878e3113f223d480a804e91eb26c44cf8e9d056223d4754404f8ca616bc7a486a50542010c71889f913ee26c4187829f05121a8c2a885ed0bd611247f4800501ea31f444d88a50eee36f480b836306d60fc40b991a912ba273c027967ea02f1adc7ae4dbd875605740a983e907de0e0c0b9898b12ba0cac0508dbc9c63194c2d78f490d4a0a84351855113ee17ac21980431c62162a7a4c5af0ca615442c589c113ee1d8c4d8830f0c36154432985ed0b5e38c480b895d004240641508dfb048e267c74e8f49056206fc80fca2d0d99406630d85eb008610d42198414a02f27dc187861b0bda405c393824926263f144ed501782e6186c2f584db086e010c1508dfb0d4e267c22b8c37227e1522718c9b1061e00f4718895d016e405c3938a451d66327280bc03f13620dac1cf92831d3a2cba718c03d007e26c418781cf1282405c4c58b811132229451487771eee4064393836b2506267c718800d2299406626d8d7714b2273a80bc03f217a557a80ac4330bd5402607b84d69fdb226c7f3c4e714ad28ae51586ce94c3597c5308f129fc7197c32e80049fab15448464fcd8e563acc75b82ad28b13e7e2a88e849ee727d467589f69e6b254c2cd89449e1b27442cd89689dc3278c2cd89729db327142cc89c89d833d248a04e9795b6337274ac17d0399) (ReplayFast.packedGroup 6 0xb5439384392a46128447d8feb297d23ee2b3952301523d8428082d508d21b8436994dd1c9a014a16ac5672a4612842808469015244c447d94dd05aa4d1402948fb8a0211a4a2a8feb1ae652fa34dc13104a60b7c1d0456781523d84280947d261240d436e86d30d36140423480a928fa40d424e903f09a23d843dc8533002e145c98484a10da61b8436e80e711f609dc53491e70ace0ff4393836b1ae64c040c88daf13da265c61489549b5f005c5348df1259a230440388a71b5e243c4cc4daf918621842fb856091f702a447d947d202240d234dc50108d20fe42a58591266e1afc0c380fb0d3523ee80895228133026402942bb88d2554a054cdaf11f614042348277002e47dc25086d3213644c4ab18feb276a439429b9071057602a48899203007a0d9466582268577140400482baa40702a488995aaa1371404234909aa3ef1404234848d21374c24082927f00a5371e4d486f7136131764c186f7131529a662e801727a220c4234939124fe371c02982bb88d2005c08282bb14d243949da853720e25aba6d7c0171b8e20c4b5f872309424a0cbaa968498bb1b1c67891d3207609dc10b875b213636bc4e9897f134a31742d9920f195225447df8fb5968e270a6d7ccf123a640ec3ad82170dfa260c4d4920312aa36bc2d98ca91f7e271c24e89b89b5f33c481d82170dfa260c8e989a92406255418c875b0d5e25b48fb89dd032e26e47da8daf093a271a901d1d320761d6c37e9202a41f0cc459452039f0a26e28f4c3cb0009144e28985469f7f1d6c7df4c5d92d2085c4bf91f713a241cc4338777134a1d6c36091e912a242843228c5d0ea547de3ad86c10b4a3b148f5d15515d147a67c289b4a07739cc81d89eaa3ab0d9ca9582269d8b4a046bb86371d89474e6ae89ed0dfa276a54dc2ad062e2a6a8e5c2ad07724ab283cd0791431471e4ae89b12c665ab28d3c98312f226148e38980a21344244a59789128d4426884831d0632258a884c9790646257a5b6cb6d03f5426e4ea86fd13cd40ee37e89d88cdb19ac33680049fe7071c8d34b019602273a7e6d6312c2e25e2781cb6f0ee605843ffc4810a651d863908d731e8518fe28d89c28b6f575c4e742778b5609da201c4dd1f5d09de31f876104ee4a5436186e70dca100c251833288071d843618277231a100c4e087610ffd100e3b08277252a18fc2db861b08064f84395918d2be6372c445897b131e259478189a09c3725dcb7d89788c7f1b0c31f4d63810a014a5cbcff3280d22c626b903b09a518fe2db876104ee1c8c8c68b970c364f44b1586e5252a0dac458849d0b9254443f6863f0a3e3b9a458c7610dca58ac25385b70ec209dc39188b10806471465cc46b188e014a5cbc76104ee46343ffc4811c3518fe31f89908d231ffc4c642778b6e18cc3b08d771ac61a445cb86c10ea61d4454682770a660a8c2868480972f16dc3198d77148a32e428686c3172e58ac7e641898a22162c0c481cc9ac716dc3198d77148a1b0c5cb8cb92c5614346b18fcd9d66472c7e68df09ac71b0c3b08d631c37198c32d8a8d8ea605843a84663800a14cc3318a8c9ac7387453a4d17933e0abc4c54cb98d862e5c3b086e70b6e2c2c09486331aee291419986e50dce345c6b186b90aa632e40294d638d7e349453e4d178d7616442c5828311b92e5e2db86331aee29142018031161628745cb4cf1a54e265c38089d2972f507468b818318752dae4d48d4f13a524ae19682e28b6f1b0c2db490ba852129a2dbc90b0ec21c7c39081350dce1b942db8301008642f4941824f0d4a386c322963f094612747a18f5d0cbe16444958b6b0d7e426c9a74b6b830e0af2495c1bf002e4f44004846d2212073474e85170b921cec46187fd1cf5242e3b0871f0e4204d435986b90dca16dc02190bd2506093c3528e1b2c7e12748e98f431eba3f8c32f94071fe644222dbc761026a0104284843d2e1a14346b183a088071d842db862b0806242c35986e70e3e1c8409a824f0086110421e8cf103e65c32485c62b0b6e1d8449546ad92161c7a201c62b0b6e1d843568403172e2daa8e5c98b128e25e44bf89770a4a59c2201c62b0b6e1d8435686b30dca1c7c390959f026a58fc021840304a633c28e3c6f70b3617dcae651c38b725b0a8ccc96d0bfe25aa8cac9bb1372406c8a543b1875e0ec41b792ca94fb29f42c547cd802e1d9cafd452f86160eb414a88510f9a2054b2c965508b214bc3be8a15003a07040ee40f981f2014a607c723181e1c82865c39f21953b36766851f002e262a869c18721a543f62a5832d03621cdc103825121f93a260508e88a1fb06c487e453d8a7a268204bc09700a5450e2de88ed0d661adc8b2912d073e450a8c9d4692c9a449a8c4cd252bc545ee0b08532a2e745cc28c89d4a2e7005c9a5516d8b7e31e27a1c71f1e861c828b4d41b0da1240e4818726a04b005c2874a1d856a4092000c06f0c42462c55c8001026a28728b3c09b00a5459631b87b0a2b72e5cb8651579d2a16428aacd251995454e2298532a28b1acc35b96b8a2870cbc95a4f318a9a1864798514185d20b8403b82b500a544fe28c9670a27b5a5cb245137a26e15344189283084a397c228850d296944de2a685f128d2233c941850d1cbd44b62de8c26a2531694b93418bae6a54ac0c590fea24b2cbc4d851218aa6)) (q (ReplayFast.packedGroup 6 0x43ac03d85b30d861b9400b8187042609f4080858a850f0f3c0b1427d8a2207c420c845f0ec90406080800484274e140c3c5b32f0a02042d986c321d60c0403d82d5010a11a400b8a6905a6162c35d869102020f540c3903f07fa13fc8e49490830f123424984db010e3fac64d946b1b9622d445788bb0fe21ff456187771b0e4cfca298d330bfe2f2a080c6910aa61aec03d8017010a0b4c16a846914d204040558161172e5abc6e5947d091a136cb28408589420cc4875408181020cc48288085030e16ccbc24187802e09fc03d8a69030e34dc6e582130a2e516497e4213802e09fc2d98287000a061c69b8dcb0d86311c9ec807b14d209f407384d309b63b0c109427da5fa3a7413e82e991822c92143c0170d8616cc13f807b14d2061c69b92fd03ee145c73188c115ca3bb2109d2fd1b96398cb28934c83ef02aca244085802e09fc03d8a690c8a061c69b92fd1aaa230457295670109061e00b827f00f629a44df93a7030e572c4d9408180f602040fb801704fe29a4afb95e72ace22d44578ac328a617fc109828720022642143cac3105e234c28f951a8427253c4a48947055e572a0fbc01704fe582a05ec9791f82262c79f8976815711b402d82128153285c1c1963119e902164ce8f711311020636185b318f234dc03d80170ec901ee054807b148a02ac0408085073a02f40d6832d26b20ba415b92c4817b02a413b801704fe29a40fb85b1017907de040807b0a0a02a413b86c3148a02141ce828714d2005c13f81f708024d1405e923f08ca113402e8c1e817b005c4e08187017907de00b8e58810301ec2828a4504ee1b0c00b85a50a9618dc0d4934f0d7e238c9a78cd100a6020426c40858152005c13f82ff03ee372c04241f7802e2f5a042c0ab002e09dc054827f03ee29a474e808483ef26ac4f99643133102ae0fb807b148a02ac1ce85670d7658bc348456780f62914055839d04ee02a43618287002e396435f40bd802e02f2143c6bd08da1efc0d38052815702ac13b80a9002e09fc4dc89c1050e26ac4cc934b1df62612143c6472bea25ea126c54b2dd502f605e898e83ef02ac00b80a904fe0cc4197937880f7005c054827f00f602ac4c78277015201ec0558a69002e09fc4e08187017b3a7404280bc830f0ac44c740bda6963b9a055c27701521b0c00b827f14d25a5cb478e9d1b964fb4a4380859d86224a03dc27701521b0c00b827f14d202ac1438e591d3a02f412685c9030e01ec07380750db20dac495407b94d2005c054827f04ee02ac0fb82870d86396474e80bd049a172423681871126230c41d807b09a6021428b80872e7e159c54546d99126230440386d9121e22c616b89488db3243c4c645679d3a1b642fb85669127452ca29424d81520a1c05e84a705a902f60548277015602f40fb82870d86005c72c846d001209fc44986dd0dc223e4a2a84a700460932449c023002e02a413f8277112616c46294187830e26aa449c9bb13823a744d089b713723ccc4b2407b815611b403d8e7909a50b56361919a850f02ac236828709a2145c13b80a9002e09fc5348dcb1be23b0c9664287802e02a413f81f704ee0a1cadf8e9d05aa4df41b587270bea0f6c36ccf631c1a159a16ac2770152005c13f8a691d3a524c89991250b6614440df851f2c6235ba143c4392c4107de055846d0d86152c35f808109ae134c4588f65007e44a205ec6c303ee16942a595fb2baa1b9c66880bd066507de38f872304ae09dc05486c3002e09fc0fd863d074a110c21f923f04ee02a400b80ab04fe11b438f872304ae591426b80e715fe145c1b58df1265a2304403890f131d061e4f989992986255a055c0a90d220b54361801704fe02ac2d2818715da07dc99b87270aee1afc1438d72830f02a405585a50d220b54361801704fe02f402986d923ce164426a81bf030e576c09281271d3a0b9c9f680b32212224c4c646d9802e09dc05585a50d861b6205ec5a50d8622b49a787b924ee1342055c27701521a4416a801704fe02ac05e8d850e4e049c26a93b500a652647f99132817b005c054827f04ee02ac34882d5017a44ca348c55300a502f605485b3002e09fc0fb86c316821afa055c2d504ee02a400b827f08ce02ac0fb80bd083a014a233c03f1b0a53ca05ec05305aa005c054827f03ee02ac36180bd0e460b8c17386df195502f605480ab05aa02f40548277002e09fc0fb93452526010c614933d0b621b0c2a9802314d205ec5048e9d253e309423384470e32580418082d90d22063c0df90f31125119e2338e7500b6321a614c2770152005c13f86c30aa63e5c02d91e7190d282600b8059276a321a2b3c2d712a910761968a0885ab09dc00b86c30ace0b5420e86d980a6154c9a94567802e09dc054827f0b62169461485672bee26e42fb89ba8acf30a42b3871f0dbe09dc05485a50b6616c4393836b002e1b0c13f8a69073e02ac0298e59257e0b940be85950c8a26847248c251aaa230c464883b0eee592c9bb85f70db130a62b3871f0dbe09dc05485a50b6616c439380170d8609fc53482ff073e02ac0298e59257e0b940be85951d3a19146128d55118620ecb2588fb9c1a26e22b3c27701521b0c21c82d50b66169431e8d8504ae1c8c36f95ef05ff09dc054801704fe44ca16ad5bf05fe3342054c50108d202a42b3913128aa) (q (ReplayFast.packedGroup 6 0x5c3df816119765b5429b44a59f7203f41d584a50f7f0dac36cc69106c5129630c826b01b6145c3108017025a04f423685f50e2a22d445788b915fa2b0c42b86d9130a262c37784f10d92129439847159ba6319c38a46d98c323ee413580db0c4204b409e846d021a17d428b87bf1ba622bc45c8ac310ae1b623dfc01718dd1b665e386ef0e62319436c8d3b17a2150c0a081748db313c436484a58cf61502236c0170bea25f44e7840f1ba622d457e8b811345103e1c189a2847b1b5c9698a9e827b036c7dc80fd0c4a04f2096c26b0c42186406d8fb901fa18944f889f5025a273409ec46924c2135c87285e10d2245ec1b4412d927a005c4fc89890a2e043409683090d9a226c44c88a3114a2c3c5618a2910ae1ddc146813d135e0dfc9108f5911b6285209ec2ad0a86150409e902306fe08f46618174825b145c49e801713f204b44d741c5a392014a096c31b0d9a22943bb88991586226c58783b9055a0a341f5917502d63e5206dc26b1f7203f400b86250c4217d42a694bd038a1a4423686d720d6088c1d5836b026a04c409684d309aa1ad42ed87bf135e27d49a6830f193a02c436c87bf05a6037c06d84a5081e162a3dfc7bf13ee22a69c186cd18ce34523dfc6ef2e6e520c4fe8e0e8db30c0419a81a5031e06fc36c86cd13ea261c4fb89ad127209fa36cc89b113228a436c939b13f11b665728acb1ba64d02236cfb901fa1a4431090750db2014c018813308da422a135cfb901fa189431191a30f7e41ac2f0826b20521362135cfb901fa188c8d182b32a5637bc13580048f7f153483b950884d7153400b826b0c460d64a7e46d9a7b25e02082c10500a51a4615c90fe8c6f368400245678b3a2f722afd2db25fd0b4633282d088cb0f146f0873886a322641a88ac318c9113605185030921104e2848d770c52517410c90df084905464f886f31aea005c4ea40c3814a0cbc250802701ca33b484781510826030c48282b707f2430cb0982e48827423c19784a119da05446ad80c2853f40fc7af85ea84270c2c109427f94a6453a0fbc30b055a0a7a0f9c7230a163da20ebc6f9177504be73283f70e2e2bb40518496815b04bc0f9847103ae02b44ef412f939204bc13f898483af26ac15f81f713e6128415681d708260c04361844d037e44343fe88c31a9e2d644ea8a6908d24402226c54b0b4a061a0ebc1f7290e27ca056c1f7139202b44f889ab010a25bc4f982ad249a075c1b582a5237a2752152c4a100f6140481a80a32a95075e1568317032e336c95687f30fda2994514914f03ae157a13fc471057e07dc4f9948704fe275426e90d6815b02b40fb9056853f065c05e429b8a3e20ac565882f1586214c6c08d7f1f9107de0fb80ac84fb0ab47d442798d8615443328b6f0ee63c0c54683c9208614cc2278a9e840b1b0c7968d970b4a152c7c384a115d23d042c841f7802e1d6c4d581f713aa27c427086f3040a02144b78279116a1fc44dd9697130a0e0cb6f8cdb010e06440cb8b8513bd09e65d7870f130a0dac197918e84270e0c1568cf6840b27544f884e10a32272423986f318d107de670875b13e226ac4cc801713aa138437981f3055e2ebc45a88bb0fe21ff43bb81f713be104c1808581280107de00b89d50eb627c437989ab09c226640f98baf116a1fc441788f312de021423989c883e704bc4c24101965a0b0a05ec23b07063802054c1612375027e05290ee80330cb42348a07094202948d886b7279635641724013813e014a008c08100f6005c53485b3010a040424e8025002234dc1968ed7274e004c1b589c1137e1c3453f88ae8027014c15b8d56802302040428101093a00942d986c300f6005c534821322423f3416982050dc202a405e8201051200444d8895d13160bfc1c1817300250046054802504020a7c89082a1044e498400b82d31f9a11a400880191c4e164435d908d1b9607cc81f8fd7092a145c0438e631562230c46487090fe21ddc1628e1a83e71ee40ddcfe30a21006693084690031004601282010542498423480110033010c2c8869107fa0062008c02504020a7c71380170b221aec8468ea5178a0044a1689771632263205ec1f32e6606ec020963e8153005c1699121004a4e9c13c8201032222ac92d81bb0082164435d81f7211a372c05e80a9134107de00b93b505a61aec1fe8ea52ac607dc28884db0c8a2d8a13cc27d054a09e4288427d91524e9c00b82d31f9a010414d824f0b221aec1fe908d1d4a372cb1d80bd03ee224c5e588c1010e2b9489784db04e108162d986c3165208143b242138202020404281bf00f6005c169827d12f2084c4c5427d802e01ec1698a691f9a09f422689b1123a26a44a5851f016e470491387830ffa230c6bf444d80f6005c534844d0ff61ff457288c316b20bfa226c2ad244e44346884205840a080c89082a1037509f600b807b14d209f420c844d13f20bfc6889222889b0ab468589af129602dc6268cbd244d10664bc83b9131509f60fb8cbf055a25e44c48213962a251a0fbc9b1131627e41c18b2e8203040432280810b661b0c37282d5010a01ec00b8a6905a61d947f1801708d207dc28b815b04fa084c26d923485ff26c44c58e51142d09f64578ac32d4e47044ae42138e161c3ca4f8e511d4238f2055c4690156136499a92e4830f1b0c2c841018102) (ReplayFast.packedGroup 6 0x264447b83010e560214b4b896112ee372c74e82951ab219f44c8808512c20a54382891910960fbc1f4853b06d60dfc1528a311d6e28540e08cc09097206440a87fd158644346a781c1109535665fc88190ffa3dda673c17d036919f626d847109ba13bc2799475132619f44c7477d8a465a6233ec98d04ee005c4cf89990d86246433e89951ab20314b4b968f20a225dc9f1896106020a542cd8b2906d60dfc3938a310bea1df42ad801d19ce219a6acc017133e355e458898c8cfb16c44c6807b0aa209dc00b899f13321b0c72f867d2c9e0dac6ab968f1161355e4bb8191131a005c4cf8961052a2ca25d1c5bd16552ade5d18ab699fb07cc67e918a9a671464273856f00a134c625086ea99e33d5450b4c6f98de33c268ac99d08da005c6df4d118b6a0b42685ceb7272e1bec4cc872b27a21b1c68585012685342e2fa804b23b22652425c78d109613f2680cb5505391026204889a95232a444cf426384c61e3267bca1d05cd33d674781ab021133b60438d6299c313e44164cd18c1a06645134cc3877a35f2650c64b07761cca643c31b141a2b9c50c4c0d981a230a0a0c5230282150a134c26924d131be00b93d0989b166c14a8bf915d607e43c687a9148130a67dc905c984b14648334c1f802612525e5cd3d228d2f163ad8de2972b042435f4b638d5e051213fc30304fd2d3e395970482eb1c140ba4b41855a5da259ed3712e112cbe39596a6965b1c14ab34b298606472a58ccb1517292a8618b8aa095ff0c0c6b247a389e21e8a574c2b11ff92ac6650846c87db005c1f64a8b80a65d4a226d0292811104e234844c81ff03fc209441d856a1072235c6531f3d03feae7902880a703fc029407780ee014a041c08300a501f603e805280f301e4029410988d6014a03ac07500a50026004810894ff255c4a589451e5e252253dc4dd2ca5149e293911494cb14644ec4943934a250c4a84a5392fe1f744c94a35815a255a400c9d90e9a256c40080b70a4a29ea504c6910d7d24ae07c8362924748cc4fc490582a604da47ec9af02e6256a469cc45134102fe8dc80be915726d44a689a1115313843394537875a4b1a15ece4912960c444b142b7929a1dd44d0426ba482263a09ec9cd138626444a792c7134501fe03f8052813b23f4029409ba1f22752025c0db013a026c361813d0a9a34c42d280170c42186423686230bea1d948b682050dce0c0402982b5035637cc322804a82eb51d48ed9669134504f62a6846911fa22a204dc13d002e027406d8fb90bea026c4fb899b0a3e33744608ae52422272c7dd94aa8137005c30c80db0962026c4f9899f067a48f44d8409b813a005c31080db08da18947dc85f50a9a026c07d8e0f18360dac4c8846924c252ac539856d281a24aa07dc30f1319026e30c817506020c3c3df809d04d61b242cb91a1013643a4457409b813a005c31080db08da3ee42fa870d0e160dac26d805301f60adc04d9539026d09ae44d889915ca2b0c1e08cdd123a416a0bac5f5002e188430c80db08da1b3444d8ae50e16136c44c8a291586383c1b5809d1f72153415883bf1d2e286c17b8de1037e05d4a558a730ada16420bacd3b1836249482d413d802e188406d89f913ea2674469830f135d027600b862101b604f404e93f2827b153409e84690c4a036c93080171f721b0c2d286bf124628d415e80fb297a241429b409d8c4204f431280db24c2005c7dc85f5013a028c5f6898f04d653240ba426b93ee147c13541758d9a2cf4805409d802e036c310861908da3ee408685f5013a4fb49fb80b3290e3a6448c897712c22404707889b11320e245728ac30e1635fc8f18fc2813b189409e926101b6188c310854d22f2027451a81a5038e2e1c0c783f70bc212b4a48409d8c4a04f493084691f72014c04e8495206e124209ec621002e036c2fa8175027a22aa503c7651e5922ae23689f9269a510439a8cbd0e9904f609e899f18ce273c4ae9635131504f623688ab09e2147c09e48ab8a3e1c2c45c8857115e2b0c45a813d1f0239da0bac1750c42186406d88ab11b7005c46d896f8eca3e1246dc01727ed22ae45580db11b524ae8dd89238846199c680859091b7005c9bc48ab82ea005c31080db08da22ac46d89f9133a0abc9a694411df124167dc90090bb637ca46dc621002e036c23685f5124622d4417934111b6272c361968f1365236e2fa862101b6005c2368923115e2b0c46d899b19ba005ca4148e3a30e18da46dc5f50c42036c00b846d0c4618948bc854d0d862d3c35f82ab2b9522ae4c386c30cf75a3c4bd4175802e188430c80db1f7204342fa88ab130a262c4c4897712fa245490884f1183622d445788b915fa2b0c42b86c907823fe418a923d143605d433d85489157005c31080db115626744fc830911a74d3474b48ab802e036c2fa88ab133e26441848c1a915717d41848b3c9153578c02947bf861e26aa2dbc0fb00a512968d0916705c511b6b3e8e55133909ae4fa898713ee09ac4cd413d932225f44e785b7027909ae1df813d86f25cda06dc0db027a20c2096c59f12e9036e00b80db0a2e17d4096813d04d627dc4e592110dde22bc561801713ee4f9c39a426b827a04b400b862104d6036c28b8fb90bea11b425287bf2e6e22a23dfc0170a2e17d43df93830dde1cd44608ae524211efe07e836b20d6))))) (q (q (q (ReplayFast.packedGroup 6 0x23144648b2911061ddc1bf8c4c9cef275432389d2981739dc6054e75946a3b0c4ea4c0b8b6216942d98c0b0c8a396c360875b151a28942cb8a690a6639d47474eed946a27544c28ec3acce347a747c9bb12ca26dc005827d12f532d64bf89471a3e32d45314e758d821d6c10b84809817302c73a8e779cee16c4ba84e778b6226e2605c5b1137e16942d8859714d226ec4da8c0b136d03964d284e1135d027e19784a101ca027a605c4e1181539d600b8e5b8b62270272cc5a51de1393632985ec9c93459c6b14e478aae1b1c0278e9294d729aca9584d309ae386e227800494d7040c5354de38a521e326e2ca1d05c9336628c851f19b136be41886c3265d368636b8ea311a2040c8184d6588d253f4a99842109fe041426b4c358a3e26c2539c6911fc1289e51389fd9aee0e744fe4a2799ea289c57680a7073e12542b98cf6944f29cc51395bb14ff153c0094a7399ea1254513c3f7134127f66bb81b319ee35dc24589fc866f3b1415983371aee140438b81b312060b9c4fed5c900250cde1598cf517d62bb431a80a714e64e8488f86be83ff183451340c79a7e226c5878bf1032227f444c8a290676372c1b682c5114a1ddc3638337075a30d45f98d672a3e031c0df828914fe07fc2da91029a43355c4c389471aca348469f4d65928e25e44bf801705ae262a6abc3331aad356e41881189aaf25e44a3897b0d8616c447b86e712fa0b5c766898b2d7a1d6c4c44cf3835e08025fec9f9136227944f9907912e90d96125836497df1a441b04bb1850a2ec25d9c60923b52e5e02e805923752d3e0df8d40962b254404589c2954f33cc8a345878cc247a477a43e18656027a03fc07f00f203821bcc3bd2e4502069ee8aa70e0a0f84a1785870022466472380810cb639441bc91591ab52a9e3828e470102196c728864507c250bc5348bee8b0f1c1471993dd0e0a391c040865b1ca219141f0942f14d20ee439988c115ca0de46ad838322b22df455391991aca02146ab43798e0a391c1f08275285d020638293dd06f239440408b151aad0bf60828d6281031c141f0942f0102391c1bc8e5127ba16ac36180851a62466419785871ab5020638283e1285e391c9ee83791ca2359411a8081169e38cc17e88ae962712845894b8f866646121bcce470e0a0f84a1785ab0d8617d43af86a31676212c1bc8d5b16ce36846ab4b3b8ebe1b0c840844b21690f869ee870518fa226456183e1176639421f0c3e106761c149ee8c7d1146215c44c8b55113620f45728b97002e40ec71984e10e1e547412083870a321fa42a18b8f096d0f8638293dd18fa2264561889b15ca0c3c6378b3b17fa13841f04bfd9b5e0ac41df86cd113622645728a29221e2ff26bac4e717712ff66378735172e391c33a85231aea00a449d8bfd173d36be4cb8bfd8bfe26525cbc6130c0a27725c1cfe32c1d2cc641884691b890de61bc82bf17062cc41bcc70506f22e5c728437986f20abc19d8705002e38cc55f88b518de1f7a5cbc51f172e1c1427080111c652e5e70f93dc9707391c36085ab170609dc5cb897304ee278c13b89af04ee262419d88f317fa1fb25cbc54b1b5e355c5cb875f0166030c11a4b978a9636bc6ab833b0b561b0c5b39185162602cc06b865b2e8e38fc2408511172e01326d7c54b1b4350949ee4d97997a3902040c017046a20c40408d7d816604626bacd6f13ba1854b8a4d6f8c0e17fcb89452b8a5647d26b2c9c70bfe27126add70b1301355e4aa85ff12a5159e15883130acd30c62d6845f0d45300e45a88af15fa2b0c36687350a36275a569c5410a8610b4601496197b21ea483f47b587723f3a294c529077a1cd207dc11901f6266a33ed1a910a5084e0c8810082331ed44c6867d023225dcb4b898e82333c1410989910d8630c44ce898d057e046437586e506621d6c4cf8faf132601ec2a8898f12c23c2c803866922ad258610989910232212c4cc8961057e26549f1859b15a530c610981190e0a345415f93990e1e22d441784731321212e13b899d109609d44bb484b931a09dc68a899d0426264408c8c31175d084e4c682130cf90a962d2849d2025084e0428961109625dc08c8dcb060a263c4c682a5133a34541099783273226545a4c08702022a460c88b84854b263c4c68eb50eb6267c152812f9d6a128409742a5877202144b0827713320a544258977060a372c48c899527c62ca41b5837f054a264c75b8d4f0a3623144648cc111061ddc0e08c4c9097212c465c08501875a5c06148b1876e059c1f7484b931a19f64a4811905ae19cc54841d59cb6004a08cc67d1322212c08c899904ee26742708993002e267c33e899108d207544bb84db123212440438d031319212e24e898e8233356c4cf81191096137c4c9867d132213d44ce8f6111621c641528d56916319f44c886c31ab6267c08c884b09ea267426f899300f615444c6842f0852136c39394f306d625dc74e88b112c20a545a488cb132a06fc2d285909163267c04288b0823319f44c886c309ee138c08c811f023a26744c9846900f626342a886bf0556287474e897706063df41f54d5b8cfa264400b899309c226743ad8d5a9097212c4c64d5b9d6a263a425c72b0cea19f44c886c3131e16c424e86e50eca212c4584d59852a05cc443888910ae1ddc2a388df25320dfcb4e484b8cfa) (ReplayFast.packedGroup 6 0x100636180c906e2154420086bf01661a4408c44018902042435e89c106e215444ba80c913e610043bc85b10d8602cc08c822305021c6494188bd07e65d32240c9cf13e603244c5897513ca120406293ed1062276c7598b01174a26c48b582ad12ea0a5418b8197103221545fc85432cb211645fe837f07ba07e40e08b0921252ff64ba859b13620a5418b89411e9a295c1da87cf0f1a5a92240c9f3136212044c547799362262c75a8f85090325743bc883102320db46a188191da91006064898b138227e43b28bfd1d6a2982064c9c12d2e302c064840104ea1202064c9c12d2e302c50e85511b5e032434a4c0b92ba26c47598b191be2085c4fc4a6194c239525e2ccfb13152f0e0ac800896930acc2aa90a300260b9a55bc09d04462ad651f906a807727644d289690c1200ea553caa70d110a061b08eaf211a0a042c64a8f80821114b86484b894616f46b889b11096246e121898a909716f46b8827706060e0c48d96a31e620fdc0c88c67155a04044258a619062475a48dc38304ee29a44f682cd18ce5a3400742cd9236136c1668469201d246e1c1830316925e0a46dc6c710625a5c46d43d180f60dc40b38a69123626d44d285bd062e2eb41568cbf037e1b0c1e8491b89ba0dc428d816714d22f2a1b8c40113160dc44578a691a1d10061b888b710e227b44f9816714d210048d589e48803270448d84710802129a48dc6c311da257448d8371116a20ec7598c7a9237120454483708ddb0cb471b437186e2273c20086ed094e2702376c9ed13e60dc420089f90bf2059c4f2805113b600444ba859b0ab221745478a94894f1d9455b4401939e01ec4f6816717ae27cc4ba89b11d6610044c590a113ca270447b812f0665100610b80c31be10dc64f68e5b06e210044e0816713e627b437689e50b92129c2a586c308e24fb48aa8a7c8ef32c0475993b08ddb27042e48975094e262c85089b0894f0afcb4b8c50880327cc8e789f886e327b44f991cf0901059e25386c31162302c200870502ce0dc43b28eb50dda31e4b0489ce86e3302c200816712360cb41988017156a29a41b880170d8619145348a610ef21384797897e9237302c2538167002e10043618ab50c8a29a447b8ddb12365a3c5e1851912a21de618687789237005c2008a6906e3246c1b841678802059c48dc7050c8a37cc9d3416782ce22c448d80171361246e200816714d20dc661289a482cf100455a88b114d20dc44b68975002e059c4b4457fa2aa07321b8c4a706e25a5c2bf801708021c1455a8c0b1a3a2f142fa85f9274e42b44e3854b12352f162bf801706e2129c2008ab519521004534857f002e19146f98bc4995329a483c9697195134762008ab50e0a129c605864514d2323cb4b93a7178a41e4654c97f1d9a419a5e2c9d11e12419a1b8c57f002e100438284a70d862ad44588c0b0c8a29a415e837108e223dc19982bf191e4e9c5e286451ce219246544c8f8d86323c84a4ca9852a138427b84f5067a25447178ca90e1a0e145ec878d076e2fe46938818995322d445d87a70eee024c1c28ed4978b2ad420086c3181629a400b86450ef2298653089548ef3005c05b81730ce6274c3bc88b51172349c42b908486e30af42bf8401156a1b0c4588c0b14d2005c6ed86451786145c28c8759067a274c4a88e2f13860eac3248d2706e12f0e427877514c317e4612895093d7017402c85332eb115fe2008705094e22c46058a6927de1d9475a8ca9094630945e18694880322c42008481802e01ec4fc44018c8a302c25386c313d63c845308a251de22f143ad849d02c21b9c299805d23ce4b842258553039a07c424084150afe42dc2004a619e42129c55a88b114d227b475985c91a3a25d42fb859b04fa262cb4b8a6093d719146f989ea991f127497683f7021205f45c349eb956a27ac3248a6513b2129c53493a71d861b0c77082bf055a384c420968f1072323a770c9af11ee0c0423889e3127a1b0c4c496972eea256c47e89731dc2347c3398295107220fc27184df161a1eac3bb809310c60fc2761c9d90d8627346838ec313125a5c7a0c95b1e0b19cc4d74ec3857e3224709968f12b5129e3228c0b1e0a129c76189be9e5f5a345b54ec3956a3c1400b8a69137226d40b3c5f91849024e186878517b21e743c6816701261d22253c0170d8629a43638a251de22f143ad83ab02c214cc02e91e7090214442a98217037e073490784a71e5e3b0c5a34f2f9296251c15690bb229d3b0e761897a9b5717e46d54f059162270277dc6bb0aa6004c95f4ef18eb61b9273bc51709652dae5d78a551ce12ad645889f31356191455a89f1002e2754270867314692d3e0738d62956b1b043ad8a25151a2ad410b87fe956b2f141d580171dd922c64588b6b146922c6361872b18162d3c77888b12d9212843b286e49163191c5a789eb08e22ad477888b11df60afca4288311cee139c4b68a691f122b1c5504efb8d861cac60596191f812ad6778833121d622c677884a31e8902d66618ab501690dc6191829510320dc44588a149df3154c0094ef18e5641645b5c2d71f112d3e3958f89169e0b5c82c4b4f80f639dc39586c318163bc428d8f890c96191c3228a691a620214180832f12da3f045b582ad1f1633042a58b4e9de33e2403d8e7708065b225b5c317032e0a544988b6b158e)) (q (ReplayFast.packedGroup 6 0xc0c4d843db802e20c454483da849b0c0400b869513ee03242df91450dce045c12687648d2b005c3b544c9948a005c28089cf09b65bac8b280c912ea262c4fb831f10591136814844d1eca135a257ca1d0d7d0e3e565934084171b24096cac10d15031e4fb89f31362031c4e0812d071e279425783f7139e319c5d389cf13f236b481e89db26422ee42a6804b041512be4f289f913ee132444d88a315ca2c146d689db0d2a262c25784db18ce44bca678087260a257234ac31b0706335c50b871509b61abc234930689931b3418d83250f7912be6d6870b13b64c842d3854d009615d21c7c9f3025a26c44fb840918f904b606389f913e64fbc4fc860913ca15342fa89c113ee04b44e78c671772082e2cb859f12ea429c264412d93f218244f285f51cc9031e4e080c7057e0e3c4cf89b10ece27dc4f984af13b61a544f2800113da1ac44e78b010da642f4a82850f021a04cc2a5820b0daa2ee439b812c8417279410585f51781082e4f287bd0a96169c2cf8325052a24042bc88a1114622940c8888310ae3114520852f0c92408c1b7820a8dab15cc95c46d393ca18d41fa8bc08d6333d41fb89fd092a29fc0538aed15e21c9234ac0c70ece27dc4f985990d2a273c67e8b7f27991a564fb89f30b3212bc764452f8a3a29ea257c0c70ece27dc4f987cd23be23c2063c38f133e26c43b389f713164fb49c18d1706da12bc4e78b8111362c3c1628087138214bc2808bed018d14be4fb89b117022264772888a895f27dc36684af13ca22642d48a7718de222a257c9f70d9a226c58689f30b32295c26d8ee30ab10e3e4fb89f30a5e27942cc84af13da1d9c1c785c30c6f2ee44e745c383fe49f40f9452f895e27b43b3838f13ee3ae453b89cf0b2e2ee2257c767071e27dc25789e51d8a01bc4e784c9a70620b2257c5cd136227cc2ab931b13160e5c86587210e4611140218255122646921c7c9f713e6136c94089e503fe1c8c4f68397270645da0ffd5550e3d02ee0cb859f063e07fc3c4878510221dfc05d838e890340a40988d62880f026424943db978a267a1e8c55511c907d61298131008501de2a696b507a21b0c23480170d7e060403b903509261d940fa86e487a30f447b0854d2d6a51a42508119084211a400b83db09021a543ee8d21036606ac2034481834a06bc203c0430b6e52f21edc54d2d6a51a421185330d8616945718591281a07a419943d18a9a2e8c250802502325ad4a348421084611a400b87650dc21b4c36e850129b656a435f93370e4e4ed41558181095e00f42f681b50c8a312c0df83db1f9a3a7437d8cbe817f16c405f8eb31a0e02d406496970d620f4445893a71baa3a846dc43d18d86154419fce6d14f9072eac98b611cc502fe05a80c910621b0c2d89697143a58ec1e7833f0c8a22c42a887710b1a2a5c05f818503964abc2f686370842133c264864302c600f40bd433f81920cfc15e831d1062046474e8d5511862304464883b15ca1ddc1e88bb306e65b3a19fc31d135e256c4918733016e230c2e187fd13b230dc6ad431da3ae20c423640b5863a02d404d83330eca2b8a18ec0b50136032415e833f11620c7441881191d3a286c46188c111921ff441d8ae50eee0e7c1e8886b06e6377c1f4829512d90f4661a973e873f255c61b89aa863b026c05a80c9067e22c45348d071d660c74966433f8b7a026c05a80c90d8628741cf833f23d6046219fc2d3067e587a1cfc54d0096101c3b8433f9a0e3acc17fcca319b90b762a682dd22ce3ee42bb40b592de026e06485bd01360bfc21588b114d23acc1cf833f016a13744ea89d312fe2c546428c42816b44244e489a3138e259c4be894f1386323414a8173016a138c46388c91ab2215c3bb85471daa2d741bf954c873f0bfc75980c90b7a026c21588b114d202b496688c51192220c3bb839f07a2268c4b3897d07720c1414a8b5c87a313744b483d112fd0e7e2de809b05fe0e7c215c54d1e1618844678575223617c21cfc2ff1d66032453492cd11862304417883d08e612cc4e1433f9d661cc418eca490e62231c42b854308e637da17fc09b106235f204dc5bd042e026cb27807a8137152c2de9165225a0e7c04d8a1d05c20b9c8b3941d0e461b548c4409b842e16f48b282cd035644b41cf810d228628748b382e30602064406488b1042e046474e86fb01363acc44988c3118a231c4648ac30ffa20ec44188570eee5924b9f82ff09ba2d7414a896885ff3acc768854302e62a0c2978950859b1534785862128d215d489383f500ba10ac47240c992ea270417f85bd059a27cc1b8854d080212042bb80c9063a450c10b94db12ba0464580833e863b25d416689f313820bfc2de8371019226c414a854d090215dc0c8857507ea10044c59137060a046468b836d1d3a4ab2064c2ff138216f416683710a9a12042bb81910aea0fd4200897513f2319c064898b119e1de44ae831d155a046441888e48ef30dc420085bd0a9a15d41fa88db11c91dc68148a968903270417f82cd06e210042fa8621009627e48eb8a89188110062a685bd094e188459542cd85fe246c4d8827713f20bfc4e08383059a319c5308baf116a350c4ae82ad10950b3613b89f90b7a0fdc8068a69055a0b3217fc0c91316100413b89f912ea27940cb848114d239443b882fe890327042d886c31eba) (q (ReplayFast.packedGroup 6 0x323c33284008e2b0ee4a7d43e7854624f40338047008a00b4014806900560f9c49a87792e2618242cd868b122a0f9c49a802b005a011402380290ef25c4c0cb871512721b0c2cd84750aa2019c03188810fa238240f047798efe0f9c49a8779122a11d42a8806700d21b0c2bb89390bea0c7c2cf812d825a24023bfc77f07ce24d43bc82a3127a11d42a8806700d21e942bb86450bea012c494868710fe2b946d647a58ef211d42a88577166a17ca3bfc47516ca1de423a85511c0d0f9e3bc83e71e5224b21f3c3e7122a073c2ab87a50d8624e42ce831f0efe2af481c47a588ea15440e78fd52e560d2a3bfc31f21210f9e3298915054624f423a8551008e0114016802900561dc4b8981970f4a1dfc1b583e703ba06fc7ea86c3127216746bc43e786d6019c03287cf0fa60a1c40d89191b1a0eac48e831707cd1e9623a90168eff00ac0168045008e00a423a87712e26194c48a82a3127a15443bf81bf03ba1f3c41e828712320d9c54c80e70bda37b459a80fd0d8a24a48eb89410a4a12ea0eec19700ce018c0ee831712391dfe23a8c928ef3245423a81cf008e01140168029005606443bc9713037205f43bf8c9312691dfe151893d08ea154403380690c12166c38a89390d86163432286851e3a22023bcc1cf119e0644151893d122a11d42a8806700c6019448e8383062e1dc449a871507e224e440c86c30fa238240ee47718c320dc238ac31f0857167c215890085470a8c48e46d58d9610ae55e8f9c85470a8c496855108ea18840e784ab12720c9421582cd17d6136c4fe882d12490b3678586d522ca18842ba9469059a10d49fc8d7729e51b56a5794da8857073c23a82a3125a12ac53b85510c423c2c21588cf002e17b4334c6530ecd12ae25586c30aa218842ba8f0b042e593c8c944ab8c423c2c2a888cf0bda19a474a86c31b610a8e23a86d512721b0c48e82a306020c8c375890d09462482151c6d512721b0c48e82a3126a166c03380650e2a085c48c84ab07de595c1d9836b0ee20cf2255c4750aa2019c031881910361f4444181e3095641923b8c2171232019c03280690ee217d434588890eee0eb41f74771842e246403280690e4e1c8426d875b0032146c1d985451efe53ea38ac4750daa24e436182a3126a166c2ab8551039e40e43e888811b66419236ac313054624d42cd847500ce018c36588a111061f4c8328f5703c50a8e23a81cf04ee24e42ce82a30eba250448e8679864a019c03286cb114a1ddc1dc83ee85471544329861b04e717b435287e104e60a8a23ac4750b920c4c49c447588ea24e42e4c5b1124111d62e488a10fa611d22e4c02b005a0114023802907464244b894475805600b4022804700520e8cb8984750b2e073c03380632072078c7ce81bf0322172436a8935143a0b9c1b586788dab154432985948cf324745068afb2cad1726043859700c60e8c0e7903900ca1b3c44d88a315962c14067890d014a11e44924475805600b4022804700520e8cb898597039e019c03486b70d8624e418989210b5a24d4365889b1142228c4528acb11061f4c582877720ca1a2c81c8f9d0bea18240c8893d0cf20b9c39384db010e172423a89248cf301941b58679123917260328087014a1d2448643a38b4e2482186ce470b3227ca027c019009d0aee65b8d62834315343d840c98032031a026c8d1009901f62a6804b0b4e2caa00cc0c90b92006436185b30dca2f5c3b240198b9203240d0801904ee319c18e89b113f22ebc45a882f003209dca0240198192021406485c905aa172400c830d00fa0aea186c95d04ee27e458c89b0803326c413b89f90032372404280c8803303242e489b100fa11a42488087061a267ca488421003225740b98aff03430b544c5401984ee00642098099074637b402182a103410c362e4807d08d212440648277061a257419884131a5237b435986b70932442c04c81070446040c9de8368861b01f42e484690922021c06489b104ee27e418686d50d664c143d28b0f23f6262c05395171aca4ac496b93128dab03242e489b1061a0314043807d04ee27e46e88ffb13163fac83a838309ae361c5878a09102e34146a445c99e7203244e789c10946172463391c713161b0c11a876507491b0636191cc8cc7168c2d7937313c1158e2a696b48993272430489c487db146425943db8d821d7c5af86550ea60eac0b094c5041217bc22786628153479c0544307860e3ec466e43718aa23932143c6f51d7909366a2870a80fb005c03e824d0a021d947e9424d849a005c06485b307da20c44cf807d1d3a1b0c4e780c92c820e9469a8764849b005c06485b31f560fb203ec01704ee27e403e89cf046a20c44c58809133d01f600b80c90b8a05bc23492610a06004432980850d86187c7bd855111d2566c2b1817b230e1afca0884c7020e01f4143421386e61e420b7c017049a136c2a589b106e227dc06385a3099227e436a898b02de0ab41c189cf0a062ac41098aa286e3005c064854b0b7e5bac4fc871509b60dc41ed862fa4c2140c3174371802e1c54064854b0b7e5bac4fc876506e2281c907804b1722582424e89ce8e2b005c064854b0b7e5bac36183a504861d9236ac01713ee152c12689f9018e168cb5d92610d9a0e3c44d46d398ea0012358c69106cd05be0b789f8849b005c12686959316) (ReplayFast.packedGroup 6 0x2474015806500d2011c2a3867910b500ae0148911006e24e40328069128200ac49e875b241e24340238512805724744a0803712720cf437984e100563bfc0c3402b806e24e4014891106020cb448a91610055061e49a833d006e24e427086f3123a00a448886c3030e249449086730cfa243430496231259061e48e803712720cf40148911010a19cc48641178d721642067c9fd092a0fe485e8cf6811329fc24a406783624502031c0f9008500de02380371dd1011e28c851f0679011637b8734806f0c3c48e402d9716068c084402b8706595a014c047008a00b4014802b05465c5404482ab022e061c48a891d006e24e4534806304ee24f41c184752cae033c40c81911c01018e1518037127229a448e8187122a022435d802b005a011c01480452e2a073c0328069126a059c8508063125a06042d28f53036a15cc020803d03b224f403d933700ce24a426d89410a362c7a0ecc2a3006e24e4534891d030e2454015802d008e00a402297150bf211d2033c75b0d59018e01b8939054624d448e8187122a045c04482f111121ddcb2b836d03b100de0c3811701121adc35d81cf00ce018c0348037126a167c9b488a111061f4c344916f03c500de0c38915123a045c015802d008e00a402282a32e2a07842d1820b0e2a3cac49e85f50de20e0c01b420b830e245448e811701120aac0c8820b127a0e0c95596568417061c0e78089030206d412981e10b461aec7a98573022e2f7c32f894083c3061c48a8089005600b40238029008a0a8cb8a81cf2e261de449e877f03bb06040dc41d98d2224620c3ca1d0111045e1d1831312720c0410540898506045c49c8089032200ac0168045008e00a4b89859d06261b5208bc2a3005600b4022804700520a0cb89808903225c5408b81870b3624d413b893d1ade09dc49e82a314d209d448e84751229061e015802d008e00a4022971500ce01a47ce87cf0fa22c3444091bf127a09dc49a81670bee1a1208bc5c906021b0c015802d008a011c01482832e2602240c882a32e2a1b9c0c387cf0faa2c3442b8ed1022e46fc49e807b0eb624a428d8940822f0c0436181cf0b3624d449081171b3a44220c3c301005600b4022804700520a0cb8981870b36076449a81dd022e24520c3c301050602240c881cf00ce018c0f081bf030e154c0dc88f9012e0e8e188890c850724840448283074624e421586c512820c4c32fc06500d2147c2a3878f10a910ae0e780890506152c2d385911cfe197c74a43a384ee04b46f9893d07462492141c5a70a96073c21589390d8637cc2c882831d2910ae49a85a70a960c4c21543a389e2191432d8bb7128104b62d38eb5191e1a347324089805600b40238029008a0a8cb8a8089122a1a1c49c83a3127a1de4096892c8ef30c7c0cb859d108e2c8c7ce412d805600b40238029008a0a8cb8a86871272022448a831f074624f409689350de2168c7958b870bea24841fb89250d9a226c5728ad4825b019c034859f0bf204b21d1c089122a1a1c49c831f005600b40238029008a0a8cb8a87150b2e1dfc49a83a30ef11c5638a89350eff0c7c015802d008e00a402290032e26065c2ce8f9d10be1f3a38ac31f005600b40238029008a0a8cb8a859f0e2a1de60238045005a00a4015971320c22c8c83947158a9610aa343c687127a09dc49a82a300f624a4178888710ae1464768468781120a8c5348915005600b40238029008a5c540678475123919f6278904b2a3911d61c18317006f00dcb2b40cf808e011401680290bea35bc2a58f1681130a8c0448939019e0b941738301065e0dac48e890d2cae11d440d893d110609d4178893488eb022449c82a304ee085c49a8919123a0bc419188890eee0eb4a7d40cf811224e415180cf05e224d413b827512790bc6015802d008e00a402297150cea059c23a40cf85e22434043806300ca22043d38311019d11d603380690d0e41942fa85f70b2e3edc49642f1811224e4197820ba0a22482044c02b005a0114023802904165c4c2ce82a305e224f438a971517c611d444d88a3114a0dac5658b050eee0b84043806300ca0c04067891d121a53ec0528925011219f2105c2f1127a1c54043802b005a011c014804505465c5403180650a96082c83683010d9a10ac4518935160a2a8c06780a11219082e03380690b2e168c49a85f904150bc63bf8715005600b40238029008a0a8cb8a806700c61de4b89859d17c6228445287d30eee078c48e94fb05e20ee419e86fd1e8d1dfe192891c8ef3152c043806300ca1b344518b05019e24340508aed074615da38ac91d064a1b344528777217e595a33ec3b9067911d674d86c8880302042ac43e79282147c76842a388ea0a8c49e8551123a0f9c49c8325080224b421589350c3224849858925105a1b3427388a5067a19e63bb87148857019c034859f085624040c888a10aee220c6c5440187ce24e448e82a3127a019c03486410b3a2284441840120f624d2200c067123a0f9c49c832500c6167423a864111421f4c0f181bf1faa19e4362894087cf247415183e7127a15440338047008a00b40148069005609d449a867d08025c4c304868b10fe2b945d98051123224a41598dae88030a8c49e83e708ea248413a84008cfb0a8c49e83e708ea09d449a859b125a2484200c401124a13c433e951c8803)))) (q (q (ReplayFast.packedGroup 6 0x3972558c05d00b214ca389c54b0e252a9e62784949537098c3e64a97929a50944d04a8b8a2e13547594a898766006243ecef310f92a0e0528d770e36292253dc109092911be23781088ac7012c2b14a798a9a30a252bc5f504064e9a527c2b514f1292619592fa948b004c2484a338cce17ca518c71728f6287a12cc72704b235da50acfdf1ac5281e02e8961aa8a1afa0fccae91cf6252c4a88945037e070487182950b1a0dbc32281f9154d227e44f89d08f7b1ef44bc424b8502088c125863c928326142c08e74927b1f8496440e1814a0cac24f80212a6a497c07049398a1218c41f994f4926b1af401649318a2e146c64189d6913b029419581b11b89118eb86963f1bd2118a3dcc6b51971048e1fc81228d37255c45489d48913353c65e910c84a3094467942d583620b541968d2d0912371233cc79d0f09198e32d8ff48b13029c53f95c5008515b635c8f190211121e34d857a890b16e47de4365aa36262a1aacca712a50cd624f8496859f1b1c4b58bb522d1080e2aa85f083e325fc8d78992831f059c242418d8a9e025a0a9d05f059d048e316857c81bf262449189af13f21cd45628b8081bb037c06e81f1066902ae0818123173652f400b86910156086c0c382530062063435985ed02a616240c741538156040c09194bd04362e6c00b8691215e061c018818d0d6617b432281530a020dac0ae83ab09b611a46b18099002e0b4c1b89213018d063634880ab08d2293a0a9c10302462e6c28094bd002e1a4485780ab0436061c1b5815d0756136c23486c300323fec6b1809905a61bbc5ad870e824702ac348846902c2057c6cd83550f7102ae348810300b611a4a6f816106d22a2c0c68a9708d21a4402d94df02c2366c3dc8427007e040c1b48a8b02fe061410493091bde145c24a848d02a619140558c4f093e048c28840ab802e0dac055810315e602949c882d301021c3445a88af15fa2b0c69f89f713d24f9c0224153802e11a40819309092a0dac0b085170156054c1018af3014a4e4416992a90cf1080e00b846902064c242468495010e0dac28b80ab189e035c24f80d506ca048c1014365924a054c3c78927113a0d944c5415393ee27a437b94d30e61048e00b836b0a2e02ac2cb81530b5e048c99093bf018e22d44578afd15861b2439884859b7a27a20a9c10326120dac05581530b9512064fa8c1713c1054e4928597002e249c0a989870832262c3688ac50089054e2348495010e005c0a988c306ca0114abc93e686cb27dc4f28975032e316a0a9c5970fe22bf416586d10cc502ae081805b08d2054c0558691035242bc1b486b324c252f43dc815f06aa109c545843902fe5ad21aac10306c642bc21086d70902010a0a9c10308d21b0c0a994bd02c206a666591011515054e361810308d2054c348910126c642ba0a9c4690d86332c0818153215e1aec15997210b7e0d542bd825706c9054e23481610b4a24d2055c46902c2040ca5e80ab035224d42d48493173624c40ae815316364dd424241a982060584a5e815d08d215b49b180db0d2206a46b14485890a2c6c25640ab820605845cd94bd126211a4243848b126a169c05585a9004e0cd4aca40ab88d2040ca5e8b9b091624d42438503189e02ac8808583286524d602d956929bd24c627f916303664694669848b14fe2b32226c105089924b630386050f9924a6a418519002e275a492cebb2ba625c2490c17102d6512c3e6491d9632269211bc2370bd90a6e14d8472923735dc39347bb87025e62014c0290f7502ee01480ba8f6b00a43da49198052258248ac02915a5244e0148de2812700a404942638052098a488c029189907de01481f684ff00a413f40bd805202f2486c029153523c60148b628f5300a43d448e98052416a471c0292339236e0148fce91ab00a47ee48b380524532458c0291a05224e01492ce8b2700a42c94887805244aa14bc029052d21ae014961490b700a4888438d80520e32413c029104d212e01494ec908f00a45cf423b805208ea38ec0290e39044e0148112878700a41e14811805222ca404c0291aa1051601481448fc300a484e47dd805241123eac0291eb11f460148a148f1b00a43c6476d80521db23cac0290f291e1e01487868f1300a43c4402f805200ba3c2c0290f091f3e0148a308f9b00a45ec478380521e0a3dec2d7128d1ec64d082d7129905d60ba870a8f4b0204126878fa6be26da3bfc30f04251de645e843707a11c5689f8a348de30e5c8588c0e8dab0ac44cd46898be6113c86e46878b6a1544471420b84163452342c0810e1519f66398d5c8cf30204707465f93aa139c4e44269805209a2247c48f133d17264b3859f1391129626e8c5686a31bbc1a8447591aa0bbc711442b812e0b8a1f3c4db17d50e8e50e84a4867b228c36642f1947e088cacc42a38de6368a141c54f080d082e6df870113b1078e1e583631b32014a0f0c22300a5061e02c908c80cb275413b89d6808f2f9c4188d54806f3d044ec401f8052411c00f402b946600a6015872b0052244401b89390b661b0c032893d0dde061c48a8d37126a0f9c0238851158632343988cc51261076614388c11c8101a61818b4080cb00ac01b8939123a061c48a821712320ecc37d806500d2011c7088b24830f00dc49c802912221b0c48e818706322434b478920830f) (ReplayFast.packedGroup 6 0x96408c8d5f216a112c2d592d084b30c5c37a88ff19e21fb42fa880507b5092e13b827513b1019614b80670d8e3c344ea806513b2092c13a897e8497019c14b8f0d13aa06e44b489d1136a571c4a88eff06024a8c36380651a0e270c0cb82ad15a100e63048295007107762a88a088373006405f89c303ba475c75b821704ee29a42e1829700ce0f746bb87170e36086c63a8779054e06e412c41f789ee00aa0eec0190d8e077403289d9049625fc4d2806713a20a5c4b48bad03ed092e36381dd00ca276413a89d483bb02fc4e1867503ba1d9475a89b483bb0a5c00c8969134a0c2c03389d107723ccc4e98551052a19d405f89c3049635dc314829b25320fa44a8836b0186294c6fd821b18ea3abc15381dd04b1092e14b801912d2269418583b904960a6e8be88148497269414b89690032019c4e88f3313a6154414a8675017e270c361929907d225441b584a10e4e552c31380a30922485435e81092d2e16c41258a52817f006414b896900ce274436380bf00ca3c3414d84db09e60f741eb821702320efc16c89a50a724a64871895106d60cbc393954b0c520284725453986160a542b7881b102a220c5618cdd194214e43c687a9148115be6618f3b17f10f5e03389d109b60f743638065052e3c344b4897f032e0c144d28bad052a2ca41b587270bea2eec29d853907ae0fba1eec6c700ca019c14b8f0d12d227443578eb7042e25fc4d28bad032e0c1414a8b2906d60dfc39385f50ab621744338b0d14521ddc43f910512210a6e00c86c7017e019403382971e1a27444b4829b1d6e085c866897e85b31b1c032829712d2019c4e889d31e66269214dc0bf0536085c08c89b52d2e26947cd8950853725fc00c89a51d662eea05fc06713a211c414b896913b2298414d89d5017e1824786827d12fd0a6e759847113b229846838019052e25a416c897f121a322414d42d988e208d205fc471052e02fc4da4297852e006436189b52d1e161c4a84297852e1b0c4da968f12a216cc4d282d913861d6c63c8fbf12fd0a5e16c8d07052d0b662bc86c30ade0b641ee897e85b30b6413b875f123a276216cc9d5134a0ab416b80190eb643044ec8a6910ea2daa14bc6c305b2270c14b856facc226d214bc56f12fe0b644e1829704ee17143af89d9134a00641c18c7711761ddc2bf8951175a38aa2bfc6c3066234c214bc2d913860a5c4ec875b0032269416b857992a20cc42bc42978ade25fc0338297116e21c44e887050eca43044e98167152915e636186c7136a2d1c86d456f85b2270c1eec6c32eea26d217dc6450ea10b6616c89510d865a3c4da42d985b225fc17d89d90d860e943ad8a6285f70bec03390c114d20cb65d3868485f70b644bf806713a200647598d3713aa18242b78c2c85b326945e4882b106a28a43d58add0632022c3a48bbf07ba300214bc06713a227543048cd71349019e03389a4825f0f1483140699b9e0a5a033c6c30d8e01a44bf89b50b7a23b40338023025e2d1c809412f825e00644e182d90eb627648d489b5025e0064361806912fe23b44a882d90eb6341c033896906461d7c4ea829502e6276440b88531daa427c2a49655070a5aa481140678d8601a44bf89b50b7a04bc00c82d90eb627643af8af9065a06c4bba806713862b341b5840b0af215f42a693010bea29a40438a1084031b0c0d886ed159a009406a8a1d171101a616c812f00321d6c4ec86c300d21abc10089c312860becb1189b485f70b6409780190eb601a41008a690a9a082c361866513d615fc6a0420180d229a416c812f00321d6c10585a50a9a1b0c8808109220e088c59a8a330cca4372034c06905f622d441782010b7f11cc4e1420185b204bc00c875b13b20e0c17d88b50fe2336c0c8830323f6021c5c289b480d30bec45a87f100d2254415682d9025e00643ad89d90d8613d468384f109ee5c744b4893f04010bee16c812f00321d6c4ec83830ebe27543878b6b142e341c2a685f5174626d2100c7870f3e0c0c3f8809123f501a616c812f00321d6c4ec83830ebe275406281731c5e01a41da83b704021c3c8298de509ea00aa100c12f003205cc156830305b21d6c4ec83830ebe275445a88bb0f4e1fc43fe8777019a336c17d96ab07e2006c0c881bf12d20a242df8200825f1b0c395812f23ae2764548896915aa27545d6824312fe10468ac827f0e6606fc322841095ab04bc39582d90cea1d92569c8cf1d152b362df90fc952326d409789d90d865a3c4a88acd12fe0c645d682ad116202f40438a9116292b36361968f12a204bc4ec872b23ae0cb4bba80671a0e3acc1b5817319c904be16c8acd025e16fc19681b1136a37d40334acd8d86152c2d28db30e563acc4bf86c3025e2eb415683032442230c3fe8b7102d904be3958277136a02d4152812f00450b66566895105b2298e00c858785ae269216cc9a514c609dc4ec82d90b0e2b34a1289508b0f1b0c08c93490b0e1d42566c6c31f0e26d2531c20505b23bd4840811915c60c041d589d512a226940b982b10d86298cbb987fd12d220648b68bf312fd0b66361854b0b4a02a471f89d51e5a2b8c361854b0b4a02a428b89a50d8e1d4c8a9820502b638bc4a882d922da25fc6528fb485b325442d2854b134a25a41999773023233bc16c91a3170e110c2bb4ac18ee602a45b74abd9b6e)) (q (ReplayFast.packedGroup 6 0x46ca03fc5510bda088c03f8a08846f1bcc2788b7d0e16564c17f836b0bea0acc11b475787ba18244db42fb8b6616940b386851b221e9a0bdc0bf1f0a483c0bd9747015a0bec84084f10d861d5c45b88bb11061ddc3b987a716ce4e6413547a78b2e16943d3417b82c2145c05f87db07920014102844f100a17d40bd4805817e005c01d88018de6419a3edc1610f6f43ec29947a781020f723abc01700761bcc138840d2b2506e627881b8863b28d465389aa85ff1bcc6d6870f175e4e1c71e40bf87fe11c418e80bf1062046400c84f105fd0c76278831d08e51d2608880ee863b006428d870508e20c742788c688e0f059c67486848ddb1ebc3e846db869615122e2c08120cd16f669989808b0f146c4a38979163a329a289c6db128d06e65d38b7c82f7292c040412b825605ea069c2ad1c8900de4d780370372034c11a8989063a27e45dd8037269906e606981b91062046401b8ba88373034c4df803713f206e44e685b11a0e328c8a384e98d8619145b28166894f230441e88c3105e13a423b8111096d12862948c650fa1106e38e87cc88271db4414434b8f1a2092169ca4f0025034e069803705a50a966cb8f2681a71b0c069968f137d034e7d386c31a620cbc250803713f20c0406989f1016626744d7892313120ab48de89d9082611a49a6927f054a29a46c780b10d22026417e42a59faa37b463a81cc81a7262415680d3006e248c4fc86752f1a326409691bd037104b62a886c308d22822069c9bf025a090c069803713120ab418e89f921ce26ba096c03701a61b0c05a962312b6273401b89f9135e248c100898910022b84418836d0231034e01b812d094d00de4df80372d2e3e9c361968f218e29a406982a484f709ec1a540d3937e00dcb4b85bd0ebe034c2c340378b7a26bc3af89f11f4e26fc00b803b0d86256c47e85c514ca00dcbba849d11ee25cc0118a1d0602233468f8513107e115c3d5877708361d2494c8ed507e60fdc04383ab06d65b749d04037802e341c01b45c58b8a1544332901c8b8b005c01d898912b629a47d08d1e8b7b26fc00b8eb51a0e17142de895a8b8b3e144df45bd802e3c1401d458782ce5b9a152c017139a341c7d6898881a71b0c73283f711de0a9424e8b1b0046034cb8884968aff49c4366457995621d643ab86c30ed115be02c83cb2d5d0ad615a91dc8a731b0c473444b876a1e32206c6651be5102e3ed87d0880f3624a60887e840306c42d986c3159243f45c3840b040101de025807687c3145c1f043ff87fe147c00c43ff802e146401d42fb8d860bea1f0d0811d650f76469896487b71d3c62d43d79dca3adc4cf431f848e35da18bc3b3055e46f2178c9a1138200544c742d9a4161b2a153c50b080e042e2848d770a024a0c08583fe85070fdc98586b905050a6e2848d770a0208641e84297863e065c56c909084b31ae4248424b887e394a0aac02106563a241f040e39d5632dc299815501c5019e1c292071c1d01961d6899280771b0c03389d1052e25a40dc80650496275401d89d90eb6269414a825913a6059c2fb90a10d0625fc44490cb0eee0a6c4da8c0f06d6237c4a884a316d10a6e01d89d904b2274c12589d500ce274414b8969134a059c850897f042e046403285f7052a1a0c4448777075a4a64061895084b300ec4ec81b90eb60a5c13c41838eb63d0c5408a4a81271c846c28c0e807700ec125870513aa0a5c4b48067134a0a54049820b0306254412c96ab11be41344bf836b07560acc1b183611b3228bc17380132c21096612589d500ca019c4e886090f6d060e14d881900ca0a5c4b489a50496275403389d10c120a6c4408a41052a26d40c1853f01261c1c12c83f1060223da14dc2590e0a024c105824b13aa019c4e8860900ca0a5c4b488611e3a156c4bf819105660cbc5024259936a1c146838183105e09620c1c9a50496275403389d10c1222d466b818284b31c1468380930416092c4ea806713a21824032829712d2218478e855b12fe0644159832f05ca021c13240938496275414b8969134a0a5403389d10c121c1403280931a0e310445b88b91176220c42b8777188a290422c829b04b2254214dc323194e0b6484f904d070a1f3c137891e84b3092c4ea806713a226d414b8969134a41e40c1d69712fd027e2aa82f081270a5c4b4806713a2269412589d520f225fc01d87050d86024c04f80a5065e12840138d31143a103486282e511f2125c51781831551024e238829712d2019c4e8824b13aa41e44bf82950076182403286c30d8e254412c86450536290422c8b4705b20dcc1c2838702320a9c4328867160a1ddc826826f01250b66b66870c854f0acc1b5855b03220b841738b49014e004c55b8bc31b310a6e14a86090d8621fc4448ae50eee2ecc386904d02320dac1d582b31d460d8404e80130436088455e4259852a39f46228d93023222241b582b30eee41341d5836306c2366403a821b1cb900ee12589d500ce27443048065052e25a453489d302ce00ec4bf89a5052a39f46228d930232220443f836b056621843d395d9237e0cbc0c8895105ce021c982403b8496059c53489d500ce27443828065052e00ea125c065052e25a403389d104ee2764125897f134a09645348e3319e1096614b8969049625fc4d2806713a209dc4ec81b90ebe0194361865516be) (q (ReplayFast.packedGroup 6 0x2e1c40291b7093a127c0fa8d2d0ffe031c310807d1f7241f40a98125075608ac362866503d908ae8eb8824824b169c2a58b2b03ea031c7dc86230c420fdc6968805236e127c24e85f5045601f48eb81250ffe41f40a988251d3a465c880422b818e07ae36286651695031e0fa87ff07ee34b42d3854b100a46dc24f849d170e064458d8b2b0bea07ac9298153010e3fac115907d0d2229ccb938c2727222a2c06382c706c60dac19089f507b62622190c70d115e2b0c398818f0e9e383a163c5a70a9620148db849d07ee07d46968b1b165607ac92981530ffe41f4613822b2e4e071453980c7093e3fac54593910bea0eac39a88c311821ff457e8ae50e9a1c2c3478eac845708ac1d581f507ee34b43ff85a70a962cac58d81eb24a6054c8168c6f100a46dc24f8feb093a2e1c0c885f50d7e1b1483e80432e4e309c9178a8b06421fdc45f8864845707d41fb8d2d0ffe169c2a58b2b163607ac9298153205a31bc2d3854b100a46dc24f83f703ea34b45958b1b03d6494c0a98feb0ffe12745c381910bea1afc36282c700865c9c613922f151608aa163c1f50b4e152c59583f7163607ac92981530ffe41f20f5c1f50ffe0fdc69685a70a9620148db849f093a2e1c0c88b1b165617d4315863b058e07ac35b86c5272221743178eb3024a0d8c115c32104562192092c129024a054a115c22b1b3e1d3c40d462f8b4e152c59581f50c761ffc317884e90cb26244ad89f9016e0c1a42ec5a70a962cac31581eb0d8a4e4431d81f50ffe0fdc6968805236e127c24e85f507562094427d07d02a5209626d85031d6635a4338870b0fef22d445787fd15861cd4b7a468f8e9e1b320f5c1f50b4e0fdc5c3854b16563fd40b6868f03d50b1e098803102a507d62d3854b100a46dc24f849d07ee2e1c0c88b2b0bea0b1c31589370c76186441281ab02fe05f40c087f7109e07d424a8031216107d67f581f506cd0e2e28b8eb324c20e2a427c0b327da147c19048258b4e152c59582c70c7620148db849f093a0fdc7a98a1d109d1056b958226858f169c2a5880507ee2c6c5c38b2b082a2bb46bb849520fa060463685a70a9620148db849d1656105457683f7163635dc24a80a7124a127c5c381911a421d9c9408dcb058d10562d3854b100a46dc24f849d07ee2cac20a8a1d104a30a4427c0a7092a00c419c82e2904b169c1fb8b870356201458d854b1656494c60f44158b4e152c40291b7093e008c1fb8b1b170e2cac6738f53082a494cb608aa6882b169c2a583f71656144433395bd08290c864cd899f12ee26744cb83211291206e40d8ead130e2ab44cd42c7810e4fdc1638a711e35201635a880490371b34707889b06d62b941b088be900b417c1fb8b1b0b4e2e1c4028ce7156520161fb810903562e1a3ffc54f11291f6e084848d09220fcc83e80428f4f04245224757a5de1d746e586f18b7a2e6236fc5510d8a2b02354c27b0bd919c64fa8c5512b519862a894968507127c14140a98b4602a231cc70122311716864956e8b7b49f493d457987960f2400286610c3616f453a844f0af217ba2dec61b0d6617b42bcc34f0e4108b61cb82b3181e1bc4a0e812902fe08b21efd295002e01bc1cb82b317be303c1ef86f1283a0cac517453f8cb62a343ff8a5a8a6f0ee471d413f87d204fc1f8451384c20fc2272c18d2601128e29f83f1023e36ea250d093160e453a202c7950fd50a8e28c82a286431bdc5e383211136228c7078e0515ca346442b83890c9a191c17f8c12865b02840c68aa2863b139425941419146215c44c8ac3028108061de820085ff13d431c42fb8446366471383d0856f17b47c186a8846f149456188210403128425b87af01dd06e6b08906a81c72f0c1b340bf928a14dc4b1407f860a258a013c1b9004e02fc77e80e2804f01fc0dc802708e20ffc05f8017007613c438285ab0b6210144a68c890b7901fe01383ff09e201fc2d882b680ff09d40dc820108e202fc00b803b0de613c4382832d002e1b0c332855105f601fc2c641b9817e10340dc8243004e0ffc278847310562b2c4178b5510a622d4b9f831d239e213a0dcc201004e0ffc05f8017007613c46ab8eef070606e2100c02707fe02fc00b803b0de613c411b82011dde3fbc28942018486080211bc0bf2182038e00b803b0de613c41964027817e08dc2d884a31ae2009c36182ff0662008407187590cde5bf217fc0bf046e16c477e801700761bcc27882ff0a960cb217fc2370b621b0c53e80bf0e0a1b0c2388027046e16c42518d7105f619c400b8d2512c10bee00b85790b1a073446e8c3a846f009c05f823702ee02b211bc675004e02fc00b803b0de613c417f85c50b4a16cc36f82fb134219942a8881d046e145c67f45c5817e1b0c86384f1175626e217fc675004e02fc00b803b0de613c43618b6f241e0bec1028b6702f72e3474741778ebe38fa013c0bf002e11c4361817b0e8a009c2d8968f00fe1442013c0bf02f61d1400b803b0d86009c0bb90c107fe162c379854b0b8905de01380bf02f61d7c0568745002e00ec37984f10d8637e40b381770b1a152c5c686851b221d5a0bbc0bf08e2005c03fd0d325e5009e05f817b0ebe02b43a2801700761bcc27886c30e0a16942d986df0dba2684013959505f6154411b88bb0eee01fc08c837304d501fe03f971702ee) (ReplayFast.packedGroup 6 0x1b2445287771136201c586830f05620eb41f583e9068e0d140b8822f027630ac490466188020c4c01d89d7005a155c1e3897f13b6269480c865b0d8a0c3c70789d90eba296c71f83df151a1eda200c02d13860f1c4bf803b13ae26942fa830f1da620b415884db1a0e2fac4c943538bea10a4309860b13b2275485e8bde82a71e143ce8152862700ec4eb89a5061e00b418983530076275c2ab89db13b20dac26d87230eba406439385f50076299c4eb4353805a270c01d882d13ad0c4e01d89d713861a3c6ed882c805b00ec4eb89a5001e0d4c4ec868f062625a4848859d11362c3420083c712fe00b401d89d7001e0d4c4ec868f062625a42ce879109b654d44da402d8076275c4d2800f06a62764347831312d2424445287770b3a00b41e3897f0aae276c4a88661286e383c76a88df09b617d471989d5051219544da87a71d3e307a330c9a5001e0d4c4ec803b13ae1a3c18989692122226c586859d08030dcc20089928aa702949e54313801e0d4c4ec83c713b61b14189440193b61b14007835313b20f1c4bf85570cc21002189c1cf0d1e003c4bf84710076275c2ab89a5136a05544a881730d9a226c45188a515ca2c143bb8d2f00ce264c330868509ee13d43c2801f0f3a3de2016c55713b600ec4eb802d0e9e40644b480958aa60252016c557001e0d4c1898e33144600b2007c00f02110d4e01d89d7134a0c3c4ed83c70de20ac41a989928f83269404380a5182a25421a9c97f0076275c97789d5141a226c586855720321564977835313a91bc601d89d713b60f1c4bf92ef1f8e27521a9c5f50bee274c2a8866514a237ec2f6835312351ace0208d7702120fe4393836b260d0f6e39381290d610f1e4d2803b13ae0c6c1e383da8353152c36289eb044e174c020803d0732091c33787210e4e15ec0028745204a11fc0d445d38d8a4bfa2dec54b0d8a199463a85ed04464bfa054c54b0d8a296c05488648af31d7437845478ea62a0452645218caa1d7430d8bdf0af21d4c941839b0d662a04742451380761ffc4eb448389b635dc5dc89c2874f29b44e14029a04600a42a342c7893e1f6a131c2b316a1078650e8a5083370ac47a3402d8076275c34786ca801f0c4c01d89d7005a276481d868f0d9a226c57289a5001e13dc27a82630e1a285c1c287850f82066c0f089d083372c342ac85610e9e066a0f0c9a50076275c01689d90d1e1b3444d8ae5062640ec1318a1712fe1c341b5889916aa274c00781e109360ad40528e2e84c70c4c4e9802d13b21ad42fa8e330bf227542d1871283c31b3444d8ae50a420b1c0f0400f934a00ec4eb802d13b21a3c366889b15ca0c4c81d86b913a61a14385800f175e17d41b5897f056a06ac241857a83c31b344528777113621b427b84f50a76019c3e687d90f1a0e9c38481e107de098c55285d283c309bc0f043a78a26460a163c93b06e62bbc8ed918309ea181c1d787dc805b00ec4eb831313a60b1c4ed902b134a0e9c44c802c874f2b0c5d68044858f269443882c7074e00ec4eb89d511362c3418989d318122742085c50b02150b1e977875d12fe2e642de82c690e300ec4eb866925de25fc3ffcb81134919a601d89d70ffe1b22016c6cd170225fc35e803b13ae0c941938969005a2542317c68f007638644eb45239b321b5c0ad812700110c4e2aa85230cca0c4c40e8689030a0182189c3ab0a46199436285550076275c030858b037e071c0be81850b2e25a42f685f3062610e4368889914520bdc75882ad132625fc43893a08a4700ec4eb89db0a460eac31791d70d1e1b347ed88988c5f00ec4eb855513b6148c1d5868f0d9a22645618a290c5e390428f8d01164a264c61787390d5e088c2e189510c8a378417b85ed116606fc3108a310c3614440e7849f0b9518be35a902b164a1ce435791708a4700ec4eb862f13b6148c4ec803b0cd2264c4eb8881a1e21b32334cea30cd2170a291c03b13ae173434786ef0d9a148c44d889913262b945618ea31b3235fc322865306d61ccc4ea8dd30e1e0f14307861103ed148e15883bf0d1e00ec4eb8e9718061b342918899158628a488788e9108d21c633286c50aaa00ec4eb8ea3153e088c1d5939d0d1217b44d28b212c9a018434c81c713aa1da44b49205143e028c4a848658eba38fa42ec08123b5213e8d183f90af606ac16f8a7a880310044e848258102288213fc27f055a2fd240dc285100b05842298004883f0ab488741e184ce174a031c22104360784002841f00c51ffe1d39018887f10fc80a47f7844243723a7c03b13ae16744da807d13a11d361e0878d0b251a3e01d89d70c5f0c3c4d24155893e055407045c1836213942e043db80761b344eb43a780fa26d2190c3b70fa10b1e4c9822b8076275c1b683ad061e2e048a8889b113222945878a290eee2fc46b383e903a208a600688b283db274400b89e483a702e417c814d1939054e23c8229011d0496670802a818f0ae4a9f406d80fa169c2a580170d8a07ac063865b00da0f2c0928a030362429c8c483f5143a1afc03c82e7217a095cb6083a6824b152c36285a7018e01b41e581eb075604940a981bf02d9054e7e68dcb18de42ec73d41258b4e152c063806d07960eac03e86c52c462a4c6e5801703a606fc80f89cb2322348c17b40c78a96169c657407d8b4e152c59583f70bea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3445087d3045a275414a859f074e0dbc19d8d6b0322077c0df86c500ae0ad403781b3021d015e11c8969045a275401d89d70b3e09844ec83cd06de35ac0c883d713a228bc02b87ef0aa21994599436f87ae08e44b489a50076275c19286cd113228a4016899318de01ac6b3422d87ae0dbc13089d9005a1d746399295045a31ba11cc3d70076275c1b789c304c2276415f802d134a0c3c63e889b114a2b2c3bb83b708e611e426d84ef09e608e41b583b107d60fa4608817313aa023c1498678847300b401d89d706de270c4d28c7d11362b2c1db847309b62c3413089d904721c9c63785f50c42186c4e890190ab10ede1eb83cd0076275c1b7826113b226941d683b5076e264c6b581910362100402b875d045a49ea200c72b04c200b42e687030fa108e601d89d706de270c4d28c7d114a1ddc44d8acb061e0f3413082bf06760acc9e5895102e63b3c1f583ef0472202408d811f18ad0f5e1e6803b13ae0dbc4e1826113b200b44ed83d723a619f415983970ece0b8c30d830107cb32ec5f543cd810e00ec4eb836f138626945de8c7c87630e5c85e862718dd0e9e01d89d7134a31f4452877704c22764016836b072e264c63790e318e61d744ea436f8076275c4d283a704c227641b78d770a12142c01683b107ae474c10d8a1f0aa223921e3cf9911c50ec613089d925de0dbc28490bd0076275c4fe901913a236940c88cf686df00ec4eb89a506de0e9e0528951064e1b344518b051c5e1f021b7c00f04c2276424a80cf06de53cc1f989b486df274401d89d70bea0dbc334901914450dbe13089d9005a4bbc30d91d2819f125406783f90ae653ca1a9c7cf1841098601d89d70e0a269413089c318fa226c5658d0708e509860168e730aa21c148eb86c504c225fc6df800f292d098601d89d70d1e269436688a50eee22645aa838306de0ec41a983f125be09848f9878c86a70d4c27a84f7078e1e143ce84f1005a26941c1868f0d5e00ec4eb86cd11362c3c1d382c4878f1c141a98d07001e00b4347803b13ae1b3444d8ae523ae36fc4758a7313a10ec61a984f509ee13c401689a507061a3c357803b13ae1b3444d8b0f058a22943bb8d7b0f321f345ff83a782e602421b7c35309ea13dc01d89d70d1e00b44d286cd114a1ddc44c8a29070635ec357853b07e24b7c5ff8dcf076e00aa1a9c353005a1c148eb86651ce50d4e4d28383005a1a3c01d89d70d9a226c3578b0f058a22943bb889914522b2c1a983ab25be1eec1f48e2b02d6373c239878d1e490d4e0168e73134a00ec4eb868f0d9a226c5728cd7070635ec11f86af161e0b1445188570e0a475c36284cd0ea6145c3b485410cea10b4624434987761f421a3c6190a9a17b498585eb1fd20912189c55517a509966c08ff10f9908be8d6953a83e345f444c402d805a2eb43174065876645fc1f287af0f9e08bc1a4402d878e25fc016899305660992016c1f100ca2764347802d13a20f1c4bf803b13ae26941b9831312a222744b486cd1c1e1d3c09f842f0efd0c4e8c08d2e84cb07c4007802d13a23f844ed41f180ca1a3c01d89d71386341c416408994fe15ac82a40678d7227f41fc808880cb0f1c4bf802d13a201944c98067217a10a41b5803b13ae26941878c7d027f0ac41d6889b114a201c3bb8345068e0fac1f4822f1241019e50e89db1a36275401d89d7134a019c4a8816912d20c942cf86d10076275c4ed8d1b13aa019c4a8816912d2167c4d28295064a226c4508899114a2b2c4418a290eee0eb45fc8d6721c62bac0e0836f20461b142a590a50d161afc6678cf5074d019e68d89d5134a019c4b481b11cd60b9a033c9a50076275c1d6920480cb276c1e3897f005a2744037875d13aa00ec1cb82b3067626944eb8a0118fa22843e9806512a205a44b482950b3e019c0c881ab0366077c0df86c5021f27ac97f80610e8a089c0f84067872e0acc17380a1031a2bb4481857a803b1e343bd801c80cb00ec4eb802d13a20f1c4bf8397066e270c4d28c7d114a1ddc1598a0113b601bc3ae89d506761c14062817300ce019411c83ef075633bcb088d6b192a0b8a033c9a502e6031401d89d718fa22943bb82b314020fac76a83ab12d233bc0d8971a80cb019427984ef1011019663e81731146215c44d8acb0a9211640878808805b019401689c30076275c4d2813f12a2282c45287771146215c44d8ae502e60c9c1e3897f13b6276468391f100ce33e43858353005e20a402f40658076275c4d2813f12a2282c44c8a29078e25fc03282b3186e264a032c03b13ae269409f8951141622943bb8173064e0f1c4bf826506d60e5c03283ea84cb00b42ab83c712fe276c01d89d704ca165c2ce901912d21d74362865b012a296c71f8f8f252a303c36f8a8d156204a48ea83cc84cb1c14016803b13ae269409f8951141622943bb88a310ae226c5658173064e0f1c4bf89db062617d41a9920717be1c9c4ea84db0a9219fc1f883ef0762202408d8264862700ec4eb89a5027e25445118a0a827f00ec4eb802d13860f1c4bf89db0626100433086c90f46226c45088a513b2220c3bb86f113260acc1cb868f0f6e0cac4b4813f13aa0f7e3ae83de827f00ec4eb89a5052a311452092f507e204fc13783ab02e207c48118209032a1e4a3dbc03b13ae485c17046f1862600ec4eb8661134a) (ReplayFast.packedGroup 6 0x1c1400789c7106229a436186c7138a152c083803b1a0e2ebc08088b7117606440c981db11061ddc2bb8bf907e20fa42fa817107560ed40bb81670e862722083c3b9121a4564208914b0cbd011e6d38fa2801f011c01b8027001e268c418802d0de6341c0838fef12f9041e0078047006e20c468383ff005a1bcc083836b19c5041e0078047006e009c41889a31a0e0ffc3ba894f065e1b0c91482b30855011e10b800f1062041c02384db03fe1d6c016801901ea13740eb897c81eb13744d14047820e003c10b80470a1a07fc3ad8019018f20c401686c3018e075c33d8586818f1b0c4d18eef00ff5a3c4d0404781ea003c4188183001e20c401680190df204b415680f500fe154463a81fd1182011c32280c6825b003c4188217005a25f44bc8d21025a1d6c2018018825b085c7c2897a820f003c41886c30a2e3acc512875b025a1d5207ac0f503fe01fc5218a1f020e04a4348952b06ce1774063412d8cd6144a07ac6910eb6290c07a85dd1d5d03d603f8a43143e041c3ad80f506b224aa083c6bb076d03d638b8a1f148601fc361812d0442041c07a869114120d8c03c8904818f1b0c063412d801e20c486e40c7a276162a03fc00f10621b0c6928ffa801f01fc096864504c611a400781090dae039c06384cd003240ac37c908717cd031e03f8263021211a40ea803707fe098c234800f0de601fc08486d701ce148c09686450d86031c3aa8019210e2cba063c07f04c604246cc86d7024e04b40638ded0cca1d92063c07f04c604246cc839308d214ec35e86b90d86213c063847d0dc21b7420e87c905c9031e03f826302121b5c23488bd1b32049c004805b224e1ae429d812d0d86125c16d82df0dd6161406341d58dae366409382fa837b1a446668a0882b3111421b85ee825b01fc751848280ff1b0c03f835b025a15445ca412d80fe0d743618ffb08d215545e1803f11ca056425190dd0d120d645af84cd081901fe1d586c3025a00b40ea84831ff6088c835853b0ad60f4445e831321be10d42198645273a389c00c86f91d661cec72c88c30ffa22b40de81bf247e25ec1568aaf00fe0bda2b5c48320d6290c2fa836b044615540ea812d07565b8c2b5939d0cd61a245af840d881a5c5a2b5c03707fe5cdc00c453b844600c43bc451387960f2408344cd8eb6170a241c10904c71b0c0ee41d5825a00b410b80370de61b0c1d581d50d7204248358395156e191425183cb0032393c460883d07fe368a0eac6c305663feca4b826303aa358c0ae84830946133410d834f1cb9133687b85ef24a2468a251c66d22bd120e2f490f7234610dc21a8494875304d41d442fbadc60bea0dec4512dd25c3c0de44518aaa031a200c83d1b450f6e22a800487af468c5ce43cd89ba26ca1dbc5df01f20d9a1d3c4dd1946451a130c16b077a0faa071c0e306c108e613b84db042e07fc38f85f509621b1c01d8eb528a223ec776422b8232266a02bca7f019d00ee00c89f6805b00b405491d304c2276402b897f0a26226c58789a50076275c115899306361abc11c89d10c420e9c3b3934315720dac94182c30882064400143a7805a02a48e989a50076275c02b897f0456264c11c89d1074e088c13089d90c421534289889b161e0c6c35783b706d64a0c16191c30d660644785800308824fe472b9280876f00b405491d3134a015c4bf822b132608e44e883a7043609844ec851311362b2c72f84db1aee16fa1d3c26113b200b405491d30c42153402b897f0a26226c587803b13ae269418d86af0be217b42289127000615d40c882c306d62ae434987668473269401d89d7005a015c4bf826113b202a48e9822b1326155c11c876720320e9c1db85c313850ede5dc84db26850e9e01d89d70aae40640548767005a474c13089d900ae25fc4d2822b132618a452187230076275c130848313b10dbe6e6908c847300ec4eb89a5005a1abc02b897f04c22764289889b161e0a9c05491d3159608ac4c9861b047210a4767928313861c9c6bb821b005a09844ec80a923a6186c1b842a78636445a11cc9a50076275c016805712fe0c6c289889b161e228c42b88a50eee02a44ed810f0f9a19d411c83530efa1e3211cc0a913b6015c4bf8513113228a4561803b13ae269418d802d0d5e3acc232410f8d5e0e043dd82c50e5a4102054c9b5134a015c4bf80a913aa09844ec8513113228a44328f371e3d02a605489d100ae25fc01d89d7134a0c6c8bb810e845b1a4415341a98c925a52087c03b13ae269401686af00ae25fc18d82610a26226c58780a913a21cac11587e30352043c4b441a9832e2b7c14b82c302361ea2087c9d31a2226d2054c9a500ae25fc115899304c2276405486210b7902a613089d90352269402b897f0456264c31a928313a602a44ea810f12d216a42a58513113228a47b781bf0392453c1d58bef038e379a0d4c9d3134a00ec4eb805712fe08ac4c9826113b202a44ea810f12d216a42a5851311362c3c18d802d0d5e15dc0c881a5035e0b0c0d489b506d60f6c613410f80ae25fc28988a50eee2284441889b161e00ec4eb89a5063600b4357893f0b3e0a545fc810f0b9e192452092e92045043e4d282950076275c02b897f0a2622943bb88a11106226c565831b214a128c4da807d0b7d015e13089d9134a00ec4eb82bf079a0f5c11c8969064a)) (q (ReplayFast.packedGroup 6 0x45c0718f031511045e5c683ff001e04640b389b309ba002c4dc896510fa3112071c6c301862da490780112d2e0cbc03d802d07fe003c08c918b1e06136c00c8a471c0626cc46180b1105e29bc48540c387fe003c08c875b1dce006205fc3cd0a8501ee00b807780320ffc0078ee7023100460618077017e11a436180110aa212ba008c0170032003c08c801100f64e9c0b380370eca49cc75a88c1118a2e34572888307ba563a03bc0bf001e232c08c82d5048601dc0fa807b022d02fe00788cb0232038c06180bf05aa16940fa84ab022f2a5c01b40bf81c6003c4658119017e33f43ad80191d3a390446187fd073e1ec4016800f02323904461883b1a3e23243bb87fd01c6154446586c32eea16c415e8f3503f102fe071800f023200b438088cb006e58ec270811721820af4ac980bf116a22ec41d87771a3e2fdc4a54117805a00dc270800f02321c041ff81cb0031038e46580e2818f347cb388839135226ac43680c681c7038c01683ff001e046405b894b12aa030c38a816d006e05dc4538117025a25120bbc6c30a9633d4257416d8e020dcc2fc84e119fe1c42096c00f02321c0433a85f702ce101a08bc6c32eea2532071c00f023200b438086c30d8e1fa441c883b15ca230c07183a51a6e5dd40b389b9228e00ec3ad963b1b5600da071c02d0fd220fc401883910da003c08c86c7057a0ac4793921d05f200ec4d483ab02ee26ac0b380c7134e289c0fa88ab006d031e38091aa818709dc13a8036816b0a1c460409b801e1d82049c17f033d011e205820e801f1b0c04980c30bea003c2d2854b0e2629f2007c047018617d40078a69010200dc13b807b0e4e1c840b3802d09b61d6c00c851b1795011e04980470b62003c06180c7010200dc2cb8a6904ee02d47474047801e030c0638081006e17d402392830a121c7c3ad801914d209dc0b3807b005a024c05a851b0e6223243bb88c310c25bb41b586c3013602b469880c106020ee41f493bb052a17dc4b640c7818617d405a80930d86152c2d2857704a61c4c0da40c38186169402386c3016a024c29c854b022e3d4423d86e507f209ec08487130d7a031c096800f02da1d6cb60973d01c505b614092830ec904b602380c30b4a024c05a81930a961b0c2c88b97039a1c4c3468df28187030c09685ab0126011c00786c302da00b423480ab24fe07540028105276a2cc20eac05d140e1aec082973083272c4c5c7416d818604b400c80c304ee00dc28d816c818702d40498047001e29a406181930eb605ee75a817a8327003c061807b005a059c53480191d661cc4460883d0966003c061807b1d6629a40b380190e62231444188c3005a02d404980470472026c056969f2c05030e0498047001e29a401b83ff018612742d88193002e11a400c896f24fe1c1c011841709b611320c9c02d006e0ffc0b6c00f14d2419a061c0b5001e024c534817a8183258c54389a8816b024c02380c3056602d40168469015636bc93f8ef901820bf205ac4b1008e085c05a803704ea1d9475a8093018622aa05ac093008e030c10b8037002e22ac10b812d001e059c00b80a9006e024c02380c314d201f404083ff080220e443f889f016a05b40c1cd1f129505b66c4869a816b347c4a24093808e003c53486c3010a024c10b82d52eea00dc00883ff005a10042708853015f14f42a14093812600dc0238085001e0ffc0b68011016a02ba0b6c0470b661ee43604101941e0422063c54b0d2236ba05ac093006e003c534802d01025a346d640af805a25e45bc89468127011c042809301371d6c00c800f04ee059c03d8a6917ce230cb4f87bc8127003c03d80471d6a0f844bd8047010a0ab40078a692cd62532023c047004e00dc04d875b2102145c049920f004e00dc10b8831005a003c53484dd1dde00b426e87751f5a251a049c09b008e009c01b875b2102003c13b8217106229a40838093073602bc7c2817a815f433c36183331cf202bc37386e90b62242a04dc0c7008e009c01b821704ee003c53480b512f226a44d58963055a3e444d3809b134102d60238027006e09dc0638019001e059c10b8831005a146c0eb895f12f602d48d340c78032011c4188027006e085c01684dd0a36031a023c831005a003c4e389a3020200dc13b8217139225f41568303008e00641dc8489037e060c0b680071c1905b6361816c8307059c99280b51365011e0078101006e09dc0b382170eb6011c9928107840a0ccc5714047820200dc3ad88311d96085c4be82ad001e29a490780468203268c00789c7106200b453487050202041c683812d02ce27242fc8dab0d0222dc4d98457110616c4622896707fe1dd4421894e825b16ac32d875f26922cec9688eff0d5607bc28841078e0a268c00789c7106200b453480191a0e18fc6a78dd7118227245728235175e25f2080c9a3020e25f4080886b0031040609689a3020e25f41c1810112ce5d1c0bb875f0a2e0eac9078837129d04b6083897d055a268c00789c71392295409688ae80db01b45f7412d801e29a444541078202259c00789c7106200b45348d37139236ac4d988b52d2e20ec1ff8e0a82031c144d18831005a1b0c080897d04ea27242cd89b3138a23b44a78d070ce504060e789a3001e271c53482bf020217fca2d8cdf0fe222d4993410193460e0c156830b0b2e) (q (ReplayFast.packedGroup 6 0x27d2019c4b10072005c23680370206195c0a881050aaa1a442cc87ef0322114474688d1006500e64f186ef03d900de00b846d0d2200dc025836306ce41ac10d902914d6026c03f8038813740a40b0815d09b2542c6b1407f802e11b4348804b06ce086c835902914d6498426d86ef007605bc4e789e500ef0c345dc404b806e005c236804b23460e54210809f038a154452e404b802e11b401b80770dde00ec1b586911316026c36b809f06260eac09a804b00fe27940c8830d1af1026e00b846d006e01dc713809b0156003cb6a90752052005c377898b136200ec1b5869109621abc05c80430262358c058815f000a08841b483ab17f61fec4018b0f114a0b0c9ff8191061a158c0f640b98436095c51e40aba052005c03b86ef131611b404d803b06d61a4435783a902de02fc85789e5010e0eac1868d630d9602c444c8a292a81026e00b80770dde1dac01d4077801e27d44d7830f001e005c4fa803708da1a4403b91a3072a1084917809f038a273481484db09b200e462b815f19d901de4d7898906d600dc00b846d0d22248c03b809b013e0c4c09a85f50096278c03f819119b6322c3f9407f802e11b436b855504464eac57b807f09a5026e00789f5002e11b434890291ac602c405c8bfa80ef04c464d96e3069e28f201bc00f002e11b434886af00ee108421185e30bce176c1b48367272a0eac5d8881b06d6468c00280ab152601fc26984db026a0ea425e809b1ac6021c05f86ef006d02fe00b803b02de262c4f2830d2105026e00b846d2772026c00781bf15261abc4fa89f9135e443405cc8031fa101fe0078a93002e1abc814809b13ea262403f86cc8137003c54986af0dde00ec4d8898b18fa01fe44c8d7b145228da03bc01708da01dc26c84d52052088c101803120d501de007801708da1a4403b86450a2e114c11e9029038a136c930881b06c60dac7b98cb71ac6021c01b86ef139e38a44d88c57012e0c9c4ae4077843642bc1b3828504ae17c435c880509b1013600b846d020a131c00b846d020603f415c82230aaa080c2228031008653c412a804d277100e600b846d007204142638a9e8073005c2368691007200fc09a952b29e20d640024039802e11b401c82230aaa2ad201cc00f002e11b434884db13ea40a44d780390846136428b8cb312b601dc6b180b109361f94187833c80ef026401b4039802e11b4002834d031500de00789cd13ea021c23b8acb1136315c01b80970ce100de00789f506122622013c6f90975007e00b8c3301510066366803a802327f4391400f801e046436186c70022009c0e7801912f2336401c8fcd129602dc4d0801f13465984183803b002e02a43ad87e9006e0a1c41c401f816e2aec644808b09de0dd41bb801f019500e600c80270d8601fa00cc00f003200446e5809b0fbd006600c8011001e046436380770076005c4a080a900720c0c1b683ad004e206442288b51eea1eec5f983e9157e00dc3ad83ff2182483c4428e4309be216a03bc0390606003c08c8027039e00446e5809b07fe330472088c90eee0c0c1b6800d054a02e44594039804e004436180770071026e00781190d8e1c0437d80c280ef19ecb1840398022003c08c83ad004e372c36186c7007200ec00b867b196900e600880270d8619ec3de402780ee009c00c8011001e046400b80a912821c0401c807d020e1d6c01b939907fe100440b826a8073003c08c801701521c0400c80111282372c01c897912c6269c18289091f2200dc4d4875b04f100e600c8011001e046400b894101525bc404d8ecd1302257c01c80370eb609e40b381fb09b602fa04dc0190022003c08c8017128202a43808dcb06da026c87180c7006e1384b2840c7802e02a400883ff001e372c00c81190eb609e40fd896d09b618e204dc00f0232005c0548701003200440138817050e00dc3ad827902f5009e03b8027006e1d6c00881070135009e03b8017004e02a204dc077002e0064008800f0eb6026c13c8b6c804f009c06389a28073003c08c83ad00221bd49cc8038818f003c08c83ad0e020064008802709c227244be8aa112cd030e0168017007502fe4bc8981130621f4b7940b5927e408a03bc00f02320044059401980323bfc1808277006e005c05484e1004e00440078119016a25f44d18287155a1fec40b80771ace3aa419881d112cd02d613b803700321d7c58992a3001e2a5c08c4019801e046400880190165021603e897a8033006413b8037004e003c08c86f5002202144be89a3050e0ecc1744085810a006413b80370022003c08c83ff0f7a02d466e400b801626ea057c017015102b6bce89a680f7146c7734077806e01dc01396f880ef00dc013800f0232241c09e4011801e0464008807b00ee00dc683802713462bbc45a87fd227a26ca03bc01100f61b0c05685a50a9601dc3ad83a5067d02b600880ad07fe003c08c80af129e59c44d140af815e02fc05683ff001e229a05fc07b005a13742d880ad04ee003c08c870107fe1b1c05f803b1dfa059c15880c70fbe3c8c4aa40bf8b6209dc27483a6815f0044056807b005a0ffc4d984dd1e9602ba056d6971342030c102920f00225a5c13b80ad00f600b41ff800f02321b0c36380e3017e21445618015022e3c0c01d40e3818608149078277015a5a5c008807b005a003c08c86c302ca) (ReplayFast.packedGroup 6 0x2a626e882c810b25ec06d821d0856261405780850152262419c8981020e169c36f86cd15ce50c2042c21d015e108c44d8acb010a2fa44be4085843a108c44d80850cca154441e82ab0d5e02bc63681091d9a12ec6e580e70626290c8354085885608745658439089a0214212444d815e1374042897c8873260c4c2931901b510ae357821d015e108c44d883d085625f426e84391cee296a21cc0af085625f410e8439131110ae10e8423015e1d5c215443989ce20b406d443789ce30ca219c2b11e0110ae4c48ecd08411096239897c88471b3406d44218606226a20fc87516f90c2e187830b02cd1076879822a882f36d476d4411856223c2206c09f2ae5026e27b809a86a3147c1a8440b84d64f02203cc6f28a510060209760842300cc108405d86260172067ccf5019d0c7637e831c87ff21642af43f18962143a004c4b100110f862588d2487bb12c421243d1896214c2016c4d700590f36268802c8793134c0164105820a00b21dbc5b700590ec625f802c875313fc01643a78a0600b21d2c50700590e4e263802c81ef03dc01640fd81fa00b2081c10300590e0e261802c86ef140401643758a0a00b21aec42300590d6e210802c869f40a4016434d88d200b21a1c7050066286219fc7050066379219ec70500661c3a19cc705006633e219bc70500662eba199c6f911a90c26184841e86631bdc489432f8e0a2cf2186c6ff0acd084610880e2860f565c06342138dea084a182c5bb0a590c0e3798400819f27f406742fd887a2a3a17dc6f90a510be61cb833685d316b422e42db8082458a16ac6c9022d0b369c9803a8587153416642bd8cba30c215cc54b1df50aa62a88d0c854b0cac2e042858f7e04b2085c2b90215068631281a085030c3401d40ff81fe0422027c017009d09e676c80e284ef152c39b4275ae8a036a135d417022d098ead78134849f3a4c01d4243876200ca11ecc73006508e626c802c846b1bec39a40dd86da3d6a007c00f01b908760078a92842f003c5ea420f801e24a2105c00f1261081600784808407003c34e41fd801e0aa20fcc00f0da907d6007888e83db003c76041db801e132a0eac00f26a10746007942e8397003c9ba41c5801e4f9a0cfc00f2951064e00791ec8317003c4934185801e4eba0bfc00f174105ee00793d682ef003c93c416f801e4d0a0b6c00f0671059e007897082bf003c4d64151801e1d9a09ec00f095104d600789e8825b003c4f74119801e1d8a08bc00f13e9041e007876881cb003c25640e3801e272a06dc00f130d032e0078958818f003c4f040c3801e172a05cc30f1d2d02ae00789f5139613c400b803b006624a470f822b015600b405f80b9007e108423540bf89e23e3438740b9801e52a4a7e83ab181a1cd2055c4f1002e00ec10e8735187222bc4288cd50e1d02a6270898881370e1c0b88ce48097042400987a7283e124a00bc0b90caa005c189855118ea1b142c585af039a018200bc0b90caa15442f686c5017e02ac0258017015201840c28f5d0b2e16bc06186c91136031c04e85190135031e58780c7133a278c4b988f31311031e572801701524e6455f40c3801e005c4fa899b1d5a01346588aee8173187c06186c501721a6459a8fd50ede2a62061c5510caa1b144f5858b0d8a19542d786990ea242d43a98161089e2a7c82140ab801e02fc05589ac817f186c5ef875d168602fc30d85210caa005c09a83a1049e09242e28b9324c502fe30d875d0a4219547c78721231642f42a3843723f902e63628f02815702ac2a886c50caa297a055c6c9002e0394019889b107a005c0548cd90965027e00792a90ff226b2025c6550095026e01980170152341c6894063801e26f2026c00f002e02a4494803313ea3ab4259404b8d8a3fd201bc017015200cc68384b6806700cc81d8017272100ce01991d70cca00cc02591d7149600cc8eb820b009601340318691013600b437980370bd2113c29983cb013e1cfc348915d0b1601841a181cc813f2a148eb409ba2ba0da42f783cb1c35018e019804b006e082c2a8805d8bda018c2f5404d8066013440e91d6809b003c01991d7005a1bcc4fa89af061e0eac35786e3001e00b437986cd13e9012e019820b0096153401b804d00ba1fda026c5d323ad012e2fa804b009901fe007876916dd01360078033005a1bcc4fa941713c626bc5118c228097187c30e8033005a1bcc8eb86c5009625cc8bc8f5c8097003c019802d0de626bc4f185f513ea1674511864080731db443d4037801e00cc01686f313ea082c8eb82230aaa2a7c18985f5087200dc8358a3f234600e4b8b80951bb900e6019820b153e475c751803720d600b437983130872468c4c4836b135e0f241d5861902a21b142af806112e606fc2624037801e00cc01686f30416475c4fa8ea3135e0c3c54f82230aaa0f241d5868906261abc01b861902a21b142af806112e606fc5168900806f00cc8eb8bc32e2e00dc3a08699166900de019877323ad00ce00b846d006e040c34881050446155401985f31b1a0c4c51d83d4806700dc00b846d020a1a4408180fd009a00cc06d88bd099e00e2019c037009a005c2368103020a1a4407e80330072176c26892d31b4100e62aa950d0932010c00296e11d1900ce00b846d006e040c32b8039020a088c2678a57006500e6007803b0dde)))) (q (q (ReplayFast.packedGroup 6 0x5bc2fe85fb09b603c623680f0809303cc01d8027018e04d42fa81d1089a0544024811683a3009c063809b01c606bc079815f019605cc2fa81d10366168c1058117023213c4b86847308ae2c5a105c20f08a6136c5f581f883a3009c06385f51e5506be079803b0136032c0af8027018e17d40e881af01c6479413b80da835f009c06381d1089a16ec2fa81f9035e02260d88b53011215f20d7c027018e074422681f9039e057c04d80cb055604d42fa80db033e0c6421a81a5035e082c49b80428417042430286070bf2032c0b9810d0f121fac14c907d01f220646b1883b0162083c24d41d181e6009c06385f5022e07440fc8ec502a2082c21ac48500c5082e0d78d770e4e24dc94141d1804e045c079803b02be026c0658173018e17d407181d101b60abc18c808b0456082c0c881af086a05bc393867506d64a0c16584290fea2c3c56b88171832481c0db443589b643b428d8283874a120a105c0db01c6032c0af820b25061c9c26d8282883704146b1420b84160a0e10790ec8417136c26e816f0b7615f42bb84350d72153c082802c83a3009c06385f504ed058617c839702430b8c1709611012503ce057809b0196057c01380c7041e03cc5b980e281e7057c06580f303f20be40b040f3815e22a408b409b8136038c01380c70bea07e415680db05f20482024c06f009208aa078c03b055e03c433a80f3036e230c4178c1881e300ec0968ca32295026e107809b007602bc26e8ba5015e13743578edc8137026c15680db02be1abc90081170bea07e441780f0836f00bc43986168137083c0af86af026a17e43038605013600bc3c388290f3e0ab427886af0136031404784771596214c22d854082c30ab406d4121822e11341418062804f106c156802681e70afc0af86f71aa6330c39a845d09021934076851b0f9a1ebc3ea820d011a0e040798121102d009e2fa81350aae07440b080270416106c0e2822b0076036c5f581b71ad6021c2fa8beb09b61bdcb6b44818dee354c3268480836f08ac06d8397055604d401d86f700b2024c244812901ce136c0af803b036e010c1ba851b1046353a0dbc1ad036d12260948009034e120e1ba8042836f04a42ab8471036e01041f88104812743dca9580928903330c3e8405980b2024c0c3446d877a0eec876846d0a361bb4079446d811605cc1de83bb179220d401583810f15106e013813502c200ec37b86030c02083c3ef88551186057c661913908361cc2106c15f01b61bdc399845d0c9a03b43e6820d29c9117637b8cc30e3a1cca105c20f02c23b9c01d40dd877e0cec0af80dd1cc501260af82af01b61c8485e871f09b60dd428d801508da2302013c55703a2038c0b0845d0bea009c024803b06ee1c9c09a86f70aae082c043803b02be08ac1d9836b164a230c46487f10eee1204052825a89030dac0af80cb013e317a23dc3cd1f9600b20abcf651c72055c1e4420b8076057c1bb872706d60d3409a849509220c7c11583b304150c7e7b28435207e4e341e494f31d3e049c664420b86ee0d34016820b01ce49d4022404986ee1c9c1b5834d17d64a0c02480cb01d6018a12dc0db043a47e2075c49f160501260af81c5009103a655883c88093036c09a803b0dee3cf2013c15f0aae074409a81610076180c30085f50a3603ac01380e907761ce4463885700920c7c653825b000a00ec071822b026a1bdc065847b17d60e5c15991d11aee091c0c3431f8076146c0af83bb0e72231c42b822b0dee03bc06580e300760d6423d8beb072e0acc8e8831f235d11ee28d811182be2eec06d40ef994e057a024c03b0a360eec39c88c1107a04d437b84e30f0e1ecc271804901de12ea074c02701d103b60b8816b005503a62ab81d101d608ac0b0803b0a36057c09a86f70c0618042fb85f501da04440b880e9077a1db4414803b08b62c7a074c15f02e200ec28d87391182231c41e88570a8a0d2c01d851b01d212da088c5f501da146c0af87cf0fa20ef439c88c710ae209a076c51b02be136c271872717d61f3c1b587d1077a05ac39c820d103d009e0b0803b0a3604d430186010bee03b40888027107a3882088c03b0c9a146c0af86f7077a1c743e684e302e212e441e88530db503b609a8161007619342ab81d101d608ac28d815f0dee180c30085f701ce03b41d583bd15e61c7406d820d0fce1f34271817107020444259884510921fc43bb8cad053103b601d851b0bea1cd446088c9107a1ddc0768f1517d503b60af80db01da08360c280da81db146c3dd87cf0fa2098482784b281d7058401d815f01d6230400a40eb82c200ec28d81350c02180c075886d107a1bdc2ec84b3041a138c23d84ba81d720f428d864d01d6138c24040eb8dee193425c80ed01d600aa240c02708f71f3c07687d0862f0c5c11541618aae074422e85f50eba296c4328ab102c2001415e806288db1bf4619446b89b61c6cb0644698e5226ea22ec135025a17dc0634007800e2722229c473166e329a227c4e70e12271c6ef89c8889b04d42fc812c88730dcc384815f1356284c4d3442b8cca10962f6842384f60182168cc6f2ad5021606d80af043a02144bd842313020b442cb85ad0b6a1b2c4c2889b161a3f944c185510cca01842ac85f50d510b4606d821d179e021405782d11c8a260a211c97b01b60874057807d12fa) (ReplayFast.packedGroup 6 0x55e12180c880970f145f5403f869a11ec0ab848c803f00fc6bb89fd003e0a6c977804b014a0e44061839f0d761adc555439f807e012c8e88191053600744fe92ef03ea36944db429b807e35dc00f8cfd13fa14241bb801d052e054402580a507221e3c14d8e9d073e1b4214dc2b31bd6086c0c3835907ba1052025c01f007e35dc314829b13fa039402544279aee18a414d8012861b5b1c2a141ad943a06b200fc01d052e00fc4fe830d25de07d4368889b06ee136c4dc86fd0a32007a186c03f13fa35dc1bb84db003a0a5c21380a507221e3c368889b113220f456184491d3a388c4f689e5133e0c344ba444985b6502c07383ab1c4627b428c86fd096d06b617381a7035910d64fe85091aee042c21a4427807e27f428483fd084d06b60d682e6886b0acc9d081ad835a07f2213c297003a00fc1bb80e508de124c07f8e9d081b1b341cfc8991586388c4e040ff8216004a01fc03f0e4e17d4977805703ea007414b80ff1ebe064c35e91d1032238c207fc1f50da2228c582889b161a17d407f80870ab2103219aca471f121cc217ccadb2036388a16fc2df135223844d542df8a4a388c523943f11c22662163c39f1331080e37c8525259907061dc914a807f1c9c391815116161a6401f86b5021232ac945403f80221c9c7af81928023004401f815082f3029419a4067a17a0e5c67a863507f2019c2438494826f054439140ff9ebe080a07cc2e705c6068c0b640e186b611ea00ec2c7003a33f402b815f052e054407c80e101fe0782070c0a501c20b7c85e40e18e5604b42e680c70e4e17d40318a1d01c247440b3821703220a542ae8867161a1f5c3bb887f21262fe46c481c111c503e6163801d19fa0544057815f019603e426d867281f30b1c00e8cfd02a2057c07c822b0196083cb3840f9872e0acc5f581e32a96189c1eb8179014e05b409b93a1034603e2163c01d19fa186c16382f91aee142c38d8a830aa2194c91c8247143a05da163d2ef007607960af82d701950076163803b25de04b4013813500ae031c0af8297084e35dc1ce8435018a02941c88167042e0a5450e91d1032215744338b0d0fae1ddc43f81e517f206a400e4435884e136c163803b015e057c33980ca884f0b1c01d92ef00ae119c21380a500c6287419a84010085109e02b82c700764bbc23380af02be032c1078d1f107e59c43d5822b00c64c141cb82b3010e100417182e7008605b40d183f314f50b1e09a8057018e057c1dc82c72d8a04b2163c1350dee057c1dc82c709b60ddc6bb8d4f0a36230441e82d7237a032c25b81f9014a039c16d42c782be0b5c0659295084e18cc34c87190d1a018c50e9535058e474435c8fb2884f057c16b80cb05f30294a7982df866a018a02bc9fd19ea033c02b82f9014e2bb4a79872707f2121a01fc62b13fa33d4a7980cf00ae1c9c01f804105be3a4220ac65724c50f163918b0b02a10cd61f9833487230e74524430b861e268216cc20f061e336214bc09f045a05544d0830f00c508b6185927102bd05ee1a683772a6a05440c992a108865412005c5750af6165c0c882d8800f4e9c147802713ba166436488a50eee17d41318007076a3072003d3a7004e27741e280070c1618343c3880f0f0a1e7414785990d9222943bb8899145202042fa8263076a5aa41f481732b6a0dac3908091001602141c88a831ace07044b6400b855a0c6c9d385990d9222943bb88a310ae2264514860d0c1617d414b908312da0dac1b683810e4e05ec3e687cf09b6042c08487e101621054b5481652b6a002c24f8341091608b220ac9150a3a1f42190c3b506410f162cc86c911360c8e5658be9015d09f62cb85af04fa059a121ce2304850c6627e87871099090e1bb834d0e560544391871f06d6097428b87350d5e090c685821d0d3e07fc9838c5c84bb1c7c3918257079a0f24540825c8597039424842a986ba0f32118c5bb0461094605382770b5234b41fc80430026071c128428b86b617c2133c0fd1d0e04120dbc18106b648ac01683cd02b606da0d2c1a5038e11420e8c64b0fa104be09781d0830315443338180847f082c2f5421f8bd65044105c35b008507466bf87d0836f001410f82a883030d742f54089820a0f22036c3c50f1901262dd8088807b0b8c17381b102d9009e01380c7009200ec3628663009200ec22681170302036c01380c70a961b1405785f5007a16a407980f10aee10540c8815f043a01b4115836d00c601f40718c9109ba2b3a036c5a90a9615d403183f5250601b201ec0490076113408b818101b6009c063854b015e17d4031807d0b4e038c2bb84dd032211cc41a815f15ba336c1b5836d0e4e00f411541b58d8a198a0c0c0490076009c06386c50a9617d413b818100c6169c53e41818bea152c0d585770b4e018a01ec5770aea233c35684410e360fc401e8129036a06041b34049826a1bdc3958049038a3c3a0d7c5bb01e604142dd83c904720e941ba84272b7e010c22482a1051505be940872106ea4a0a079c54f1ac1011e133804681e3152c2d48dfe8137051439a40498092009c063808b80fa018a024c09b0196057c0d78167064603cc0b98027026a038c02480db0166022c0b780f1085a10bc59c416f847e09049038b11059503c60b786750076057c8f281b709e603c20b7c03b02be479408b85f5025a)) (q (ReplayFast.packedGroup 6 0xa9c602806681af03ac00880db02be083c0bc81d701ad05e6075801101b604d437b820f024f2eec0af40eb81d6004410e8047808e1b32075c03f01ae004410e80d50d9a22645618179024d028e24f80eb09224a0c051829a82f3004410e86cd113228a456181790d5e371c37b8ac71eee119439c82430f2a3daa0bcc011043a0362093c377024d035e1bb85c302a2186c06b8726824f00443de8419093e2c9409f8c5c81af078494140d586ee004428b83c901fa0a6c1cc928307e60e2a01fc9c100c600fc0bc834c80cf150c7f88318807f004401f806701aa00ec34a8d17112e267a06ac067007e00440cd821d05f1019e03382031381019e1bb803f00ce00445a1861b0e4e0dac6b9812707423324124825307fa1254246808701ca035406b80990aaa28fc349820701664f8c1158977043a316a101c063007e004410e86cd11322b0c0fdcc6f03e7147c731403f9382018c01f837702f300440bc403f80ce004401f861b0e4e4a0c1cd806303c20f444e0821d0d9a226456181e11c46451c1d586451d461a440f98491092a039481f843b2ede08841ab8d6308aa2f6a0f9cea3013203940958feb211212340b1903f08765dbc11083da83c30d6c01681cb84ce040c32b403f80c600fc4e04179843a1b340a7c899158631aa01fc011043a1b3444c8ac3007e00440338131053605e4248849501ca40fc1c883cd029e040c0829153261a072c0efc5af03d105e6098829b07320dac033918d0022021c0ef81e1207e0e441e681030132145c8a9821d02f2165c0f4878e83c3077c24680d701aa021c10e81e102f2165c3c792090d2e02640f4c1c70a2105e6366889b161e05e49ab91f908310786abc8ecc83bf03947f58391091904c607e8391092a123405180e480cf0044064815100ce04c41bb8d770a16077c0f9824900c6087456d91470c8a154491c41df83be018a098c06702a200440f081f30e3e35cc50f813121c1078600881fa83bf08743668ac505bd019e0a880c90022170c031821d0d9a019c44c83771586080a033c1510b860324008821d0d9a2264561820300220874366889915860544391836b03ea1a7c24a80870b8605e406480670a2e4b320d6c3b326ad066e0af803b062e036a0c1c52506c905ee2cb80f308d105e63578dc718ba0c6c84141278262049c0b5c495207e00b20adc98b130623844c2413f8b8603ac518928481ff165c507821681f3260c7e0897904ea27ea070c34d20920f32033c34d04b9011e44c8ac3007f226c41e8e230676451c13783328047011c54e401d8f9e0c82008c011217a142401f81791342004485e8509007e05e41cb83d3052e00441b5801d217a1424033803f02f2008c97781f50da222943bb83eb07d20e5c0708899145210a40b8816b01f24bd414782932e261b4444d8b0d014a2874a108b8912c903e60358c8081c305e4637898f02f207d40cd4023802242f4284803f02f2268400890bd0a120074033839d072e0a5c74e802319fa054407086cd11322b0c71189e5133e0a041588e8081c3189c284834d06b60f340168ab102b6195c95b402380220e5c74e90bd0a1200fc0bc801d052e103400890bd0a1200fc00e80a500ce10a41cb836b052e0d340bd8023092a18c418f83cd0a2e1b3463788991586398c09f899e804714241a6802301c21242067c9f307662662056ce2313e500fe00890bd0a12019c1cb836b003a0a5c01f80af25de04dc05680cf01fe22645aa80f8826f1b3464f8182815b04dc07f8899114a28a45aa877707d605cc05687e91292166473d82f51d0104de868895681f30eb407c40ff941a146445340cf8b02266201fc011217a0e5c00e8297007e33f40a880cf1272015c1ad40cf80220e5c00e80cf13823a747308d3e80af3a7402b86cc819f00fc00890bd072e14241a6835b08f60b2a02bc899158628a4711801f9362007c4ae403f80220e5c74e836b003a0a5c63786cd11322b0c59289b121a22572011c34d007e124200fcc37133d004600f8a1d0022008c2378a508047007c01180a5019e28742a9801125de085c39582e70322173400e82970e4e17d43688c71114222644d389df12d64eec44187d316aa0a7462281df04da238a011c02313fa35dc02b81ac81f3347c4a44057803e109c011c137003e552c05380f903c1007e00f801d052e004405792ef00ae008c50e815523a2064407f84db042e1b446d2889b13ba040641e86fd07d903fe50e80a502f21c9c200863c8047008c008805725de007c07f81ad1aed03fe07c872701fe125207cc6bd01f2042207fc3f3035a18f2011c011004611bc36282d280471c9c50e8ef901fe008c008805725de007c0bb8c6d04aa11f4125863c81ff004400f8a1d0d8a3be42da810118d9004600e829701fe28742a991d1002228bc0c8813706ee05f457a839e82fb0eac8d78e9c826f03fc00f8a1d23a2029424f81372a6a09643d386b502fa2cfca98858c81ff07a407f837709b6007414b84350d9a3a7444c8ac31c4626c4339895c878b2b6c8a3439f93ca093c6d241e981fe04dc59f9531143a0b9c171816d03d214421c8c02d1eca0f22186c6f91c4614941d584b701ce33ba14dc29b026d03fe00e8d3f1132228c56188570722136c1bb80ff1d3a1464711830c81ff03fc1c8c8991586029c00e804b1d3a055c14dcb0b0e4d) (q (ReplayFast.packedGroup 6 0x226c58788a50eee28a4130851f19b62abc1568465032e22ca025c14d0bea3614025802282af277c62189dc81f303247c48dc719b21cc2078c27518ba3f047668d4a8047032419d8023039e03e410e80f10d9a226c4508899161a2b2c4418ac31452002c4488ecf183233442cc8d011021012e1cb804a829b05440648007138e272462188c315fa1b24366827900de08720a2c21b06dd04fe2d782b682170c0410e924f045903fe637848e81e3371c075c14312f1035e13d8e1681ab07e43ef40d38df2149463040c192ce516c8494023842e0754011815f026a031c61e816680474da444d88a111322c344418ac3265221b458686f70c8e580c34180c10526008c9dd40bb8b322dea05ac30f1acd028e50f823e8137074c6f080398072193a04cc89915864652048c6cd01a6226a011cc8d2296191c0a6802281130f8403c405baa4a5844854403f869e0222005c9a713ba27940e089de800f001c03e8063000e01f44d0800700fa001c0058621007e00462a686650bda1b1455585a90845002e01f800b002208746e580af013226e2005c00700fa001c7628011007e0214057821d01221884005866d0e8a016c35e8109250e078c36b8b810a3206441b580e7113635ec7fb400b8a9a18841898dfb021235dc0054091807e15e40088085000e02445398109250e05ec08581910e4e0dac6bc4091807e1b140038579002202142fa8aed021a29cc08492db170211a44dc889b114222645878883145226ec4b281a914820ab47bb80b480b715347628085001635dc6fd873d2201002e2a686210e4e0dac94183f9092a021c005403f800e00fc03e89a0807f004410e800700fa016c8018191007e02444c78c5917e1024600385a30c56400c49b801125061a443938d77021603c41238ad3030e0d645c1403f800e01f401f40678ede144202dc011043a001c2ab847101920544762898f076600fc157836d168a055c46188c90fe22bf43bb8bf1058a45d450587bb033a1f0c3d08090807f00444bd40078022087401f8007001e016c096805b002200fc042815f000e08ac03388171eea0db405783ad21c60fa4147822b075a1c04459841c80cf004401f808500b6001c11580af0e023af202dc011043a001c01f8085015e016c4ca87011d7d016e02d8011000e00fc6e5821d010a1b3444c8067002e026c2cc86cd1136154433286c5015e3b4c380898f10be2f946d4409b8d9a22943bb8899145226641b691510f2e08a46b340998d9a391444d4067882e263202dc011043a001c36682d11135003e362875d0a7d001e008803f0af2001c35a8109001e016c033815f018e04b40428665043a3a8c1d583cb0d0e01840b381bf032e1282033c05b000e042435a86b9007e004410e86cd1136226441e8a290022087411180af0cca48e4751839b075641ac2ca80e7037e14641fd84ba80b700fc00381090d6a1ae42bc80ff007e02bc02d8135004e031c00880850dfa0d7a02dc00702121ad435c803f0af203fc00386b5002200fc2bc8109001e1c1410e86cd015e226c19d813f015e021402d821d0d9a226428c88a310ae22843e9889b00ce03148bb8099031625b44d48b0d014602ec26f8430813316d4623406796aa02bc1568fe520dd016e4f386fd01a9003e0038109001e00fc2bc86b50d72018433281c70186162a007c063136e004410e803f0af226ec8bb89b8800f001c01f809b0af2031c008808501ae04d415680af0dfa1b14107812d010a3e8c7c880b1016e059c06585b50042127cb7e805b188e4b8c04c977d001d001e01f80af00ce1bf435780eb002208743668899010a228c42b8a2911362c3c2bc80d713ba26a42cc82a7014627740578b0d1eee1564003860b2e29019e0758011043a1b3401f80af010a226c06b8067027f27746848e4481d7004410e86cd007e02bc042889b0af23c1c37e80d713cd026e031803f013602bc37e89b901af1b140ee409b813626da06ac2ad1e8d026e01f801101360212051c17109c62dd204dc5791376019e1568fa4807f004401f809b00ce00ec34a8d17133e279405188970699028e0088d170d2a262c4cf89b106da006444d8b0f058a021c01d82a7114a1ddc064867527da073c44b8f7506da0ddc248849f12ba05cc7ff8299075e1012033c09b0022019c1a6819b069a1be4815821d29121b32033c01100ce036c0af809b04560db41d986fb007e083c5238f3d1186032c3f8819b093e004406d815f04560db41bb8491010e096a033c011043a026c366889b11322b0c03386f90306388c8a380a31d7a2632051c26f0e5e1be441e8a470289019e008821d0d9a22943bb88a310ae22645aa8ac311362c3c04d803f08e21c141bb81fb0a3e0d9405186af1a161bec30d898d132a1c9c24d810f054e0dac05880671af60b140b281731b52021c1a089488147004410e86cd0136226456181f281370044051834d0212026c4c5803b136203245c0889b01a627b430d86530625026e008833b014640ac04d815f01b6075c1a6409b869a1be410e86cd1136226441e8ac318ca026a051c01101ae1a544f280191146215c582889916aa226c5878b0d019219d44d8898b007e028c06989ed0502146401d8f13055a127c09f82a709b62dd43c0817106a610b42ac40a3807626c4008898b08e21c141bb80d5014625740b982ad016e) (ReplayFast.packedGroup 6 0x18ac13b822d0d9a226456186f70a3e0f94731401b800e273c37b89a3061e07c4366400d943a025c17240038036000c09a8027000e038c006803b0dee057c01488c311821f7c436803b05561bdc00081f9072e018c2d685d70ba2082432291af030e4c3c288401b8006083a006c0db00761bdc0af81c5043a0ab4420888b102e230441587ed22ea3b3c1064003816626c463e80070166273c44d8acb17d202cc001898b043a001c4e789b11146215c00d913911322d5444d8acb13ca27b47678f4f133e050c357800d0b2e093c4e0829d11362c3c15387cd0fb21f3c44c8f4f043a22943bb8a2910da2b2c000847309b61a443e8844b1b9e37848a783e9037e42ac1b581bb0a22175402c85f503da1a5c392400d939e279444d8acb1d9e228c42b913902861abc44c8b55053a226c58782a70f9e1f344528777113228a45658c7f1b4a1f4422582c1001a453a001c0b30ed6000c63786af11322d5414e801c80070004001801b000e02cc4d88023049e22645aa889b1596273c4208f13024e03fa011c9ed193a03fc4f2889b10820afc4e7870506760bcc087401b816626c41878007139e279444d8acb00363b3c63786af114a1ddc44c8b5514522c3c14e801d1d9a306415387cd0f9e1e341908dcf11ae0fba00ec0b313620c3c00389cf13ca226c5658ecf114a1ddc4518857160a27b40008675057e0acc1cb80b7049e25d401a801d09e605c408a805f076a104a00ec89b161a033400e8022819b180c7ec4023861e22943bb889b15962c340118152806b0314982816d006902de4e085ad039e02dc4ae80210656543c76b80ec816f228c5828899145205cc05b893c8037001c05989cf13ca27b444d89b1061e2b2c00087051082050c07f82b113160e5c00189c10b5a006c127810f02fa11e451780872571006e4e088a3160a226c56589cf024e257409e8173016e033400d8c52824f0cac23583e2821f226c56588a50eee04547678b0d0046202486881528167001c28f810f0df2049c05989a301ea05446518e2282a31b3417782eb1f45053641e84770e9212da093c10f0df2147c0008675000e226c44c88a3107a2b0c42b8c65024e268c4d480f5063a15040a0834a824f034c087411189ba30e2087c0b3134e147c000810f13422f8c69f86cd0b5a258c180821d0042543c76b80ed1dce2632087cdc7111902ce28f80010cea02cc63e40ed87c60e5c159856506ea163c17140b391322b0c51480b304c62b1c350809b8e721abc04d40b391322b0c014c6f716ad008e301893280074a547c782828003008c2a8800102a2032408786f90df600a411590330206000c1a781ff070615a2001c0c90002057c05988c31076043c01181510aa200a4819800701c620bc37c86fb0456365405888c90eee000c06d821d0ffa2abc08180ed001a0dac23c906b0d2233b2076c0ed0002057c096800701c602cc46388570046032408781510aa200a446181c50fe223243bb800301b61abc10e9175029a40cc09c878c821f000400180ed01b6049c06440b3800202cc06480ed038a1ce2076c001041d02ce00086450006083c0648151004600042a8811100531be437d822b1bf6028c1d281fe8007008c00080c902be05448c5823d02b6136c28d8d3d1a9e056a000c02302a2032400385510052000453b85970b4e16a405980030c8a35340b2898e800718842f685eb119e4fe40014029800e03b44d189ab134e166436488991586008c0a880c9021e353450d815b12f2166436488a111063c44451885711322b0c44d8acb19b20a344438d01183236940cc8028821f03b44d580c90c96001c4d189a70b321b24451885711322b0c44d883d15962c34011815119b233746809149131a1e340bc897918322462076d12301da46d406440ed98fa055c064864b021e008c0a8889b1132228c4528acb161e215c3bb80ed0772353c1878b591a02452408a815b0d5e5c4c8ba898081db228c42b80c90c961024306860b0cee1df40e880ed0faa15220bcd18b02b60e5c26d830c82b7462c1d28375217a3da2087c157004605440648007138a09e40ad86c90a3e38d444d88a1114622943988739161a2c3c44188570eee08f41dd8f11043a25f43e88cd1021e1f3a0adc00704f227140ab802301921544322851f148e26446fd86c91132192c6a7830f1a02028c3c6810d0f52299a0abd12302ae03248b9924d0e71055e01185cd019245cc92682850e6a31f435788991452026a0a6d1390f9a13bc80240238192008c09a86f7031e009ca6a8023025a04d462180c88047053401189ab01f2230c57e86c90d9a26842cf821d25520a944b140f1ad925362011c02301e1053601180bb81e226ac4d380bb01f103c6891806f8192101c6218c6f22e60cd44cc404b934609e44c8851f0359008e19d8151019205340ab86f900464a0403784db043a1b3462b889b113220f4561914702b6388c07c872f011a0802011c14d02ae032437c833b02a2012c26d802302de087436680f115b6315c44c8e2301f202341de823682df0e5c390402380963614222802282af05440ab8165a50205bc1d28aec82af054402583a506ea4a0c39080238096136c0a685f50046010c12a928305660b9c8cf80870602315a025c1510192012c5f58725043a0dac36688991586055c10e86cd11322b0c07c80c901e2))))) (q (q (q (ReplayFast.packedGroup 6 0x268c661834911b502a605480b380663b4a054c2ad000202144c4898b0d9a0f640008989010a0d444c540a3800227343da89a2813700cc366889916aa2b0c2958124812300cc5aa8a291586338429587cf06121f42046c001139a103c0ed4089800226fa03dc1430067000401940778d564e1422f800480d701f44e0406191322b0c44d851b0df213746bf812f0f5e02e202cc1c30591015615483c902060012001c0030d9900d628f93ea804745cc74b8998800f14941e28af5193a09bc0a480388003001c0118001006a003e0f58062800f00d4000800f010a02bc00380e3026a1bf41568f00806b0004057800f043a1b3444d8acb17d200040078085055a001c10e86cd1136008c2a586c5015e26cc2d3858b0cca39144e34023801e08740008035000e038c007808500460c8c3fd8001015e00d400b81350dfa21941d5865b004e031c0078085055a0bdc13e87468047038c1918853025a02bc07180c702be137415680550a5e083cb2c845908e620ac41a882115ba008c3e687ad18c61c0425a4055811a0e044194035801e00040038035043a1b3444d8acb015e2fa410e86cd11421f4c4d189c5002e27242a886650d8a01842c581bf018216d44d94035801e08740008085015e001c0548091138d008e0cc837f19b5006e159816d0241003e0078001015e006c011822b0e0207e40038f0101c5008e0008035000202bc00382b31fc2022402a401b801e000401180af000e038c26e820f003608ac0fc87011dbd006e000800f00c6001c1cb82b303c6006a011c00f000202bc00380e309ba04d437e806b000202bc0078059000e038c26e815f041e1dd40658023042e05fa02cc00f0002018c36280590cca15445f24059801e0004057800701c613740af820f0eea032c0318021065616d476b81350dfa0164035c1f918c501661cb82b3012e4f2a011c001000e0f7a007c001001e008c01ac6210a9a199413b8424804700040578035001e0164637802308662632011c0350046325a02cc001015e0e5c15980551402021c25240558a960e5c1598c6d1ad60ad40418092806b008c00080af000e271c4d1830f0d9a040444d4023800202bc26e8007001e000405780f5061e1b3444c8b551a3e253c4d982a50d8a152c2d38a7d07c2578a007c001015e008c00789a7132a408463e400f804600040078017000e015401a8c9700ed00d600b8035134501560118001001e02bc00380f509ba005c01ac27913221b2444c8a2900d602d2011c001015e001c011800f0002005c01a805500b201de87a89aa80b300d464b8055806a000426e80ae806b0e5c000800f0566078c00389b3003702bc3628a5113d61a1c03083e10399003e000801b0eba00d40078000806b4a541cb82b302de2c2ca0e81290125006e00080af000e006c011c9a7016e271200dc007000202bc00d85991d8e001c00080af00361664364889b161a389200dc9ab016e2722001c4dd0a3634e2000c01b00020334000821d0036001c02a80010036001c01a40018036001c000815f0076100c07140018002000c0118b4d045a006c00380550046006c003807b00ee03d44c68059072e0acc44d90d9113101ee000800300460cec2d182c280ef006c000800300462d3411680d30d99008e00d8003000e028c011807700f600ea03bd4a70136273c4f284dd00ed026e19d80b30135028e05180cd82be00ec06d851b03ad028e10e8073806a01564e78c07003100d610e852500531b3444c8ac30222017a011c01b000e0afc011815f0076038c115851b09ba1be46a7839705662304463883d10ae12dc07780e715e654ac1ea8139118620bc46084a708ee0a4405c40238036008c74e899f131a448c711402380360004001861b000e0e5c5f582b309b6008c01489b1139e32cc1878c5712ba021c6b593cb145e0d9c757812902b20fc2014c2b3072e00a4180822d013e27fc02a82e280530004001861b17d6136c1cb801b0d9a2b6c44d883d0619008e28c801b8046001c071803b02be000c2e681c50036036c10e82ad006a00a411586fb06da08d406e88c3118223243f888070eee360c8ba813b121d00d610780238046000c000804f003600a49f6402380360874366889914522b0c000800300523a742e68675004500a600180010c36194c2a885eb06b6072c63a8313043e1a44941836315ee0e9401f401b8002000c30d86530aa2060481785ed06b6287485e94f3074a0ec41c980a3043e08641238215079e0b9c002809700e604ac0b140038036001c071800309ba00ec28d81350dee3baa001c01b026a00ec37b80cd1186035400d81350076033446086f700063c1c06d40038006000400d80cd0b46231c42b815f0c560acc5f5803509b6032c0b08ca702da145c01440cd803604d401d86f716b2057a05ccacb029902de26e8c9681673bdc711409b9346264428d80b880bf353c4d14059800218ac3668d3f0602087411683e32d6e110411840358c562fac1d28375008606cc1968d6a8037006c4d489ed000219d4563826318fa22645618a290047147c04d8b24803b2d644bc401b8036007401140298c5606bc2dd80f3069d008e4d88c7d11362c3c565830f0002000c31590030322008c4c58cdb06d632ec393402388e60f9c07f401d8036000c00e821d0d9a226456186f701d61bdc5ac401d8002) (ReplayFast.packedGroup 6 0x2b940b98cd9040b037c8ed40ed81da267a06bc65301ae1dc20e9d211129d067e720895c83171b2c573819c830b266410989aa806300741fb80a5093e409c24b81090ada00c415a418389c2076a0bfd303003904964c6899103160884092417b94562ba208ec2b102fd036e27d837d067902161b986cb0426226c44c88a503a613e45728ac30eee0dec69580c115360fa202ec84b0f1a090a015c2bf003b021406d8185010a045c0cf802b007602bc00e80e301b60ab4123401d803a01f40428062803b021408b815f01b6007409680c704b20d0a015c05d0aae0214395801d025a057c06d8117038a22c411d87f10ffa09fc7bb8817102a2b94561817b066e060c10a860f023a00aa042c21d010907ee10a809a83bb0f644e441d9a26a255a0dec2350135056e7f389c881d71f44a9e87ce81bb03fc01540d587520fe41ad843f088d007610e801c817b136c70f401d803a06d402e40b784222bd205acbcd0679028e0e4970680e7145c01f401d803a00ec039811709c2036c02e855702be03ac19b4073803a045c03980b6812302d40714073803a00ec06d811700ba168c2a5834d02be076411581c5055a02f40c88f29170e0814551401d803a01cc02e807d1382017403e8089003a146c06a401d8122028c00e80dc8263194c139409180ba01f406e89c1003b017404882550d9a226c44c8afd15ca2b0c00e81dd0379024609880910147052410181fb1315024609880dd012225f41ec897881231b3444d8ae5067e2bf444c80a309e202441c4833c8263017403e89c100ba24dc2a58305074e0d3403e86cd11322b0c130815b026109863668899158603b212fc92d0f9a13ac094425d80fa022212ac771119e3ca20fdc1fb136107660ec811683bb0cfc12a415b8232056c084902b03b906f64c18ac711b626a20adc3470c8a19640ad8e150a2e146c1d58055021e072c8cb81bc84b70e9c021425590260bfc12a420581fa0e9c1c8407b874e0ea4021405d810a031c02e807b025a045c057819780a204fe457804d9042013203dc085022e017405784e101b6005c01382ad032d017604280c700ba057c01d811701b604b41a188af158604fa02ec119010a045c0cf815f01b601ec02e80850076057c09fc20f02c501764608ae5050e08140938337045604d42fa84e101de1a4402e40ef8ca6154463a85eb01de3fa409f4259915e0ab40bc425584aa1f320b7c16f0f1901b638e806c84ab05bc3c1806d80da3852019c0331f49094e019886e809700cc025424d80661302125c0330871091e019841e815700cc21b4001800202aa026c001009900de000803680ff000403f424380660992032c03300c905060198140847f0004b8b42058002081211ec0330d0908de019824c82eb00cc0ba42358066539a118c0330f4908b6019910e845300cca1b42218066330a10ac033194108460008922841b00cc3c8420780663192101c00118cd08060198d5483ff000410841fb80662f420f9c00127c907c6000826a83db0004b6041e38002491a0eec0332d11076e019959283af0004acc41d580664f4a0e9c03323fd0746000934c839b000469d41c380020b520e0c001081506fe00093a6835f000412f41ad800251e20cec033277d066e0009364833300cc4234197806637020c5c03323e1061e01991e0829700cc0a541838066414a0bfc03317b905f60198e0e82f700cc50b41798066222a0b9c0331cc505be0198d7e82cb00cc592416380662d5a0b0c03316b1056e019873082b300cc2eb41198002046208bc001022d055e00089ae820f000408341538002256a0a8c0011399053600089f0829300044fc41438002145209ec033097104ee0198344825f0004321412b8002278a094c0330e15049e019870c824300044b9411580022672088c0330c2613d4126410f87520782080c0330c2a218c38640d980021b1434383cb00fd033601987de810b00cc06680d9010901a608080690d0504063c488791bc2194207fc0330c1e13ac12640cd8066036406640f383021b4a077c6a31fd217aa02ec6530aa20d3415e821f00ba0c4c1d383c920fa0aea076c03303e50376019800101b903ae45a88bb0fe21ddc1dc827e81bf17d404085510ca617b42f582730b5a3fa4a9682b681bb4d3406f40d588421b3201cc03316aa2b0c29291470a5600e2069c2fb06621c741dd8e3a817300cc19c8609141a226c572870d023e2c342cc80b8819b262c56d801d8066007205cc4f510c600cc365889914522b0c3e7838d0f8e0ac4164910f0385023601983390c12283444d8ae50e1a047c44c8ac3078613ac046838d0f9a328417d878c811b283444d8b0d0b32218a01ccc65007101ee000803300f6031c08b808d025a182407180db017202bc2739682817300cc046807b025a00ec07180db018e0334460968d000200cc08b91ef017204ba066c0331e0d03060198378817300cc84c85350f9d01ee05c807b1302000401989e326da2f444d340bf9fda1b3203dc08d00f600040198989130a13c450940b9938a02344e48001006627344be8c8713450236000808d022e038c27880db02be2e9c19b40b7833e038c0af80b5800200cc01d8117041e02fa054c001006627e49a684c0811b08740008033015227344e2897d0d9a023444d889915fa005c5728ac3139e23aca8c833f0f9e)) (q (ReplayFast.packedGroup 6 0xdc2056c01d087a10ec0c940a99c92007204cc31502a5021600e8015013e49c40aa830a80e30c3c0ab406582ae0c94090405792c60f644b3404b8bd617b4139835b06ba01c4122403586a2268a00ac015022a0ac405940238c9a385200fc0a9113100565e680ad003a00d400f80230a9600542fa8277085611a40674035803e1b143318022803f015c04c86cd11362b9400f803516fa2ddc00e80150046015c04c86cd11362b9400f803509ce04a42fa827708d202e40c2401f8096015c04c86cd114a1ddc44c8ac31136201c572801f04e206b404293f10e1203c406d8be107660fa4060806507d5007e00e80150046015c04c85f504ee11a4366889914522b0c44d8ae5159617344e0801f040218443258125022606f44d140998132012a056c0150159026600e8023002a168c10e854b0bea09dc033c11922b6118a02bc023002a015c033809901da11a4365889b11322b94561823a81db007413b8d2d113a07b422180250086287412882570079026600a809900ce008c03784690d96226c572959100ae03dc1e1938e80df00742d481b114f2029c03740dd85f6037204cc01d002a019c01185f504ee11a4365889915860bc402b406780ae00540338dad115e2b0c1784067803a008c49b85a3043a00542fa82770232118a02bcbcd00ae019c00a81ad01321b3202bc01d069a008c00a8e9d1382015c2fa8fb9014e0e9c24a857300df287411a4057803a0d3401180670a96005413b81b7030211a403786cb113228745618e3b02e6191428b85ed04f614442b8817700ae09240f183c880cf00741a680230b46087403389370086029c1d384950d9a226c572819b03560ad4795836b0bea049a067c11d27e1030e1e0816e81730f0c4c7409b83b227ca042c60f0c0a279a009c013003901be00e834d1ece162412d849480cf168c10e865300ce1dc2034c4e1046d008e011808100970054037817c80671b3444d8ae5296e08f2011c04b0d8a02142a880150046030c5554023802a02140fa86cb11362b94403804b01361994395803303b613ac27688991452228444185510b9a073c07b83070046476c49782b100d1026e33281db0aa2277c01195908097021400a81f50d96226c572804b0136267a025c015010a00cc0fa86cb13760f0c0254085802e00544e08017002a00cc042878f0d96226474e87c4810b005c0278e9d15e9012e015808d1329007e4f9801f133100ce00a80af009607d4365889b11322b9456181db09b600cc2fa9591024e047c05c80cf010a267c4c68991132a53bc0fd40cf803a02bc2a8834d13820804322829f032502e600a80af138200ac057804b002a07d4365889b15ca00cc2fa8307039e564444c8ac301722ecc0764085802a07d4365889b15ca021404dc9b113e62ecc4f24085802a07d4365889b15ca076c44c8ac3010a564409391db125e0f0408f809b1345021600a81f5049602144ef9447059e269a042c609139226ac06780848067012c057801503ea1b2c44d8ae503b6136c44c85cd021a263c01989c0821b0d340db801d07fa064a019ca2915863fe400f874d138a0ac401940f7802a263a05dca1d003902b6093806fa7d2263a02bc01d143a17ac1ad85ed00ae010c0eb821900ea0b9a02bc0f728be0eda025c04b015e0812025c0af002a16bc1098045803a0d340228ded014e0e9c8e24045803a194c2a885ed143a077c6e18013039249bc3b7401f85620efc116814b03310056022801f00fa005405781eb0d9a226c572827109ce03d44e389912902272200ac0450d9a2264561806f003e01f402586cd11322b0c00a81ae8097007400f85a7034201f474e86cd143a22645618a29009617d412c404b803a007c2d3854b178215dc1fa81ab00860d3c8b383b7021a358c02580b1187d012e00f807d008a267c1238998803f012c0408045003e085c5338306803f05ec00f404b803e02bc0228d11042e1b2c44d8ae50305008e2fa8d470e1218242f6858104120ac409d401f808a02ec3668045003e226c572804b03b5007e00e8e9d008a007c02b8155042e1b2c44c8ac3015a388c4cf81131361007e00e8045069a28740118217060e1b2c44d889915ca2b0c51481db09b654d40b682c7003e18240b981270a2e0dac1e683c902ee0b8c1ad96ef00e9008e00e804502aa008a12cc6cd113609565728174848f26344c8818703f5012e06484f10095090e30481cc84770b7c0d6419f807227ca0bdcd11010223d40574035939e08ec4c84023819200d401185991102265201ac6cb11322d5406480350d962264561817b033d06de1a6855100820ea40db4007800e27ca11dc3c3139108d685f817c843b00742a596ba835f1b3444d8acb15ca11cca45874b1321066e1db8390802b03d427389cf002a2642022c045015e005c47a81b50101035e04088f480db2b9c6d64045803a16b402286cd113622644528acb15ca2b0c3bb817501da17d4109854b04ee5aec8e180d700864d040d7819b021a0dcc49680c100d9084e366889b15ca05d42fa8899158603b445287771d3a04645968653040a1a94027828902e63a9c66c40459d3a01f4366889b11322b9456180ed0426020409391db1ada26c466c804484271b3444c8ac300fa3a741028165009d08163668899158603b444d8ae50232084c10289b084271b3444c8ac31136) (q (ReplayFast.packedGroup 6 0x138406240d1818a012c9388003042e1b2c44d8ae51b5a0054001804b042e031434885f5037e154463a84e104520dac0e48a2f14724232062c0a5002a0d34062854b021a125406883f90ae6053a086c3a9074e053c04b804281a30d340528691092206cc08681ad01a2106a062c003009649c400a802908d21b2c44d8ae5015e03241a680a50d220314081808d017230b41b584db03921254517903f211a2ac41e640c582fe01ec1a6816a8097000c00a8691004206c40aa81a3036e07d41b58125009608a40df84db09c202341ad81030059023e60d851f02ca268c10383bd070a1e6a046c5f501e606fa015c691069a1afa006c0c518ae046c3c2879d011d000e00681b500050076015808c8037006c00e405b80b60072049c09300390126024801c83b315b400e41d784a2007201ec03d0039027604e801c8393474400e41bd969a00720b4c169003906de2a9801c8367213c00e41b19cce00720d7c1fd003906b615a801c835700ac13441a7874600720aac155003906860d0801c834724d400e419b85ba00720cccab70039064e15c801c831b29e400e418984ee00720c2c8770039060e1eb801c830300ac449417f85b600720bdd0b9003905dea9a801c82eb00ac1c64173aa0e00720b7d41d0039053e9d0801c829705dc00e413da48a007209dc02b101104968d1801c823b463c00e410da186007207dd1a50039039e854801c817f34b400e40a7814e0072052c0a5003902de170801c81630b8c00e408f8056023a056c3950039025e0d9801c80cb06ac00e40478362007201bc1a300390086195801c801b007400a8003015e0acc00680710d9a146444d8899107a2d543f480b10d8a196c4f58047012a16bc010858b006e025c35c8b4e808f06242d6808880430074052865b0566055449a8b8b0aa616bc63691a30a22494405681e70d4d003600e80150006005c05782b3010227ac2708dad00da011c47a88af0b2e0c0493882d910420254010813d2a1e039c8ea856f2346001497182e903ce0032025c01d002a0acc0aa855306d60432023c30b11e9000e00e804b0006005415980bf00ca011c050c0b70291011e00a80030096011c044404b803a000c00a82b3017e012c07d854b0b2e087403385f50c5a0284b5b830111e903ee00e80030a96168cb5d80fb0096005415980bf00ce17d431696b7060201a207dc01d009600541598003017e152c2d196bb00ce028600e86190c760e5407e80a1056a42a2074c3b9134502fe00e832b036213940bf404b803a000c152801524e200c4023804b017e273a025c01d002a000c02382a524e200c4366889b11322b0c7f3805e808f007408c82a50566011c30c854d01e2072c025834f012e285432b4047803a04642dc82a50566011c35c854f031a041416d8d630aca3f7c8d1973105fa03a2023c01d0b72470cb5d91a3008603f405082b50ac9000e023812b00060194090801f212103de0a4821102c9034e4b3859d1389011e02389c10006011c069878f029e1b22069c003008e1e3c08c80d30d92226c586927101f6037ca32823081a7007400a8003008e1e3c08c80a5069a1b2444d8899161a2b9456180d3032640fc06f83cd005a145c0e58e6f0ab20752069c01d09b60e9c1d4823d0086072c16d40478006005402389e5049e0b3444d883d01a60a8c01440d3840618da023c00301a649c4023801481a704640018015005249c406f86cd11362c34572812926da15642ce8c1b12cd028e00a80f1019d00a600e80a5069a54d41d383a900864e840d3810505b5000e0018149014601c405b401981a6097a001c0191382006405180290616000c4d94029803a0cac00a82b321860dac18584e10169006600e80a302aa00a44e7876b1fda0062014c01d02aa03dc28d8029015620e446084748147028c089c071003e1b32051c0a3022600ce07d830b006504563668ae7047903ee08c8015061652dc36680ef113617d4572812881e300740e580f0819f00743648899158600540e582b3069e033c87b952b19de0eac57b83d51c7608e40ae864501f5044e00e832b002a0acc49a90c306d6468c0878081021b0c2c0be40a3803a05540518203139e1dac52c8018814700742e3832b0042543c0aa8119002a0acc076808101463b5c113908d06d60cbc0be88af05b20932076c01d002a072c078801d002a072c159834f01da43dca958cef15ee0f5411c815d0bce03ee2f485e10152087a07bc01d02aa268c28f825281e3088c83585552346187414540ed803a00541b591a308c200540e5861d06b60784351823909b6191428b8cea819f0074364889b15ca00541b591a304520cbc26d81e0810b147c1264015802a027c00a9271003a0214152830b0029021600a8071019e036c14283070c120054038808500da02ba067c01500e202140578017010236b445a88af107605e400a82d905da126a036c06d0d9102ce00e80b9101a1fba042c01524e2007400a83010ed601c404280b31cce09dc35b85f507fe19141008255118102ce04280150166033c06dc2850b321792067c01500e21dac05982850d92226c44c8ae515860c3c07d80c11345030e4b38329129d0306061859281731b245738126816700543b5830b003a005493885af00e2027c1808155054a008416c80a31dae543c0b9822511822b940ba8b2d0bea) (ReplayFast.packedGroup 6 0x49434886d906c203f4a7540418082025c07d4039808e16ec02481230c7600c6053814e803f04641a386450a6d0026001800902a6007c04c86cf11322d5468f80ae80470eec011401f8012007600f81c2801300e4004801d011e02ba004c015003a00e402a80af00061a4404f818b06d600c40e7816d0296064c0588a2f012631b4053836100120422018c01d015e005401c80550102000c04f823709d6062c08f93a511322d5445088830062254c4ee89df134e23641c281a92e2500c600a801d007201540408003013e08dc05793a511362b94586803080ab1b14057855100c2199404e823f1d460664004c3cb001100e600e80af0006005c040809f00d10076001805f0d92226c572801d007206741b580830036005200ec0830072000c02f80551aea030c4e789c5003a272202ac0830006017c364889916aa226c5728039002a1a440b6808d017204a41b58055069e06e4058405589b6000c059801500060f2402a83cd2c2231d41ad813d025d023604180030072017c0b68e99002a1a442fa808d18ea040c062820d06d642346f7906b04360d3c01f80b1047204cc10540838d92226c01c808311322b0c412800a8107000c01c805f0d92027c44c8b5515860294041809b014235d405c807f070a012c4e740a5802a01c401c805f00061b2444d8ae511322d54052812909b600fc059c517019231ec0e940a5802a01c41a780030072017c04f8691011a040c062820d06d637bc1b1803f047205741ad80a9028501c62a88691006e071ca9f405f80e2000c00a86910b9a017c06780b5014a27940b680b2814b00e40018e990d9622645aa809b014a000c74c801c819f017c2e680390006073c05a8d3f013e226c4508899046e2c345728883158628a45aa84ed09d6049c04d80a1070a012c4f2895d11b22042025c215009502d601c80032e321b2444c8b55033e1824052d13512a5017e00a80390146017c06440a38aa200ac1a686910bea023463a8103005a0ea41d38125028a010a016c055005a2bdc1ad81848143000c4d89135129500e601c80718102000c9d2889b161a39a4040805f80064e9444d8b0d11322b0c2ac851f03a900e633a85cd00e21b2444c803900bd01fe27683870419017e02f80710d92226c572801501e2046406f8129019e080a02fc0710d922264561804f00fe35d402f407f8146013a038c0150ca6000c038816d00fe000c00a86910626004c0d740898aa2005400185ad026205b403f4071801a19d4001804f274a2264561806d1146215c44c8ac30006027c09b8cc715ea0bec08883bb0695003600a800d00e100e66ba8039139d021608185ad0375020e6ba84c880bb08bc02e407f8c3a060a038c691069a043c0e581250d6228bc0a5403189da13ac08081810ab500361a6801500061a440b9810f039604940218363014e0e9cb124003802a1a44001800d029a00c40f8859f014900c6006801500fe000c0428157014222645618d4f02921b143488fe100e2228444180d103e6191401883e101121a44068909504f64bcc0418368814b0344090407180fe003400a86910bea021403880a111362b2c2a58fe1014a2fa40a840a5814a04240ec847f036606b2050c00d038501c6006808500e2028203fc00d00e2000c0ab812b0d96226c4508899114a2c34565883d11061f4c5618b550eee02d4090807f03e603dc39580af0d8a041c08681511eda149c0e080dd0b9a06541e3410d800600340a68157016a048403886cb114a1ddc0958899113620f4450888300fe07cc56180f7002a1b1408392f506d61a440e4819118e1041e057864507560ed43ac8517082205e203fc00d016a048400180710d9622943bb812b029a06fc305860d01ba0eac03f821081bb00340ab8003029a0a5400a833b25ea2bac09d40b58006003403886cb11322b0c44d8b0d02ae00540428d4f0292070406c8088810b003403886cb11322b0c0ab80af029207440b1403180620222036c52503a9018636285510cca0c4c04e404b8d96226456180dc801b0054348808500c2152c006806d11ea165c085400d8096021403084e1000617d40c492710afe226c44c8ae502b62b0c19e85f90c1e1844006805f138e00440644061810a000c030806d01b623d2030c0030096021427081ff020e005419d81bf0b9a02d42cb80db0dbe1b340038061019102d6001804b010a023e2708ec703fd021600a8691010a023c05a8129116a2bf42bf80d1804206c205ac10d011e021400180af0192012c2fa818924e215fc05a889b113209045728ac323c6050407580d1070e268a086c003015e032402581dd1355023e00a8691010a152c00180af0192012c0e6808f0b2e167c0bd8056811f043402580150d22021400181cd015e032436480b9114222641b5811f11062b0c0b48a01011e015a086c04b002a021400181cd015e03242fa842f0bf218440c489170afe03cc44c81391586478c0fb40858006046c0428129116a2bf40864085800602bc064804b26da073488e80851131046e00180af0192012c062804b000607fc068810d8d9a036c36440d187b20d42062c24326d9012e001804b24e20314068803108d21b2c44d8ae51b5a000c025927101a200c423486cb1146215c44c8ac3018a029400a8691021a08a41b581ad02123f840648e23228e331c33b924c821b)))) (q (q (ReplayFast.packedGroup 6 0x353c0af4013800600440318003018e055400a80ca8023000c01d801d00060064038801101c6057c01d800d000a0064908401180260414008817f00f50076002800302be0064115820f1d05006e0668009000a22d446180c08033002400280030bea18240c480c6802b002400280511bb2347a004c001000604b2000c015036a0014001815f0012000401380e309e2003409440178006001407181630156230200ac0050006057c00480e3002a139c000802702524834457804d007500560028003015e057c00480e3000213c411e800d915e22e45618857000a000c07184f10076083c0488cd502c90026001808b000a000c004815f001a02bc45480ca8023000c0e2834d007600540828010802b00141b580732e6d0036001803b00120792005c31121a900260018005001202bc00b8027027e36b2004c0050006002401d815f0232002c00684e10a363e4c2fa80270aa203bc2d68130801b000c005802900c5002e001800504560464004803b02be147c06f8e828013001400180210076055408c8009023a07141b5820f2e6e17d407780268013000c002815502be08ac1b9800911822b9442e8abf00890026001803b1c8208aa002c117000700140048003015e054c0ab83271f89002608980058006002474c86cd113646a4005800d00121724002400b801606d400180091d32002c366889b15ca00540028597043a00342a580670bea00ac0944015800a165c005821d0a96470c0218015024a0024001816d034d00360058009000a165c00180150d2201f400f8468801700240028003042e002c05780171d32035a005c009000a00340698003001602041278e991835003600480031d32002c0408005049e0054348817d0d9a0dac44c814b158628bc752816480170024002824f0006002c74c86cd00ae228c01a859d10ae4db428f83548017002400282170f1e04640444009800600540068009008e062405f801b0886049400e814e80130024057800d000a07d400c827909ce008c00581148047036400a4019801a002400a80af0006015400c40098012006c00a8047031202fc221814f00060034092801d803a07b402d401d802a011c0c480bf0886053c34881b1000a165c0d2819a803700540238189017e110c0a7800300fa00940eb400b81b60012004c009001a00140018d3f11322b0c0058599009627ca004c00d000a000c0048f4901b6006c006804080370a044f24009801a0014001801b1a7e22645618b5501361664004401b802a1a440388109001a000c0518d3f020a004c44d8d6315ca39e409484db007d0036002859700060054348800d0a9608740238189007206f4551862d015a053cb08801b012a475200dc015001a06240018d3f113622645148ac31596011c316814f037a00e40e7906900450036001800d015e005c00cc081013e23d2006c00d003a006c0408003013e34fc08a817d1136226427380f509da0e145728ac3139e00644e3401b8036007600e80810006003433a81cf000a027c69f811502fa226c44c811f161a2b0c514802309f200c41c2802f10d216840c085608063000c04f811509f234fc44d886d010205f408f8015067626a40ba823302b1008e001809f1346273c4e380e9004608844598dfc8057000c69f889b15ca080c0e982d70069007600680050b2e013c019811901d9003600e800d0006027c00d8114803b1384006401b8006027c0278af5077204da006c003001a027c08a8003001a027c04084db003605f41b58015069a003400881031fc600142cb80030d22046407280e1156214cc70e908d03d20a84113401b8006027c1a68015023205f41b58011002a006c01b8104803700540818fe3000a165c34880b7010a07bc03b40118d2254ac36c8af70791002603689e4800f05740544005800600543488009000e02bc3628fe10036054c00e8157064e1b3c44c8b5500220f8463d85172eb24bfc33790b3000a014cb574011801200740088006803b00ac00dc007001200543488fe1000602bc00e8031013e1b3c44d8ae507c2017c02e836b007a006cb0880e70311017e00381b5001100c600e80070012004600a86911fc202bc00183e10022188c03c8125007900760038009002a1a447f086c5000602bc08492db00623a6400e836b09c20832018c6911fc2042403280610c4600c47dc405d867a113c093401d802a00240018691007a052c03280750125001e003801c805709740044007800e0c040048003002a1a440d88e98800f001c365889b071e001c0358008800f002400386cb11322b0c01586cb11322b0c0b08034805700ac025c16101f100ae00180150d22168c01c801f926e08740b681250086029c05840078012001c03480c8800f00242e686cb0056007c02580070ee2168c0de805e80971b2c44d8ae51596005419d80ff0096268c5be81ab212d012e3658899158601fc025401f80121b2c015800311322d5456180a100fe007c04d804b830e012a015c0690056010600188a310ae22645aa8ac311362b9457e964b006a08540c3822100ba05c4075402d8d22011c0c481a50c463ee41a7812501fa05bc880952b005900ae00a854b00061a44015806f02da010404180ad014e00f2041c54b1f720634021858301a901be03785f5031101a62a585a3037a186408c813080bf194c13d85108093) (ReplayFast.packedGroup 3 0x31a006c00300c6003400180050076146c18188c1000600ec0e28e22801b001400180090022057c071803b018e182400692108023000c005803b00520792005c0030016038c115803b03f2006a005c00300c6000c005822b007607e41df91bc8017000c002822b00760d3400580cb02ee057c10780bc8017000c008800b02cd004600180111a22018a008c003000a006401d80110b5206240238e2d1f72004c016814f010e029c59380e28027000c00280090022057c11583730b5200ec00c81cf0aa2049c79f880b1d0622d432581470ffa1e543e580590176042a008c005000600ec00880190026038c84b88af1586)) (q (ReplayFast.packedGroup 2 0x4001844c800f000c006800f000600ec0af80070a4a005c001808b0019001e0058691001a001c3118fb9024a012407e952b20d61ac457b834f0bc208e2003c00300c6002c07981030d2200342a885a7178206842bb83f500860194024834f000d002e001800d001e002a006c0050012000c00680af032e) (q (ReplayFast.packedGroup 1 0x2002000c0af000200140018007001600ec0c781c52e4a002427880e28013000c0458003001a002401d80c7038a5b12006c007000604d2005c007000a) (ReplayFast.packedGroup 0 0x6002c0028001041e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474300 : (runProg 6 (evenMask 217) (s2474300,get4 s2474300 0) p2474300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h33 h35 h43 h44 h48 h58 h64 h91 h96 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474300 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1000,(R Z1744 u97 97),Z2759⟩,⟨⟨(R u65 Z411 65),Z3828,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1153 71),Z2150,(R Z2880 u64 64)⟩,⟨⟨Z619,Z3966,Z619,Z619⟩,Z1375,Z2361,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z826 65),Z4056,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1493,(R u115 Z2624 115),Z3372⟩⟩,⟨⟨⟨Z187,Z3620,Z187,Z187⟩,Z1045,Z1886,Z2784⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,Z1202,Z2265,Z2903⟩,⟨⟨Z656,(R Z3991 u36 36),Z656,Z656⟩,Z1391,(R u48 (R u43 Z2389 43) 48),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z872,(R (R Z4090 u36 36) u96 96),Z872,Z872⟩,(R Z1528 u96 96),(R (R Z2670 u36 36) u51 51),Z3418⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3733,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),(R u70 Z1949 70),Z2804⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3882,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1286,Z2306,(R u121 Z3026 121)⟩,⟨⟨(R u7 Z695 7),Z4013,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1433,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3244⟩,⟨⟨(R u27 Z903 27),(R Z4112 u36 36),(R u27 Z903 27),(R u27 Z903 27)⟩,Z1549,Z2689,Z3491⟩⟩,⟨⟨⟨Z315,Z3778,Z315,Z315⟩,(R u7 Z1118 7),Z2049,Z2840⟩,⟨⟨Z577,Z3926,Z577,Z577⟩,(R Z1317 u122 122),(R u48 Z2332 48),Z3097⟩,⟨⟨(R u71 Z732 71),Z4034,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),(R (R (R Z2566 u34 34) u49 49) u58 58),Z3301⟩,⟨⟨Z974,Z4150,Z974,Z974⟩,Z1595,Z2736,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1004,Z1839,Z2764⟩,⟨⟨Z433,Z3832,Z433,Z433⟩,Z1163,Z2158,(R Z2884 u64 64)⟩,⟨⟨(R Z628 u69 69),Z3976,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1379 27),Z2372,Z3178⟩,⟨⟨(R u65 Z834 65),Z4061,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,(R u115 Z2638 115),Z3378⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3696,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1054 u69 69),Z1905,Z2788⟩,⟨⟨Z468,Z3866,Z468,Z468⟩,(R Z1215 u96 96),(R (R Z2272 u107 107) u112 112),Z2909⟩,⟨⟨(R u70 Z668 70),Z3997,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,Z2398,(R Z3210 u122 122)⟩,⟨⟨Z878,(R Z4097 u96 96),Z878,Z878⟩,(R Z1533 u96 96),(R u115 Z2677 115),Z3437⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3741,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),(R u71 Z1988 71),Z2810⟩,⟨⟨(R Z550 u44 44),Z3886,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1294 u58 58),Z2313,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4018,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1452,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3254⟩,⟨⟨(R u115 Z931 115),Z4119,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1575,Z2693,Z3501⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3800,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1126 7),(R u121 Z2096 121),(R u115 Z2845 115)⟩,⟨⟨Z584,Z3936,Z584,Z584⟩,(R Z1321 u122 122),Z2336,(R Z3101 u122 122)⟩,⟨⟨(R u48 Z746 48),Z4039,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1480 u125 125),Z2574,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z979,Z4159,Z979,Z979⟩,(R Z1609 u64 64),Z2745,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3603,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1027 u5 5) u17 17),(R Z1846 u99 99),Z2768⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3839,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1174,(R Z2166 u122 122),Z2889⟩,⟨⟨(R u6 Z638 6),Z3981,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1383 27),(R Z2378 u112 112),(R Z3182 u64 64)⟩,⟨⟨Z845,Z4079,Z845,Z845⟩,Z1506,(R u115 (R Z2644 u99 99) 115),Z3385⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3712,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1063 6),(R (R Z1926 u34 34) u37 37),Z2793⟩,⟨⟨Z474,Z3874,Z474,Z474⟩,(R u57 (R u27 Z1229 27) 57),Z2276,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u70 Z676 70),Z4005,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,(R (R Z2429 u107 107) u112 112),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z886,(R Z4101 u96 96),Z886,Z886⟩,Z1537,(R u115 Z2681 115),Z3445⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3758,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1099 70),(R u71 Z2000 71),(R (R Z2832 u39 39) u51 51)⟩,⟨⟨Z563,Z3904,Z563,Z563⟩,Z1298,(R Z2323 u125 125),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4023,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,(R u121 (R u115 Z2525 115) 121),(R Z3258 u125 125)⟩,⟨⟨Z952,Z4133,Z952,Z952⟩,(R (R Z1583 u91 91) u96 96),(R (R Z2721 u37 37) u49 49),Z3510⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3806,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1132,Z2117,(R u115 Z2850 115)⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z3944,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,(R u27 Z1333 27),(R u48 Z2341 48),(R u57 Z3110 57)⟩,⟨⟨(R u48 Z755 48),Z4045,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1484,Z2583,Z3333⟩,⟨⟨Z985,Z4163,Z985,Z985⟩,(R Z1613 u64 64),(R Z2751 u125 125),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1037,(R Z1850 u99 99),Z2780⟩,⟨⟨Z451,Z3858,Z451,Z451⟩,Z1186,(R u43 (R u35 Z2188 35) 43),Z2896⟩,⟨⟨(R u6 Z648 6),Z3987,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1387,(R u48 (R u43 Z2383 43) 48),Z3199⟩,⟨⟨Z863,Z4086,Z863,Z863⟩,Z1516,Z2658,Z3412⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3718,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1071 6),(R u70 Z1941 70),Z2800⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3878,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u121 Z1260 121),(R Z2300 u37 37),(R u121 Z2942 121)⟩,⟨⟨Z686,Z4009,Z686,Z686⟩,(R (R Z1426 u91 91) u96 96),(R u48 Z2437 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z895,(R Z4108 u36 36),Z895,Z895⟩,(R u27 Z1541 27),Z2685,Z3469⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3763,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,(R u48 Z2025 48),Z2836⟩,⟨⟨Z572,(R Z3914 u96 96),Z572,Z572⟩,Z1306,(R Z2328 u125 125),Z3087⟩,⟨⟨(R u71 Z726 71),Z4029,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,(R (R (R Z2562 u34 34) u49 49) u58 58),(R Z3263 u125 125)⟩,⟨⟨Z960,Z4138,Z960,Z960⟩,Z1588,(R (R Z2726 u37 37) u49 49),Z3517⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3824,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1146 71),(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),Z2863⟩,⟨⟨Z612,(R Z3954 u96 96),Z612,Z612⟩,(R (R u27 Z1345 27) u59 59),Z2346,(R u57 Z3117 57)⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z4050 u96 96),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1488,(R Z2591 u122 122),Z3341⟩,⟨⟨Z995,Z4167,Z995,Z995⟩,Z1736,Z2755,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,Z1836,Z2760⟩,⟨⟨(R u65 Z412 65),Z3829,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1155 71),Z2152,(R Z2881 u64 64)⟩,⟨⟨Z622,Z3970,Z622,Z622⟩,(R u27 Z1376 27),Z2362,Z3129⟩,⟨⟨(R u65 Z828 65),Z4058,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1494,(R u115 Z2625 115),Z3373⟩⟩,⟨⟨⟨Z188,Z3672,Z188,Z188⟩,Z1048,Z1892,Z2785⟩,⟨⟨Z460,Z3863,Z460,Z460⟩,(R Z1210 u96 96),Z2269,Z2906⟩,⟨⟨(R u70 Z661 70),(R Z3992 u36 36),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R u48 Z2392 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z873,(R Z4091 u96 96),Z873,Z873⟩,(R Z1529 u96 96),(R u115 Z2674 115),Z3432⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3735,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1079,(R u70 Z1950 70),Z2805⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3883,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R Z1291 u58 58),Z2307,(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨(R u7 Z697 7),Z4014,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1449,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3245⟩,⟨⟨(R (R (R Z921 u3 3) u17 17) u51 51),Z4114,(R (R (R Z921 u3 3) u17 17) u51 51),(R (R (R Z921 u3 3) u17 17) u51 51)⟩,Z1550,Z2690,Z3495⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3780,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),(R Z2059 u112 112),Z2841⟩,⟨⟨Z578,Z3930,Z578,Z578⟩,(R Z1318 u122 122),(R u48 Z2333 48),Z3098⟩,⟨⟨Z735,(R Z4035 u96 96),Z735,Z735⟩,(R Z1477 u125 125),Z2568,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z976,Z4151,Z976,Z976⟩,Z1599,Z2738,Z3534⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3596,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1013,Z1840,Z2765⟩,⟨⟨Z437,Z3833,Z437,Z437⟩,Z1168,Z2161,(R Z2885 u64 64)⟩,⟨⟨(R Z631 u69 69),Z3978,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1380 27),Z2374,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z835 65),Z4062,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,(R u115 (R Z2641 u99 99) 115),Z3380⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3707,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1055 u69 69),(R u6 Z1920 6),Z2790⟩,⟨⟨Z469,Z3867,Z469,Z469⟩,Z1216,(R Z2273 u107 107),Z2910⟩,⟨⟨(R u70 Z670 70),Z3998,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,(R u43 Z2401 43),Z3211⟩,⟨⟨Z880,(R Z4098 u96 96),Z880,Z880⟩,Z1534,(R u115 Z2678 115),Z3439⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3742,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,(R u70 Z1093 70),(R u71 Z1993 71),Z2815⟩,⟨⟨(R Z551 u44 44),Z3898,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1295 u58 58),Z2315,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z704 7),(R Z4019 u96 96),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1454,(R u121 (R u115 Z2516 115) 121),Z3255⟩,⟨⟨(R u115 Z937 115),Z4120,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1576,Z2699,Z3505⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3801,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1127 7),(R u121 Z2100 121),Z2846⟩,⟨⟨Z590,Z3938,Z590,Z590⟩,(R u27 Z1323 27),Z2337,(R Z3102 u122 122)⟩,⟨⟨(R u48 Z749 48),Z4041,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1481,Z2577,Z3320⟩,⟨⟨Z980,Z4160,Z980,Z980⟩,(R Z1610 u64 64),(R Z2747 u125 125),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1032,(R Z1847 u99 99),Z2770⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z3840,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1178,(R Z2167 u122 122),Z2890⟩,⟨⟨(R u6 Z642 6),Z3982,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1384 27),(R Z2379 u112 112),(R Z3183 u58 58)⟩,⟨⟨Z856,Z4081,Z856,Z856⟩,Z1512,(R u115 (R Z2645 u99 99) 115),Z3386⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3713,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1065 6),(R u70 Z1935 70),Z2794⟩,⟨⟨(R u27 Z480 27),Z3875,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u121 Z1249 121),(R (R Z2297 u37 37) u41 41),(R u121 Z2936 121)⟩,⟨⟨(R u70 Z677 70),Z4006,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2430 u107 107) u112 112),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z889,(R Z4102 u36 36),Z889,Z889⟩,Z1538,(R u115 Z2682 115),Z3446⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3759,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),(R u71 Z2004 71),(R u115 Z2833 115)⟩,⟨⟨Z567,Z3906,Z567,Z567⟩,Z1300,(R Z2325 u125 125),Z3084⟩,⟨⟨(R u71 Z720 71),Z4025,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,(R u121 (R u115 Z2529 115) 121),(R Z3259 u125 125)⟩,⟨⟨Z954,Z4135,Z954,Z954⟩,(R Z1584 u96 96),(R Z2722 u49 49),Z3512⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3817,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),Z2856⟩,⟨⟨(R (R Z606 u5 5) u9 9),Z3946,(R (R Z606 u5 5) u9 9),(R (R Z606 u5 5) u9 9)⟩,(R u27 Z1334 27),(R u48 Z2342 48),(R u57 Z3111 57)⟩,⟨⟨(R u48 Z758 48),Z4046,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1485,Z2586,Z3335⟩,⟨⟨Z988,Z4164,Z988,Z988⟩,Z1730,(R Z2752 u125 125),Z3568⟩⟩⟩,⟨⟨⟨⟨Z141,Z3617,Z141,Z141⟩,Z1039,Z1851,Z2781⟩,⟨⟨Z453,Z3859,Z453,Z453⟩,Z1190,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z2899⟩,⟨⟨(R u6 Z650 6),Z3988,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,(R u48 Z2385 48),Z3200⟩,⟨⟨(R (R Z866 u2 2) u17 17),Z4087,(R (R Z866 u2 2) u17 17),(R (R Z866 u2 2) u17 17)⟩,Z1517,Z2660,Z3413⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3719,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1073 6),(R u70 Z1944 70),Z2801⟩,⟨⟨Z501,Z3879,Z501,Z501⟩,(R u121 Z1261 121),(R (R Z2302 u37 37) u41 41),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z688 7),Z4010,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R u48 Z2439 48),(R Z3237 u59 59)⟩,⟨⟨Z896,(R Z4109 u36 36),Z896,Z896⟩,Z1543,Z2686,Z3472⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3764,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R (R Z2034 u36 36) u39 39),(R u115 Z2837 115)⟩,⟨⟨Z574,(R Z3916 u36 36),Z574,Z574⟩,Z1307,Z2329,Z3088⟩,⟨⟨(R u71 Z727 71),Z4030,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R (R Z2563 u49 49) u58 58),Z3291⟩,⟨⟨Z964,Z4139,Z964,Z964⟩,Z1589,Z2729,Z3519⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3825,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),Z2145,Z2865⟩,⟨⟨Z613,(R Z3956 u36 36),Z613,Z613⟩,(R (R u27 Z1346 27) u59 59),Z2348,(R u57 Z3118 57)⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z4051 u36 36),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1490,(R Z2592 u122 122),Z3351⟩,⟨Z996,(R Z1741 u97 97),Z2756,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1002,Z1837,Z2761⟩,⟨⟨Z417,Z3830,Z417,Z417⟩,(R u71 Z1156 71),Z2154,Z2882⟩,⟨⟨Z625,Z3972,Z625,Z625⟩,(R u27 Z1377 27),Z2363,Z3158⟩,⟨⟨(R u65 Z830 65),Z4059,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,(R u115 Z2627 115),Z3375⟩⟩,⟨⟨⟨Z189,Z3689,Z189,Z189⟩,(R Z1051 u69 69),(R (R Z1900 u69 69) u97 97),Z2786⟩,⟨⟨Z463,Z3864,Z463,Z463⟩,(R Z1213 u96 96),(R (R Z2270 u107 107) u112 112),Z2907⟩,⟨⟨(R u70 Z664 70),Z3993,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R u43 Z2394 43),(R Z3208 u125 125)⟩,⟨⟨Z875,(R Z4093 u96 96),Z875,Z875⟩,(R Z1530 u96 96),(R u115 Z2675 115),Z3433⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3737,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1086 70),(R u70 Z1951 70),Z2806⟩,⟨⟨Z527,Z3884,Z527,Z527⟩,(R Z1292 u58 58),Z2309,(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨(R u7 Z700 7),Z4015,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1450,(R (R u48 Z2459 48) u64 64),Z3246⟩,⟨⟨Z925,Z4116,Z925,Z925⟩,(R u27 Z1552 27),Z2691,Z3498⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3782,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1122 7),(R Z2061 u112 112),(R u115 Z2843 115)⟩,⟨⟨Z579,Z3932,Z579,Z579⟩,(R Z1319 u122 122),Z2334,(R Z3099 u122 122)⟩,⟨⟨Z739,(R Z4036 u36 36),Z739,Z739⟩,(R Z1478 u125 125),Z2570,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z977,Z4152,Z977,Z977⟩,Z1601,Z2739,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3599,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1019,Z1841,Z2766⟩,⟨⟨Z440,Z3835,Z440,Z440⟩,Z1170,(R Z2164 u122 122),Z2887⟩,⟨⟨Z633,Z3979,Z633,Z633⟩,(R u27 Z1381 27),(R Z2376 u112 112),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z837 65),(R Z4077 u96 96),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1502,(R u115 Z2642 115),Z3382⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3708,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1057,(R u6 Z1921 6),Z2791⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2274 u107 107) u112 112),Z2911⟩,⟨⟨(R u70 Z673 70),Z4001,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1416,Z2422,Z3227⟩,⟨⟨Z882,(R Z4099 u96 96),Z882,Z882⟩,(R u27 Z1535 27),(R u115 Z2679 115),Z3441⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3746,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),(R u71 Z1994 71),Z2821⟩,⟨⟨(R Z552 u44 44),Z3901,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1296,Z2317,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),(R Z4020 u36 36),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1455,(R u121 Z2519 121),Z3256⟩,⟨⟨(R Z945 u91 91),Z4121,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1581 u91 91) u96 96),Z2700,Z3508⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3803,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1129 7),(R u121 Z2109 121),Z2847⟩,⟨⟨Z596,Z3941,Z596,Z596⟩,(R u27 Z1325 27),Z2339,(R Z3104 u122 122)⟩,⟨⟨Z751,Z4043,Z751,Z751⟩,Z1482,Z2579,Z3328⟩,⟨⟨Z981,Z4161,Z981,Z981⟩,(R Z1611 u64 64),(R Z2748 u125 125),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3614,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1034,(R Z1848 u99 99),Z2771⟩,⟨⟨Z448,Z3841,Z448,Z448⟩,Z1181,(R Z2168 u122 122),Z2893⟩,⟨⟨(R u6 Z644 6),Z3983,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1385 27),(R Z2381 u112 112),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z858,Z4083,Z858,Z858⟩,Z1513,(R u115 (R Z2646 u99 99) 115),Z3388⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3715,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1067 6),(R u70 Z1938 70),Z2796⟩,⟨⟨(R u43 Z481 43),Z3876,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u121 Z1251 121),(R (R Z2298 u37 37) u41 41),(R u121 Z2937 121)⟩,⟨⟨(R u70 Z679 70),Z4007,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2431 u107 107) u112 112),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z892,(R Z4104 u36 36),Z892,Z892⟩,(R u27 Z1539 27),(R u115 Z2683 115),Z3452⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3760,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),(R Z2005 u99 99),Z2834⟩,⟨⟨Z568,Z3908,Z568,Z568⟩,Z1301,(R Z2326 u125 125),Z3085⟩,⟨⟨(R u71 Z721 71),Z4027,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,(R u121 Z2532 121),(R Z3260 u125 125)⟩,⟨⟨Z957,Z4136,Z957,Z957⟩,(R (R Z1585 u91 91) u96 96),(R (R Z2723 u37 37) u49 49),Z3514⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3818,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R (R (R Z2139 u34 34) u41 41) u44 44),Z2859⟩,⟨⟨Z609,Z3948,Z609,Z609⟩,(R u27 Z1336 27),(R u48 Z2343 48),(R u57 Z3112 57)⟩,⟨⟨Z760,Z4047,Z760,Z760⟩,Z1486,(R Z2588 u122 122),Z3337⟩,⟨⟨Z990,Z4165,Z990,Z990⟩,Z1731,Z2753,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3618,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,Z1041,Z1880,Z2782⟩,⟨⟨Z454,Z3860,Z454,Z454⟩,Z1193,Z2263,Z2901⟩,⟨⟨(R u6 Z651 6),(R Z3989 u96 96),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R u48 Z2386 48),Z3204⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z4088,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,Z1525,Z2662,Z3415⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3722,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),(R u70 Z1946 70),Z2802⟩,⟨⟨(R Z522 u107 107),Z3880,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1263 u91 91),Z2303,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z691 7),Z4011,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1430,(R u48 Z2444 48),Z3242⟩,⟨⟨Z897,(R Z4110 u36 36),Z897,Z897⟩,Z1544,Z2687,Z3488⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3775,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),Z2038,(R u115 Z2838 115)⟩,⟨⟨Z575,Z3918,Z575,Z575⟩,Z1309,(R u48 Z2330 48),Z3095⟩,⟨⟨(R u71 Z729 71),Z4031,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R (R Z2564 u34 34) u49 49),Z3292⟩,⟨⟨Z972,Z4148,Z972,Z972⟩,Z1590,Z2730,Z3522⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3826,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1150 71),Z2147,Z2869⟩,⟨⟨Z616,Z3958,Z616,Z616⟩,(R (R u27 Z1347 27) u59 59),Z2354,(R u57 Z3122 57)⟩,⟨⟨(R u65 Z821 65),Z4052,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R Z2593 u122 122),Z3352⟩,⟨Z998,(R Z1742 u97 97),Z2757,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1003,Z1838,Z2762⟩,⟨⟨Z421,Z3831,Z421,Z421⟩,Z1158,Z2156,(R Z2883 u64 64)⟩,⟨⟨(R Z627 u69 69),Z3974,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1378 27),Z2365,Z3168⟩,⟨⟨(R u65 Z832 65),Z4060,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1497,(R u115 Z2629 115),Z3376⟩⟩,⟨⟨⟨Z190,Z3690,Z190,Z190⟩,(R Z1053 u69 69),(R (R Z1901 u69 69) u97 97),Z2787⟩,⟨⟨Z466,Z3865,Z466,Z466⟩,(R Z1214 u96 96),(R (R Z2271 u107 107) u112 112),Z2908⟩,⟨⟨(R u70 Z667 70),Z3994,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R u43 Z2395 43),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z876,(R Z4095 u96 96),Z876,Z876⟩,(R Z1531 u96 96),(R u115 Z2676 115),Z3434⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3739,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1089 70),Z1952,Z2808⟩,⟨⟨Z528,Z3885,Z528,Z528⟩,(R Z1293 u58 58),Z2311,Z3052⟩,⟨⟨(R u7 Z701 7),Z4016,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1451,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3247⟩,⟨⟨(R u115 Z928 115),Z4118,(R u115 Z928 115),(R u115 Z928 115)⟩,(R u27 Z1553 27),Z2692,Z3500⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3783,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1124 7),(R Z2062 u112 112),(R u115 Z2844 115)⟩,⟨⟨Z580,Z3934,Z580,Z580⟩,(R Z1320 u122 122),Z2335,(R Z3100 u122 122)⟩,⟨⟨Z745,Z4037,Z745,Z745⟩,(R Z1479 u125 125),Z2573,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z978,Z4158,Z978,Z978⟩,Z1608,Z2742,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3602,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1025 u5 5) u17 17),Z1845,Z2767⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3837,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1172,Z2165,Z2888⟩,⟨⟨(R u6 Z635 6),Z3980,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1382 27),(R Z2377 u112 112),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z840,(R Z4078 u36 36),Z840,Z840⟩,Z1505,(R u115 (R Z2643 u99 99) 115),Z3384⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3710,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u6 Z1060 6),(R u6 Z1925 6),Z2792⟩,⟨⟨Z473,Z3873,Z473,Z473⟩,(R u57 Z1223 57),(R Z2275 u112 112),(R u57 Z2925 57)⟩,⟨⟨(R u70 Z674 70),Z4002,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,Z2424,Z3231⟩,⟨⟨Z884,(R Z4100 u96 96),Z884,Z884⟩,Z1536,(R u115 Z2680 115),Z3443⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3756,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1097 70),(R u71 Z1999 71),(R (R Z2829 u39 39) u51 51)⟩,⟨⟨(R Z553 u44 44),Z3902,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1297,Z2320,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z714 71),Z4021,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,(R u121 Z2523 121),Z3257⟩,⟨⟨Z951,Z4122,Z951,Z951⟩,(R (R Z1582 u91 91) u96 96),Z2702,Z3509⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3805,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1130 7),(R (R Z2112 u97 97) u107 107),(R u115 Z2849 115)⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z3942,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,(R u27 Z1328 27),(R u48 Z2340 48),(R u57 Z3106 57)⟩,⟨⟨(R u48 Z752 48),Z4044,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1483,Z2580,Z3331⟩,⟨⟨Z982,Z4162,Z982,Z982⟩,(R Z1612 u64 64),(R Z2750 u125 125),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3615,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1035,(R Z1849 u99 99),Z2779⟩,⟨⟨Z450,Z3854,Z450,Z450⟩,Z1184,(R Z2169 u122 122),Z2894⟩,⟨⟨(R u6 Z647 6),Z3984,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1386,Z2382,Z3198⟩,⟨⟨Z860,Z4085,Z860,Z860⟩,Z1514,Z2647,Z3390⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3716,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1069 6),(R u70 Z1940 70),Z2797⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3877,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u121 Z1252 121),(R Z2299 u41 41),(R u121 Z2938 121)⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2433 u107 107) u112 112),(R Z3235 u64 64)⟩,⟨⟨Z894,(R Z4106 u36 36),Z894,Z894⟩,(R u27 Z1540 27),Z2684,Z3458⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3762,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),Z2011,Z2835⟩,⟨⟨Z569,Z3912,Z569,Z569⟩,Z1303,(R Z2327 u125 125),Z3086⟩,⟨⟨(R u71 Z723 71),Z4028,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2541,(R Z3261 u125 125)⟩,⟨⟨Z958,Z4137,Z958,Z958⟩,(R Z1586 u91 91),(R (R Z2725 u37 37) u49 49),Z3515⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3823,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1144 71),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2862⟩,⟨⟨Z610,Z3952,Z610,Z610⟩,(R (R u27 Z1344 27) u59 59),(R u48 Z2345 48),(R u57 Z3116 57)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4049,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1487,(R Z2589 u122 122),Z3339⟩,⟨⟨Z992,Z4166,Z992,Z992⟩,Z1733,Z2754,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3619,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,Z1043,Z1881,Z2783⟩,⟨⟨Z457,Z3861,Z457,Z457⟩,Z1196,Z2264,Z2902⟩,⟨⟨(R u6 Z653 6),(R Z3990 u96 96),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,(R u48 (R u43 Z2388 43) 48),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R (R Z870 u2 2) u17 17),Z4089,(R (R Z870 u2 2) u17 17),(R (R Z870 u2 2) u17 17)⟩,Z1526,Z2665,Z3417⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3724,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),(R u70 Z1947 70),Z2803⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3881,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1269,Z2304,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4012,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1431,(R u48 Z2450 48),Z3243⟩,⟨⟨Z898,(R Z4111 u36 36),Z898,Z898⟩,(R u27 Z1547 27),Z2688,Z3489⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3776,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),Z2043,(R u115 Z2839 115)⟩,⟨⟨Z576,Z3922,Z576,Z576⟩,Z1312,(R u48 Z2331 48),Z3096⟩,⟨⟨(R u71 Z730 71),Z4032,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3295⟩,⟨⟨Z973,Z4149,Z973,Z973⟩,Z1593,Z2733,Z3528⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3827,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1152 71),Z2148,Z2875⟩,⟨⟨Z618,Z3962,Z618,Z618⟩,(R (R u27 Z1348 27) u59 59),Z2360,(R u57 Z3123 57)⟩,⟨⟨(R u65 Z824 65),Z4054,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R u115 Z2621 115),Z3353⟩,⟨Z999,(R Z1743 u97 97),Z2758,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474300 ok2474300)
