import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1711436585126035516) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 16643981317) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117023) (lf 51133398278219)) (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (node (lf 7315234853) (lf 15301640209) (lf 7315234853) (lf 7315234853)) (lf 5839069255) (lf 53332690001951)) (node (node (lf 84023517546408279781031942) (lf 3342663) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 29140480991253) (lf 12886425658) (lf 29140480991253) (lf 29140480991253)) (lf 15906513101) (lf 6778806309)) (node (node (lf 8117414157133615939732) (lf 3482023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638576115739) (lf 139654620758136) (lf 34638576115739) (lf 34638576115739)) (lf 121510599237829) (lf 13429720636300764741676))) (node (node (node (lf 1597603) (lf 140203773386943) (lf 1597603) (lf 1597603)) (node (lf 819747502366670982) (lf 12214255623) (lf 819747502366670982) (lf 819747502366670982)) (lf 7121298999747529801888) (lf 122060489179290)) (node (node (lf 663569) (lf 3457321) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 14227767320) (lf 4228259887) (lf 4228259887)) (lf 44535120437257) (lf 140202833862871)) (node (node (lf 48930482233365) (lf 3375445) (lf 48930482233365) (lf 48930482233365)) (node (lf 846777897163456660) (lf 15302393956) (lf 846777897163456660) (lf 846777897163456660)) (lf 100949364644900102929465414) (lf 811047)) (node (node (lf 10671579287) (lf 3219847) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 52232641372183) (lf 139104127590573))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 828755251310133384) (lf 15301640199) (lf 828755251310133384) (lf 828755251310133384)) (lf 97322144410151951708749891) (lf 68725718556749)) (node (node (lf 10134659219) (lf 3506485) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 119858042454056) (lf 12819226791) (lf 12819226791)) (lf 58829979607107) (lf 53332690051105)) (node (node (lf 120407194837147) (lf 3440987) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813353) (lf 123159530176596) (lf 31339772813353) (lf 31339772813353)) (lf 123709085573321) (lf 8120999977)) (node (node (lf 1008894837821505680) (lf 1105925) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100906021021) (lf 53332287348761) (lf 140203773485231))) (node (node (node (lf 1286289) (lf 3391763) (lf 1286289) (lf 1286289)) (node (lf 129204227498147) (lf 12214255633) (lf 129204227498147) (lf 129204227498147)) (lf 125907571876035) (lf 139103322218701)) (node (node (lf 117110136283283) (lf 3195197) (lf 117110136283283) (lf 117110136283283)) (node (lf 7084346957107568115856) (lf 128654940913716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436448843) (lf 1013431976714764496)) (node (node (lf 2214830101) (lf 3457381) (lf 2214830101) (lf 2214830101)) (node (lf 136902151184567) (lf 136354072559706) (lf 136902151184567) (lf 136902151184567)) (lf 6107586579) (lf 13355938164155175485482)) (node (node (lf 55528894308389) (lf 1572869) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148511) (lf 119311441764553) (lf 2089209)))) (node (node (node (node (lf 286739) (lf 139104060407996) (lf 286739) (lf 286739)) (node (lf 2751782947) (lf 17046683653) (lf 2751782947) (lf 2751782947)) (lf 140200551866527) (lf 12765570287955625000986)) (node (node (lf 1695889) (lf 3178785) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 16643981329) (lf 11611234469) (lf 11611234469)) (lf 113812943986883) (lf 69825364451415)) (node (node (lf 118209782210711) (lf 3195211) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608782372) (lf 119859250413626) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8707854109071898132676) (lf 7315693637)) (node (node (lf 4228128799) (lf 3473779) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 120960776315076) (lf 15906726061))) (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 2751782949) (lf 1572871) (lf 2751782949) (lf 2751782949)) (lf 869299194036617376) (lf 68725987057755)) (node (node (lf 1712273) (lf 3260715) (lf 1712273) (lf 1712273)) (node (lf 7449468971) (lf 15301640216) (lf 7449468971) (lf 7449468971)) (lf 114912455598217) (lf 122610245099727)) (node (node (lf 84628054252200188107210772) (lf 3490133) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638307680295) (lf 17047224446) (lf 34638307680295) (lf 34638307680295)) (lf 16040730831) (lf 7449894983)) (node (node (lf 14966579351) (lf 3441021) (lf 14966579351) (lf 14966579351)) (lf 68723570810925) (lf 12617969311018801217558) (lf 7449960527))) (node (node (node (lf 1122313) (lf 3178765) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 16643981319) (lf 58827026571307) (lf 58827026571307)) (lf 111063963566275) (lf 123709890978005)) (node (node (lf 1220629) (lf 3424567) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 136350717116456) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 106389051217826615441096736)) (node (node (lf 102815008776339) (lf 3277149) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136297) (lf 138552693194836) (lf 66524279136297) (lf 66524279136297)) (lf 14027432137) (lf 1925227)) (node (node (lf 6644080675) (lf 1089553) (lf 6644080675) (lf 6644080675)) (lf 139101174472877) (lf 53332287332425) (lf 16040730801))) (node (node (node (lf 1417349) (lf 3227925) (lf 1417349) (lf 1417349)) (node (lf 129205167055019) (lf 1572881) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 9298167940976811344076)) (node (node (lf 954862087049461892) (lf 3277119) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557187603) (lf 102266795671606) (lf 3557187603) (lf 3557187603)) (lf 5436448837) (lf 1013430876934635680)) (node (node (lf 6241361941) (lf 3457383) (lf 6241361941) (lf 6241361941)) (node (lf 136902151184553) (lf 128657893703776) (lf 136902151184553) (lf 136902151184553)) (lf 48933972369477) (lf 130857723322538)) (node (node (lf 95119098552483) (lf 14227767301) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 136903762043081) (lf 2089143)))) (node (node (node (node (lf 1204357) (lf 210015244632158) (lf 1204357) (lf 1204357)) (node (lf 3691307043) (lf 1105937) (lf 3691307043) (lf 3691307043)) (lf 9371806279240076607646) (lf 122610379350219)) (node (node (lf 1433759) (lf 3424547) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 17046683665) (lf 12685025453) (lf 12685025453)) (lf 963880284776317062) (lf 69825364418639)) (node (node (lf 963870386419851398) (lf 3178833) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11363464596172608667668) (lf 136351925076026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6376005711) (lf 13134568224772871192612)) (node (node (lf 6375596059) (lf 3375481) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 120960574849172) (lf 139104127639757))) (node (node (node (lf 1220741) (lf 3260675) (lf 1220741) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 14227767303) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033730115) (lf 51133398294557)) (node (node (lf 3422724115) (lf 3359023) (lf 3422724115) (lf 3422724115)) (node (lf 91277957943850287122169894) (lf 17046683672) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 972888033719779464) (lf 140202699612319)) (node (node (lf 1269787) (lf 3424599) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947558) (lf 123158724870216) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966972615) (lf 1612349146315407398)) (node (node (lf 53328528793625) (lf 3359103) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187765) (lf 999917878962077846) (lf 8523735119))) (node (node (node (lf 756683911430455428) (lf 3293453) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827831861283) (lf 17046683655) (lf 58827831861283) (lf 58827831861283)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 29139004497941) (lf 3211577) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702701) (lf 102266661453876) (lf 11879702701) (lf 11879702701)) (lf 129207314784459) (lf 12986944727638820388896)) (node (node (lf 837756402579759250) (lf 3375457) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279119897) (lf 125358687682646) (lf 66524279119897) (lf 66524279119897)) (lf 5839167571) (lf 59930565173291)) (node (node (lf 11208532131) (lf 11274616837) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 48933972287513) (lf 130857723101360))) (node (node (node (lf 1679533) (lf 3211543) (lf 1679533) (lf 1679533)) (node (lf 1053944579064430763) (lf 14227767313) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7822338331541218279556) (lf 9298154428528259072156)) (node (node (lf 47830433718291) (lf 3490115) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840803) (lf 117659958689846) (lf 3959840803) (lf 3959840803)) (lf 7315497029) (lf 6778806307)) (node (node (lf 12684861595) (lf 3391851) (lf 12684861595) (lf 12684861595)) (node (lf 1116998273120780456) (lf 128658162139236) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 51133264076821) (lf 1941613)) (node (node (lf 125905692565667) (lf 14630469637) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405495) (lf 136904298930377) (lf 206716306915384)))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 11274616839) (lf 100616656707747) (lf 100616656707747)) (lf 106115691323553) (lf 122060556427466)) (node (node (lf 1187857) (lf 3227941) (lf 1187857) (lf 1187857)) (node (lf 15906349229) (lf 12214255640) (lf 15906349229) (lf 15906349229)) (lf 4899528773) (lf 123710025195727)) (node (node (lf 31338296188951) (lf 3162451) (lf 31338296188951) (lf 31338296188951)) (node (lf 103366442524836) (lf 14228652116) (lf 103366442524836) (lf 103366442524836)) (lf 7449731147) (lf 15369535652)) (node (node (lf 10805829787) (lf 3473785) (lf 10805829787) (lf 10805829787)) (lf 103366643761306) (lf 52232775720983) (lf 15906676909))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 97318121808009) (lf 14630469639) (lf 97318121808009) (lf 97318121808009)) (lf 5570617411) (lf 68725987057749)) (node (node (lf 5570224147) (lf 3375413) (lf 5570224147) (lf 5570224147)) (node (lf 16040468655) (lf 12886278184) (lf 16040468655) (lf 16040468655)) (lf 58829040083011) (lf 9371950412022486253726)) (node (node (lf 10404224882845128286226) (lf 3227993) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579116744491030) (lf 138551887888456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1712209) (lf 991305)) (node (node (lf 106113677910173) (lf 3473791) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665325) (lf 66526426882133) (lf 16040943791))) (node (node (node (lf 630801) (lf 3244303) (lf 630801) (lf 630801)) (node (lf 96218878664867) (lf 11274616849) (lf 96218878664867) (lf 96218878664867)) (lf 97926090784102505085681668) (lf 139103053766813)) (node (node (lf 83417800140907063963435012) (lf 3440955) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751766697) (lf 117659824472116) (lf 106114751766697) (lf 106114751766697)) (lf 129207314768067) (lf 123709890961617)) (node (node (lf 2214830107) (lf 3514795) (lf 2214830107) (lf 2214830107)) (node (lf 106115288719541) (lf 139652339056726) (lf 106115288719541) (lf 106115288719541)) (lf 6107619411) (lf 13355938164705535475786)) (node (node (lf 1351717) (lf 12214255621) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 66526963769369) (lf 811091))) (node (node (node (lf 647185) (lf 3408153) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 14630469649) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 69825498701915)) (node (node (lf 47832446984211) (lf 3342661) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638579237) (lf 128655075131446) (lf 31339638579237) (lf 31339638579237)) (lf 14832738507) (lf 7181459523)) (node (node (lf 14832378013) (lf 3178861) (lf 14832378013) (lf 14832378013)) (node (lf 34638710399003) (lf 136355146301546) (lf 34638710399003) (lf 34638710399003)) (lf 12544200349672429731860) (lf 68726792478797)) (node (node (lf 125906229469349) (lf 15301640197) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372719) (lf 1117015867454570696) (lf 68726792364093))))) (node (node (node (node (node (lf 155655) (lf 16980476124) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 16644087928) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 51133398278171)) (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315365933) (lf 15302008932) (lf 7315365933) (lf 7315365933)) (lf 5839052867) (lf 69825498701903)) (node (node (lf 100615985488019) (lf 3424585) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538930286629) (lf 109963645616186) (lf 33538930286629) (lf 33538930286629)) (lf 14832738501) (lf 59930162520133)) (node (node (lf 1302559) (lf 3359091) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 139654889193596) (lf 34638576050203) (lf 34638576050203)) (lf 121510599237781) (lf 15906726117))) (node (node (node (lf 873787397950718084) (lf 140203706269886) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 819750800968704134) (lf 12214919222) (lf 819750800968704134) (lf 819750800968704134)) (lf 869299194305118384) (lf 1810525)) (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 14362001432) (lf 7449485359) (lf 7449485359)) (lf 99135164195684672269221896) (lf 123710025162911)) (node (node (lf 48932092846101) (lf 3391829) (lf 48932092846101) (lf 48932092846101)) (node (lf 1499191) (lf 15705047146) (lf 1499191) (lf 1499191)) (lf 14027448523) (lf 909383)) (node (node (lf 12819095707) (lf 3375485) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 12617996333166656897094) (lf 9298226494919463764140))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 828759099802173576) (lf 15301927012) (lf 828759099802173576) (lf 828759099802173576)) (lf 13356277955) (lf 68725718556701)) (node (node (lf 10403094675) (lf 3522869) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 123156577386536) (lf 16040452263) (lf 16040452263)) (lf 12175256455500821782594) (lf 53332555800609)) (node (node (lf 102814874558611) (lf 3490139) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772813337) (lf 125358553464916) (lf 31339772813337) (lf 31339772813337)) (lf 14027448521) (lf 6778593321)) (node (node (lf 1008911880453062800) (lf 1089543) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 106115557138605) (lf 66526426882121) (lf 1144045712696787118))) (node (node (node (lf 1417361) (lf 3490067) (lf 1417361) (lf 1417361)) (node (lf 129205167038635) (lf 12215001142) (lf 129205167038635) (lf 129205167038635)) (lf 117111747289283) (lf 139103322218653)) (node (node (lf 117110136348821) (lf 3277117) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 136351522422836) (lf 3691421747) (lf 3691421747)) (lf 5167996997) (lf 1013431976714764448)) (node (node (lf 4093911069) (lf 3359079) (lf 4093911069) (lf 4093911069)) (node (lf 106115288703145) (lf 138553095848026) (lf 106115288703145) (lf 106115288703145)) (lf 102157552558725185994768402) (lf 130307900137643)) (node (node (lf 55528894341157) (lf 1572997) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705591) (lf 136903762043093) (lf 2040023)))) (node (node (node (node (lf 548883) (lf 139104060407996) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 17046741118) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 12765570287955624935450)) (node (node (lf 1302663) (lf 3211553) (lf 1302663) (lf 1302663)) (node (lf 12684992683) (lf 16644186232) (lf 12684992683) (lf 12684992683)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 819742003734659206) (lf 3244363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11363464596172608782356) (lf 123157785346106) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1695823) (lf 7315693605)) (node (node (lf 6375612447) (lf 3506547) (lf 6375612447) (lf 6375612447)) (lf 11584834533905444192282) (lf 990910679573102740) (lf 139104127639781))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 2751782921) (lf 1572999) (lf 2751782921) (lf 2751782921)) (lf 869298094524989600) (lf 53332555816989)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 15704342552) (lf 4228243495) (lf 4228243495)) (lf 119311039013001) (lf 140202699612375)) (node (node (lf 84628054252196339615170568) (lf 3539285) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638307680279) (lf 116561655005256) (lf 34638307680279) (lf 34638307680279)) (lf 13893198023) (lf 7449894951)) (node (node (lf 14966841503) (lf 3473789) (lf 14966841503) (lf 14966841503)) (lf 68723570810909) (lf 12617996333166656798742) (lf 7449960495))) (node (node (node (lf 40134926082057) (lf 3195149) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 16644104312) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 123709890977997)) (node (node (lf 29138736029715) (lf 3506487) (lf 29138736029715) (lf 29138736029715)) (node (lf 26941189365801) (lf 138549740404776) (lf 26941189365801) (lf 26941189365801)) (lf 129206509478091) (lf 12986944728738600517664)) (node (node (lf 120407194820755) (lf 3342685) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136281) (lf 139652204838996) (lf 66524279136281) (lf 66524279136281)) (lf 15101206733) (lf 61030211084363)) (node (node (lf 2886000675) (lf 1187973) (lf 2886000675) (lf 2886000675)) (lf 139101174472861) (lf 66526963769429) (lf 15906513073))) (node (node (node (lf 1679493) (lf 3277077) (lf 1679493) (lf 1679493)) (node (lf 129205167022243) (lf 1573009) (lf 129205167022243) (lf 129205167022243)) (lf 125907840344261) (lf 8265136760400524181660)) (node (node (lf 954862087519248516) (lf 3350935) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3959873587) (lf 12886392886) (lf 3959873587) (lf 3959873587)) (lf 6241787981) (lf 827491)) (node (node (lf 6241624093) (lf 3211625) (lf 6241624093) (lf 6241624093)) (node (lf 864792845495992488) (lf 136354475212896) (lf 864792845495992488) (lf 864792845495992488)) (lf 48933972369429) (lf 1071986469458493610)) (node (node (lf 99517145063587) (lf 14228168788) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 123709622493385) (lf 1761463)))) (node (node (node (node (lf 1335429) (lf 210015244632126) (lf 1335429) (lf 1335429)) (node (lf 3691372583) (lf 1187975) (lf 3691372583) (lf 3691372583)) (lf 106115691421857) (lf 122610379350171)) (node (node (lf 1695903) (lf 3522851) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 17046839422) (lf 15906250925) (lf 15906250925)) (lf 963883583311200390) (lf 69825364418591)) (node (node (lf 18143619768341) (lf 3211601) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447573) (lf 138550948364346) (lf 103916265447573) (lf 103916265447573)) (lf 7449747535) (lf 130307497435301)) (node (node (lf 4228112407) (lf 3408249) (lf 4228112407) (lf 4228112407)) (lf 104466222637226) (lf 990910679573102740) (lf 139104127639725))) (node (node (node (lf 1351813) (lf 3293443) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 14228185172) (lf 97318121824421) (lf 97318121824421)) (lf 5570601027) (lf 68725718605901)) (node (node (lf 5570207763) (lf 3440943) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 98967321215016) (lf 11879702699) (lf 11879702699)) (lf 972891882211819656) (lf 8265145767599913156766)) (node (node (lf 50031738724379) (lf 3473751) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835947542) (lf 125357748158536) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040714439) (lf 991333)) (node (node (lf 53328528777241) (lf 3383707) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187757) (lf 1777753) (lf 8523735087))) (node (node (node (lf 900799099506311300) (lf 3326221) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994520702001000833058) (lf 17046757502) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412161093) (lf 139103053766869)) (node (node (lf 46731190542357) (lf 3309881) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783081) (lf 12886376500) (lf 106114751783081) (lf 106114751783081)) (lf 120410416439491) (lf 123710025179345)) (node (node (lf 981871590655615122) (lf 3408225) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279021593) (lf 128657222615126) (lf 66524279021593) (lf 66524279021593)) (lf 6107603027) (lf 59930564976683)) (node (node (lf 11476967587) (lf 11275378728) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697964) (lf 66526426865689) (lf 130857723101360))) (node (node (node (lf 918828892453732484) (lf 3227927) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944578930204834) (lf 14228267092) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412634141899923931268) (lf 9298167940976408625308)) (node (node (lf 30238650343447) (lf 3178821) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840787) (lf 119858981978166) (lf 3959840787) (lf 3959840787)) (lf 7315628109) (lf 876643)) (node (node (lf 14832345243) (lf 3441003) (lf 14832345243) (lf 14832345243)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (lf 48933972254741) (lf 68726792478821)) (node (node (lf 125906229436579) (lf 14630821978) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 1008925627905638600) (lf 16711884985)))) (node (node (node (node (lf 1597575) (lf 17114718431) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 11275395112) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171377) (lf 122060556427418)) (node (node (lf 139273) (lf 3309861) (lf 139273) (lf 139273)) (node (lf 8707709976289488486564) (lf 12482723864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 40136939708425) (lf 140202833862875)) (node (node (lf 48930482233367) (lf 3227987) (lf 48930482233367) (lf 48930482233367)) (node (lf 103366442524820) (lf 14362869846) (lf 103366442524820) (lf 103366442524820)) (lf 6375989319) (lf 129757741613220)) (node (node (lf 10805829783) (lf 3506553) (lf 10805829783) (lf 10805829783)) (lf 104466155389082) (lf 52232641470535) (lf 16980484301))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 101716705222793) (lf 14630838362) (lf 101716705222793) (lf 101716705222793)) (lf 6644359235) (lf 53332555767837)) (node (node (lf 3422773267) (lf 3391797) (lf 3422773267) (lf 3422773267)) (node (lf 11745452199) (lf 109962437656616) (lf 11745452199) (lf 11745452199)) (lf 58829979623499) (lf 1843297)) (node (node (lf 10404368998033204142098) (lf 3277145) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819308727) (lf 139651399532616) (lf 12819308727) (lf 12819308727)) (lf 53331750412361) (lf 991273)) (node (node (lf 123708011454623) (lf 3506559) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665309) (lf 48934106603545) (lf 17114718415))) (node (node (node (lf 237573) (lf 3260687) (lf 237573) (lf 237573)) (node (lf 102816082665643) (lf 11275477032) (lf 102816082665643) (lf 102816082665643)) (lf 97926681079912863791333380) (lf 123709890928845)) (node (node (lf 83418980732527781374738436) (lf 3506491) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686313) (lf 119858847760436) (lf 11879686313) (lf 11879686313)) (lf 981897982156300482) (lf 123709890961569)) (node (node (lf 1946378261) (lf 3375461) (lf 1946378261) (lf 1946378261)) (node (lf 101717107974313) (lf 123159932829786) (lf 101717107974313) (lf 101717107974313)) (lf 5839151171) (lf 13355938164705535475754)) (node (node (lf 29139809902627) (lf 12214902838) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808193998979228) (lf 66526426767385) (lf 811059))) (node (node (node (lf 647175) (lf 3424537) (lf 647175) (lf 647175)) (node (lf 4094009387) (lf 14630920282) (lf 4094009387) (lf 4094009387)) (lf 43435608825923) (lf 53332690034719)) (node (node (lf 47832447049751) (lf 3162439) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638579221) (lf 136351656640566) (lf 31339638579221) (lf 31339638579221)) (lf 15906480331) (lf 7181459491)) (node (node (lf 12684861589) (lf 3309933) (lf 12684861589) (lf 12684861589)) (node (lf 33539064487979) (lf 138554169589866) (lf 33539064487979) (lf 33539064487979)) (lf 12544182333624451366932) (lf 68726792478765)) (node (node (lf 125906229502117) (lf 15301910628) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372703) (lf 1117015867454554312) (lf 208915598770268))))) (node (node (node (node (node (lf 286727) (lf 16980476092) (lf 286727) (lf 286727)) (node (lf 25841275035683) (lf 16912449541) (lf 25841275035683) (lf 25841275035683)) (lf 105015911309471) (lf 52232909905995)) (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307651620) (lf 15704342545) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5839118407) (lf 69825498701855)) (node (node (lf 118208171532435) (lf 3457353) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286613) (lf 116560715481146) (lf 33538930286613) (lf 33538930286613)) (lf 15906480325) (lf 59930162520101)) (node (node (lf 2214846491) (lf 3391859) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 119311307415701) (lf 16980484331))) (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 12482723847) (lf 819750800901554310) (lf 819750800901554310)) (lf 869299194305118368) (lf 53332555817045)) (node (node (lf 1319057) (lf 3195179) (lf 1319057) (lf 1319057)) (node (lf 3154468903) (lf 14630469656) (lf 3154468903) (lf 3154468903)) (lf 119310502125705) (lf 140202833862863)) (node (node (lf 84626873552489231146975240) (lf 3424597) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 34638441930775) (lf 16644571256) (lf 34638441930775) (lf 34638441930775)) (lf 14027448519) (lf 909351)) (node (node (lf 14966579355) (lf 3391869) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 103366625961301253300994070) (lf 1957999))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 828759099802157192) (lf 15704342535) (lf 828759099802157192) (lf 828759099802157192)) (lf 13624713411) (lf 105180088500219139439820828)) (node (node (lf 10403111059) (lf 3359031) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 125355600674856) (lf 16040583343) (lf 16040583343)) (lf 12175328513094859710530) (lf 53332555735073)) (node (node (lf 120407060603027) (lf 3178845) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136309) (lf 128657088397396) (lf 66524279136309) (lf 66524279136309)) (lf 15101206735) (lf 8120770601)) (node (node (lf 2617548835) (lf 139269) (lf 2617548835) (lf 2617548835)) (lf 106115557138589) (lf 48934106505241) (lf 16040960209))) (node (node (node (lf 1679505) (lf 3178773) (lf 1679505) (lf 1679505)) (node (lf 102816082649251) (lf 12482723857) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 139103053717709)) (node (node (lf 810733704834072708) (lf 3162431) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959857203) (lf 138550545711156) (lf 3959857203) (lf 3959857203)) (lf 6241755211) (lf 1013431976714698912)) (node (node (lf 6241394717) (lf 3408231) (lf 6241394717) (lf 6241394717)) (node (lf 136902151184565) (lf 139652607492186) (lf 136902151184565) (lf 136902151184565)) (lf 1744981) (lf 131407411765419)) (node (node (lf 88253503491431971867082756) (lf 13422362629) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705583) (lf 123709622509769) (lf 2039991)))) (node (node (node (node (lf 548899) (lf 2089087) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 139271) (lf 3154452519) (lf 3154452519)) (lf 7084410014100092207262) (lf 12765561280206010400794)) (node (node (lf 1433735) (lf 3277089) (lf 1433735) (lf 1433735)) (node (lf 15906218155) (lf 16912449553) (lf 15906218155) (lf 15906218155)) (lf 118211393167559) (lf 69825364451407)) (node (node (lf 963857191810515078) (lf 3342667) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11363446580124630417428) (lf 125356808634426) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465227) (lf 6778560549)) (node (node (lf 2080595991) (lf 3539315) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 120960776315028) (lf 130307900350669))) (node (node (node (lf 565253) (lf 3227907) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 13422362631) (lf 3825541157) (lf 3825541157)) (lf 1597507) (lf 51133398294605)) (node (node (lf 1543675923) (lf 3457325) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 16643981336) (lf 7449468967) (lf 7449468967)) (lf 972891882211819716) (lf 122610245099679)) (node (node (lf 84628054252200188107210760) (lf 3359063) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 30239992635415) (lf 117661166649416) (lf 30239992635415) (lf 30239992635415)) (lf 14966972619) (lf 6644359207)) (node (node (lf 8191210140627843104918) (lf 3506557) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658617006051033448476) (lf 12617996332616565440534) (lf 69826438324303))) (node (node (node (lf 79791760533807327459983364) (lf 3244301) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827026554915) (lf 16912449543) (lf 58827026554915) (lf 58827026554915)) (lf 46734143692867) (lf 139103322218715)) (node (node (lf 46730922074131) (lf 3522871) (lf 46730922074131) (lf 46730922074131)) (node (lf 1369121227842879504) (lf 139649252048936) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 120410282221763) (lf 12986944728738600452128)) (node (node (lf 120409073901723) (lf 3318163) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638497305) (lf 119861129461846) (lf 31339638497305) (lf 31339638497305)) (lf 15101206729) (lf 61030211084331)) (node (node (lf 6644129827) (lf 196613) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 53332287332377) (lf 15973843152))) (node (node (node (lf 1417373) (lf 3326229) (lf 1417373) (lf 1417373)) (node (lf 837765199746654370) (lf 13422362641) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 9298167940976811344028)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 109963377180726) (lf 3691405347) (lf 3691405347)) (lf 7315529805) (lf 7181475939)) (node (node (lf 10805813403) (lf 3228009) (lf 10805813403) (lf 10805813403)) (node (lf 1116998273120780468) (lf 138553498501216) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 51132995625029) (lf 129758144315562)) (node (node (lf 125905424130211) (lf 14362001413) (lf 125905424130211) (lf 125905424130211)) (lf 11732412989545260630046) (lf 136904298930389) (lf 139654621479094)))) (node (node (node (node (lf 1597573) (lf 210015244501054) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 196615) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691389105) (lf 121510733373595)) (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 11274616856) (lf 12684992677) (lf 12684992677)) (lf 1646665) (lf 105784551419033653416149022)) (node (node (lf 31337759301653) (lf 3260753) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973625493) (lf 139650460008506) (lf 101716973625493) (lf 101716973625493)) (lf 5302214727) (lf 15839568068)) (node (node (lf 6375596055) (lf 3424633) (lf 6375596055) (lf 6375596055)) (lf 104466222637210) (lf 1761367) (lf 16980484325))) (node (node (node (lf 1613957) (lf 3326211) (lf 1613957) (lf 1613957)) (node (lf 101716168335497) (lf 14362001415) (lf 101716168335497) (lf 101716168335497)) (lf 6644342851) (lf 68725718605853)) (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 100066832859176) (lf 11879702695) (lf 11879702695)) (lf 972891882211803272) (lf 9371954918371161129118)) (node (node (lf 50031738740763) (lf 3490135) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437233557518980268054) (lf 128656283091016) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040845519) (lf 827465)) (node (node (lf 10625473221738958618640) (lf 3408255) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557187741) (lf 53332287348821) (lf 17114718443))) (node (node (node (lf 237585) (lf 3162383) (lf 237585) (lf 237585)) (node (lf 10994736874783114616866) (lf 196625) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 121510733455517)) (node (node (lf 46732801155093) (lf 3359035) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702697) (lf 109963242962996) (lf 11879702697) (lf 11879702697)) (lf 129206509461699) (lf 123710025179297)) (node (node (lf 981886983952629915) (lf 3440993) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11511308765289750265880) (lf 136353804124246) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 5704933443) (lf 61030076801099)) (node (node (lf 11476983971) (lf 12080021509) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697948) (lf 66526963769417) (lf 15973613744))) (node (node (node (lf 253969) (lf 3277079) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 14362001425) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172895966150788) (lf 1826911)) (node (node (lf 47830836387863) (lf 3195205) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 811075)) (node (node (lf 10805813397) (lf 3457387) (lf 10805813397) (lf 10805813397)) (node (lf 34638710399027) (lf 138553766936676) (lf 34638710399027) (lf 34638710399027)) (lf 51132995510293) (lf 59930565189709)) (node (node (lf 99517413531813) (lf 15033171973) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 1117015867454570708) (lf 16711876792)))) (node (node (node (node (lf 1335443) (lf 17114718399) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 12080021511) (lf 100617059360931) (lf 100617059360931)) (lf 106115557105825) (lf 999920078253801626)) (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (node (lf 1433647) (lf 1572888) (lf 1433647) (lf 1433647)) (lf 5436416071) (lf 123710025195679)) (node (node (lf 48932092846103) (lf 3277139) (lf 48932092846103) (lf 48932092846103)) (node (lf 101167217803412) (lf 14631305306) (lf 101167217803412) (lf 101167217803412)) (lf 7449731143) (lf 129757741613220)) (node (node (lf 12819112095) (lf 3539321) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 52232641470487) (lf 16980484269))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 828759099802173604) (lf 15033171975) (lf 828759099802173604) (lf 828759099802173604)) (lf 5570650179) (lf 68725987057741)) (node (node (lf 5570256915) (lf 3424565) (lf 5570256915) (lf 5570256915)) (node (lf 12819226795) (lf 116559507521576) (lf 12819226795) (lf 12819226795)) (lf 58829174300739) (lf 53332690051161)) (node (node (lf 87421711769747) (lf 3359067) (lf 87421711769747) (lf 87421711769747)) (node (lf 855785096552431766) (lf 117661971955796) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750395977) (lf 598057)) (node (node (lf 123708011454621) (lf 3539327) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 53332287348809) (lf 17114718383))) (node (node (node (lf 630813) (lf 3293455) (lf 630813) (lf 630813)) (node (lf 129204361732267) (lf 12080021521) (lf 129204361732267) (lf 129204361732267)) (lf 97926681115943859833552900) (lf 139103322218709)) (node (node (lf 99516339626131) (lf 3522875) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 123157382692916) (lf 12953460909) (lf 12953460909)) (lf 1053955576194228418) (lf 123709890896033)) (node (node (lf 4093878299) (lf 3391845) (lf 4093878299) (lf 4093878299)) (node (lf 136901614297269) (lf 125358956118106) (lf 136901614297269) (lf 136901614297269)) (lf 5839151123) (lf 13355938164705535279146)) (node (node (lf 55528894275619) (lf 12482723845) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 103971162662587912732344344) (lf 679987))) (node (node (node (lf 385055) (lf 3490073) (lf 385055) (lf 385055)) (node (lf 7315234859) (lf 15033171985) (lf 7315234859) (lf 7315234859)) (lf 47833655337027) (lf 53332690001999)) (node (node (lf 84022336846697872777953286) (lf 3211591) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661834789) (lf 138550679928886) (lf 33538661834789) (lf 33538661834789)) (lf 14027432133) (lf 1876069)) (node (node (lf 14832345237) (lf 3342701) (lf 14832345237) (lf 14832345237)) (node (lf 33539064487963) (lf 139653681234026) (lf 33539064487963) (lf 33539064487963)) (lf 12544200348022960848916) (lf 68726792429645)) (node (node (lf 6641602578041397330052) (lf 15704342533) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117047) (lf 1794139) (lf 208915598770236))))) (node (node (node (node (node (lf 548871) (lf 16980345020) (lf 548871) (lf 548871)) (node (lf 30239321546787) (lf 16912523388) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866543) (lf 12765570287955625001034)) (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 15704662122) (lf 11879686315) (lf 11879686315)) (lf 98530627489893313900199942) (lf 52232909938767)) (node (node (lf 118209782145171) (lf 3162443) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661720085) (lf 117660227125306) (lf 33538661720085) (lf 33538661720085)) (lf 15906611405) (lf 55531981545509)) (node (node (lf 2214846487) (lf 3424627) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 121510330671253) (lf 15906726093))) (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 12483354682) (lf 1384489) (lf 1384489)) (lf 869299194305052832) (lf 53332555817037)) (node (node (lf 1450129) (lf 3244331) (lf 1450129) (lf 1450129)) (node (lf 4228243499) (lf 15033171992) (lf 4228243499) (lf 4228243499)) (lf 119311039013061) (lf 140202833862815)) (node (node (lf 84628054144109948558278664) (lf 3473749) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 31339772698647) (lf 16913006716) (lf 31339772698647) (lf 31339772698647)) (lf 14966989007) (lf 581671)) (node (node (lf 12819095703) (lf 3416479) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 12617996333166656897046) (lf 8523735147))) (node (node (node (lf 1630343) (lf 3227913) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 15704580202) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 105181121531399715726917660)) (node (node (lf 84672462880915) (lf 3408183) (lf 84672462880915) (lf 84672462880915)) (node (lf 8781505959783715651750) (lf 128654135607336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113813212455107) (lf 12986944728738600517712)) (node (node (lf 120409073885339) (lf 3195229) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772715033) (lf 136353669906516) (lf 31339772715033) (lf 31339772715033)) (lf 123709085556937) (lf 1621361843262521384)) (node (node (lf 2885984291) (lf 1187845) (lf 2885984291) (lf 2885984291)) (lf 139101174472885) (lf 66526426882073) (lf 16040960177))) (node (node (node (lf 1286277) (lf 3195157) (lf 1286277) (lf 1286277)) (node (lf 129204361715875) (lf 12483436602) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 139103053717661)) (node (node (lf 954848892909928580) (lf 3244351) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187619) (lf 139650057355316) (lf 3557187619) (lf 3557187619)) (lf 7315497035) (lf 1013431976446263456)) (node (node (lf 4093878293) (lf 3424615) (lf 4093878293) (lf 4093878293)) (node (lf 136901614280873) (lf 125359358771296) (lf 136901614280873) (lf 136901614280873)) (lf 51133264076883) (lf 130857723322570)) (node (node (lf 88255274378863047984037892) (lf 13422862408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705567) (lf 136904298930391) (lf 2089175)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438225983) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3691323431) (lf 1187847) (lf 3691323431) (lf 3691323431)) (lf 9371810785588483047582) (lf 12765570287405265141786)) (node (node (lf 1695879) (lf 3391779) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 16912621692) (lf 11879686309) (lf 11879686309)) (lf 927851487757353094) (lf 69825364451359)) (node (node (lf 963870385950048390) (lf 3457359) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11363464594523139899412) (lf 128655343566906) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436465223) (lf 59930162274341)) (node (node (lf 4228112411) (lf 3252619) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 118761551593620) (lf 130307900350637))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 2751766537) (lf 13422878792) (lf 2751766537) (lf 2751766537)) (lf 4765294659) (lf 68725718605909)) (node (node (lf 1812111379) (lf 3522861) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 16912449560) (lf 7449600047) (lf 7449600047)) (lf 936859236700815496) (lf 140202699612367)) (node (node (lf 84628054252200188107194376) (lf 3408215) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638307581975) (lf 119860189937736) (lf 34638307581975) (lf 34638307581975)) (lf 16040714443) (lf 7449665575)) (node (node (lf 1318945) (lf 3539325) (lf 1318945) (lf 1318945)) (lf 11658900734477227884572) (lf 14967038103) (lf 69826438324271))) (node (node (node (lf 79791760605864921497911300) (lf 3260685) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 16912539772) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 123709890977949)) (node (node (lf 46732801122323) (lf 3178809) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 100067638165556) (lf 106114751783085) (lf 106114751783085)) (lf 129206375243971) (lf 12986944728738332016672)) (node (node (lf 120409073868947) (lf 3342687) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279119913) (lf 123159664394326) (lf 66524279119913) (lf 66524279119913)) (lf 8265082710607389065360) (lf 59930565173323)) (node (node (lf 87650737709102135901454371) (lf 1089560) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 66526426865737) (lf 15973843120))) (node (node (node (lf 1679517) (lf 3162391) (lf 1679517) (lf 1679517)) (node (lf 1053937981860438178) (lf 13422960712) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 9298167940976811278492)) (node (node (lf 30238247673875) (lf 3424579) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405331) (lf 116560447045686) (lf 3691405331) (lf 3691405331)) (lf 6241755205) (lf 6778806339)) (node (node (lf 10537361557) (lf 3359083) (lf 10537361557) (lf 10537361557)) (node (lf 1116994424628740264) (lf 139653010145376) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 51132995624981) (lf 130857655943338)) (node (node (lf 99517413499043) (lf 14362386518) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070832476190) (lf 136903762026697) (lf 2039929)))) (node (node (node (node (lf 1204359) (lf 1720444884026638398) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 1105944) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389089) (lf 122610245001371)) (node (node (lf 927837191354318982) (lf 3195173) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218149) (lf 12080021528) (lf 15906218149) (lf 15906218149)) (lf 44535120453701) (lf 123710025195735)) (node (node (lf 48929945346069) (lf 3342673) (lf 48929945346069) (lf 48929945346069)) (node (lf 103915996881045) (lf 13423345736) (lf 103915996881045) (lf 103915996881045)) (lf 6375989323) (lf 15839568036)) (node (node (lf 6375858207) (lf 3449251) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 48934106587207) (lf 15906676941))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 14362402902) (lf 101716705222821) (lf 101716705222821)) (lf 5033746499) (lf 53332555767885)) (node (node (lf 3422740499) (lf 3309873) (lf 3422740499) (lf 3422740499)) (node (lf 12819243183) (lf 102265856147496) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 9371954918370892693662)) (node (node (lf 50031738707987) (lf 3539287) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835849238) (lf 136352864600136) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8781650092566125297862) (lf 827433)) (node (node (lf 10625756950164884652048) (lf 3441023) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139101174472891) (lf 48934106603593) (lf 16040943823))) (node (node (node (lf 368657) (lf 3211535) (lf 368657) (lf 368657)) (node (lf 10994736881380318609451) (lf 1187864) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042086981) (lf 139103053766861)) (node (node (lf 46732801187861) (lf 3391803) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 116560312827956) (lf 12953460911) (lf 12953460911)) (lf 129207314800843) (lf 123710025113761)) (node (node (lf 1286173) (lf 3490145) (lf 1286173) (lf 1286173)) (node (lf 11511308765289616048152) (lf 138552827412566) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 5704933395) (lf 61030076801067)) (node (node (lf 93469629776035) (lf 12080685108) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401632412) (lf 53332287234073) (lf 15839396016))) (node (node (node (lf 385041) (lf 3375385) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 14362484822) (lf 1417261) (lf 1417261)) (lf 8412670172896167501956) (lf 53332690034775)) (node (node (lf 47832447000599) (lf 3227973) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538930286643) (lf 125356540198966) (lf 33538930286643) (lf 33538930286643)) (lf 13758980293) (lf 811043)) (node (node (lf 12684894365) (lf 3539307) (lf 12684894365) (lf 12684894365)) (node (lf 34638710399019) (lf 139653278580836) (lf 34638710399019) (lf 34638710399019)) (lf 12544200349672429731908) (lf 59930565189677)) (node (node (lf 125905692598437) (lf 15033475168) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 1117012018962530504) (lf 2072701)))) (node (node (node (node (lf 1597587) (lf 17114587327) (lf 1597587) (lf 1597587)) (node (lf 783718705347707014) (lf 12080701492) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115288670369) (lf 120960977551514)) (node (node (lf 401425) (lf 3424553) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 13422362648) (lf 3288719399) (lf 3288719399)) (lf 5973286983) (lf 123710025162959)) (node (node (lf 31338296188949) (lf 3342675) (lf 31338296188949) (lf 31338296188949)) (node (lf 103366241058964) (lf 15033958496) (lf 103366241058964) (lf 103366241058964)) (lf 7449862223) (lf 909411)) (node (node (lf 14966595743) (lf 3187075) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 47834326425623) (lf 139104127590605))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 792726454291169416) (lf 15033491552) (lf 792726454291169416) (lf 792726454291169416)) (lf 6644392003) (lf 68725987057693)) (node (node (lf 82814444134824463330082835) (lf 3473717) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452267) (lf 117659019165736) (lf 16040452267) (lf 16040452267)) (lf 58829979639883) (lf 53332690051153)) (node (node (lf 102815008792731) (lf 3391835) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 119860995244116) (lf 1515577) (lf 1515577)) (lf 12396576851988690042896) (lf 8121000009)) (node (node (lf 864779649745649808) (lf 57349) (lf 864779649745649808) (lf 864779649745649808)) (lf 139100906021037) (lf 66526963769431) (lf 140203773485263))) (node (node (node (lf 9887797121271134814212) (lf 3326223) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102815948431523) (lf 12080783412) (lf 102815948431523) (lf 102815948431523)) (lf 117111478853827) (lf 123709890928797)) (node (node (lf 117108525670547) (lf 3178813) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460905) (lf 125356405981236) (lf 12953460905) (lf 12953460905)) (lf 1679437) (lf 123709622460577)) (node (node (lf 6241361947) (lf 3424613) (lf 6241361947) (lf 6241361947)) (node (lf 106115288719529) (lf 128657491050586) (lf 106115288719529) (lf 106115288719529)) (lf 6107586627) (lf 13355929156955920744490)) (node (node (lf 29140078370853) (lf 12483338298) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148527) (lf 123709622509781) (lf 203416228479026))) (node (node (node (lf 647199) (lf 3522841) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 15033573472) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 69825498701911)) (node (node (lf 84023517438318590189256710) (lf 3227975) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661834773) (lf 139650191573046) (lf 33538661834773) (lf 33538661834773)) (lf 14832771277) (lf 6778806341)) (node (node (lf 14832607389) (lf 3285391) (lf 14832607389) (lf 14832607389)) (node (lf 34638576115755) (lf 138555109113976) (lf 34638576115755) (lf 34638576115755)) (lf 12544200349672429617172) (lf 68726792429613)) (node (node (lf 8412490009117514285188) (lf 15704563818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117039) (lf 52233044189211) (lf 208915598639164))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3244625c35306a227444ea89e1067e312a5c9c9931072248c5c94c4b938e009462583c50e6627e40fc8be699531e54653c46d0e2932963cd87d699471e5c3eb4ca18f36324a5c9cc7513d21ce45c989e4993f0c9c64ec0f70fca27625cbcb971179326e5cb8924993319fc40a4c1181ee27642e38c10864f27b43f58326992300a40138c90992f305c4a84c8b805600a4013812f06220cb443c4c858582025a41dc9290ffe20fc4d6432793da20bc014802713b2278419383250fc6280441d8c90989321f441f899b0fe1303634186cf1143144c408483b87ba04c44e380250b66174c2ec85db0fce27a44fa89e514120f8c4ee8395076a0ecc642432d934e22ea193c82f0052009c41d8327065a228464582030fc628042ec85db13ea279410789d1192a31246064c958f4a32362a682df0fa9303645c82df005600a4186873313aa306c4fc483b905e20ec646834b181925764d3895c907703b408e87e31402174c2ec85db13d227d44f28c8b0b6620ea649c79d00e520ee3f18a01138e2704012883b102a204c33a87a50f4e16c44fe848d0916153437086e70cb6197c32481bb09b601cc04b825d0edd20ee4db883b11920cc41718b9313a932463f8812f1336323e4ac887c991b00a401388a1825e21f441f899b11412ff65fe881299171f9c5044b938e661cec4fc8b9313a132262368718990f1e9c3984c8580e6320e32d8c8188d2162263ec73313f131e641d89949103267c4404c778356103a607c8150a3e204a450c7f11819220e041813b10ae20f64d08882905f063408c811b181e20bc07b89e113b206bc63c89f5107a0f741fe8a09182219fc63e483d93b230444f089d9005600a401387f11326266441c883d1176228464089d506220e74212842706be0b2463b4c8186b210a439d82df13a131e602d89c500021aec0db8889104e2154440813918f204ea63ec7f11832205263cc9d9182215644ec89c5137e31e463e868907ca020c3f88991108624b44d88c7f8b4614744084c7d93b21fa45044c798fd231e263dc9910d12210c4d8881498f3230c5044c778462274263ac02d005231c2639c1f90e2d31c62a8857a98df20f44504c6d8fbe22e44d9898298d71aa426b862098d3118c2c44c678f4201ca417c9ed0fc620ba632c6390afd30e645c884313622042417c82f187227b2630c2df084d30e662181190236280439d89d106562804015802918c230e2631c665100531864f08c5f87ba0d8c0d78c5098bb264c62dc9a7134931664c9862918af20e44d287fe98ab305c45c482f93da20bc6064c4f975622e2623c3f7174920be607811b0232063400089bf188e27640808873105e21646274c538cf22052627cc4f035e27841af88c314120ff4628c2df0851311e6238c4f8e762742461c9c5137e1fc44c8884313622054409851f1185311e62382e305d62754626c9dd13c20d8c1d88c4b8e6630544fc4c47866230ee62388c498570b7c2154c0f81da303c61d80f7185627644e8820307ba0cf41af89e0985730ec07b89d918563042624c8431362204a615c119023630ec07b89d90fd228243928c2a988f210c4c887f0988b192430d48c38f66020a420c841118530ee4f68c3b18871fac4ec4c3b93da303c08d8119065a30ec6064c4186d230fe16f8242986730cc4914c3b9876274261ec7950fad30ee101802b00521ccc4fc89e105be306c61cc9d5186f0c3461ac8bb186720e4618c9930fe130be1e48072985b271c4e080250bca15343ea86e70dd21f5c34f86a30f2e1e6404b8073058a05fc2134c2b902630a660c87f092c320fc49449278af625844c08926984f15ec612c30d184724a4610c9591181307e4d38922983b2f1c45f4c1b86c607e411e4c199322305e4d989b0982b07e418c4c138c521ffa607cc0f01ee276439d8c118fca2802607c9ed0e7630363f18a0098170e14604c84311a9301e1728c05805600a41864c0388da12d2600c78b10092ffe4988bfd932e26da47fc98f11fd2fee37987de97f3156434384850b452fde2f286a10dcd2f665ec88ba97eb0f1c2154bf3878e2012454c97f11512fc617283a306112fbe281807297db154c3ef4bdd89f22f725f5c43109c6130c22d8be9920e267c4794be78e321c5c282879900e52f9638c87170a0a11c25f1c6ed0ee61d625f0c9a317bf26cc4b74bdd89f6200a5edc25b072d2f664d3899297af03ec07c8b9e92d326044b44bd5819215e25e9c1d90e352f462258714979f0c2c06a8aa6979b0e540d5861a9797053c30d4bc987ea0e525e3c83d12c12f1607b83329787083c1984bbd977a24b25e0c5070ecd2efe41c88bb06152ef64218920975f003c0f18bae9777195c0394bb987821e425dbc7690ede0a6427d8072976b215c415c05f1056212a412c825001d2ece26c876c9763003c5d7c05f104a267c4244bad93222eae4d988c48f2721544cf89108f231e4c3c880729753135c5d3c6af0c312e961d8839497470f8c4094ba18e662d9a5cfc21104262e7600780831052268442b4b9b90ae020a5ccc7fb172f20ec4d44b95888a1d9a5c9c46d172307e438c4b8b97122bac5c5834903f22ae25c7cb8d169e17545964b8d8b7e170c5984b8b867e0c645c4caeb068a2b4a5c3cb510b7e2d9a5c2cb85170e2cf42df8b40970f172c2dc8b4e970b2d1c5aa85b516d5) (q (ReplayFast.packedGroup 6 0x29c0528429084e0cfc1ce87ff134620e44218a8b118a0da452d8a571b4703dc6974839867e19d44d189a5108620e46d1899314f61fc434d85bf14fd369e54780a7014a0ff42148427067e0d841ce8a8b14ae171c68f4da598ae264a6d1c5591b4624f44c186090fbe04c417182eb14be311c5334da39b161ed43798a869b4320e44d287fa9247367c4918089010a194c32e86b29b3f1f9c6c8cd91151e2a4c33a86231b3702a40538d9a9b3b24c43ff4d9b8fae1f543b887a51b331fec6cbc9311021365636587ff1b27316c4a94d919246022404286530cba1ad26c3c1310c1135de070831e9247019403089231aee1a84355866a9aef35dc4918d870f0a363e05480a70fad363652d8a5f03f209126c5c0a9014e1f526c3cd871b131f8c5454d879a2a02a40538089010e1e543e187d09b0b03541864d83866236064db8d7f932e23224b3c99712cd30f661e8a829afb174c06a8c33986615e26bdc35114ad35e63f885d314ad35de491806500c219cc34b86709aeb24d44ac88ca9ae724bc4d389849ae3154424084550b462ef42bb4923924629aa6b1c7d70f2a3452491ca7314ee358c54586750c46295c4918a770b72029c05187f1067e0d441a98a5f14b609140fc8d14924716e42a880a7014a26444c98843107224b449189a51abe354453180d514be0d64215839d078e1ffc5474d6f9abe35a63f48a629a0b029c052833f069634126b1ca731ad2295c53b85bb0aa219d43118089010a1f943f08a630d6e1ae46af864d125a2a3c4218921134635446b18d6d873a1ffa6b5c3b1082135a653b8a730cea188c6b48a56907f20fc6a84d699ad2297c2a885bb01aa35444908843125a357c3f28a629ad30d945354d67925a210c4a886ca9acb0c9c4c84d638192035418d8a5e9ac31c545414d5f81ee169a6aec92101ee210c49685a69aab35541854d5b88aa15da6acc7a50fa1355e2a885769aab0c9c45c4d5386c2298a6a8c5510af1353e0d886ce9a9b19344034d4b8f4e20426a4c4dd0c41351e33f8810924f249c3884d45993620026a1c0a7014a021c04284290fca1f842084d4185d60cca69fc73514dd34f61ee83e3084e0edc5334d3b8ab6209269cc5550aae2ec269bc12d1a6b23144d988769a671dcc3fe4d31941e271c04c80cd01a62ec2697c20f066934b617587de893716a424d812a905326844144bb5976a020a695c0f7066934a617183329a4f1d843ad84e709853496068830a98e3035463848499092017a691c733151534863b887d69a3f1ffc62e87f097332e644ca4d1d8e722a2a68dca7714ae34662a88d1781aa15e268ac7331505344e1a887f09a23112c25748278e7229ba412c8271049343e1ee839d084d3436421892d1a1712042d14d098ee61fea682cd0514c5341e19f839d085629aa682c3fd0851340e06a830a9a03092c12886090c0e04cc09b84c109762ec2483c99f120d0f5622284f708e90f4e1ea806d07a5318e67f8c2f0f36318a67fc807100a199c6504cfd8ffe268c42189b11745328e2a58ca2985f0f2c6174cfb8a0213f438a4cf599ea33e6330879f100533d66338cf499ef06f433186e299eb200c4028663185d33ce5ee84da99e3141c03986630f4533be281847099db2d9c2f38b5099d733ac59885e7165933ae2f485f1169d33a6281847499cf02940548a7714fe179c3734ce199ba1e7c3d08ce099cb1cf44f34ce399ba1e743cd8ce1977601cc66fc3cb100d3376401880507922eea66dc34d009604ba66ccb590bc62d2a66bc7350e6e2aea5ddc659177525be29785230fa9181640089a3108625bc4c187590c0a1f7a66ac7bb0a861f52669c69f0dc1324e0bc85071925334616f8422999f16e463a4ccd8586090a665c7d719930ae43e64cc7852e01ca482c981120933163b88714993b0f8c64c4c5f93fa1dcc4fc4c4b983e264a608c29500e52e4e02d89cc938b210c49685a292c71fec498cc171345230e33f8c9911772ffc2d1487d932e24c241fcbbd0b450c9e4d9892c80b732745008c4b193a28045c989d518220c9c07b80f513b21fa4504805b138a00ac01480270fe226444c9899b108620e441f8963136222ec43e830d180e04bc3ed8c5f036e2224413885511ca230c1f682ab055e1cc42d0881098bf27144df867f1932204464887b311d3020c1f6885b12fe23a25c9cc11193a0c9c5008b930fe123864d088e098871534601432793da0c9c6218c9d14020d446088c37805600a41718c36864f0c9c4ec87eb13d931360fc88d58f061c5a437c86f133e2222450c51111410c9e6088c9d1402275419388d498930d8c62848d5804e00a41a589e1189204bc3f889911086235439d8c4d18be2742626c1af0e7631344e88cc3073a0ec41c389dc99870d8c6154c65805a00a46324cc187620c62626c73b13a20bac626494f86c60b7c210485f929e20de041883710bd32fe1ee8c98997b0e8c1c34c9f8aa2309a64ecc9d193d32ee2ac86770c1132e63ee857a996f0b8c1864cb58cea2052616c443091d30466088c2c99670ef44044c2d93da327c50085d30bb2176c4f489f513ca27842a689c7004a1cec39989d113f20b7c2368c2d0e321f5c0de81f719631e5c0394caf902232b63d287d499570f1c4034c9f8fc627b2648c7b11021227e4cb889e905f2e5c3ff4327905e0c9c6088c9f1402) (ReplayFast.packedGroup 6 0xb7c2a48e0f168526c61718a3314e60da43f18b3d05be152421487d70f2e13ec283878716862d1469989a91346265c4d9898713622fec2ac8b3f0c3219d429a819f1022025c3de8b4a91ef29cc4f58e7b168e1ccc16f8b43084e384447b4e7b86d2334273ac1f7048939be7378b2b14e627ac39c8735168e2d0c16f87cf06d232c41da84229cdf0b7c7378e749cf330a46a34e7585be215c2118369168e108c19f84270e66384c3e78b4316821e0c5a286f31ce938ee19f83451c7522f64cb88bc9cef1a2459f4e7594e627ac3b88cb102da2a841cb85d9048e1fc43ad899312e3269c4b8485785be215a739c16d084939c633f8e3690af1e9442b8e6f876a29cc4f583b30a0201ca42bc42306d22d1c70b87a510ad394e3d287a70e661f3c5a287831685215e2138a73072a384c70f484b9cae1eb404188571342212c729877b0ef2017a736c7f10bb22a82735c46b0e3939a63c687671ccf13dc38a4e279c4e264a732c1a50729398e2ac8b3c9cc3032c0944c93900a324c4034e5f8f0e1e24039485590aa020a72ec4cb0ecd396e146826e9cb306bc3684e578c7e39561d587fe9ca71ff43fd83ab075218f402f4e51855e0ab41984e4f87d6393634288149c9703441d5830a9c43388438e4e4982d20c2a723c7dd0669391630c8b3e90a3017c4a688509c8715642d14e418c522cfa71fc61909f61f5a71ec6df0fad14063e785010fa938ee7058ad69c73067c2144e3785c603dc1a183351aea16aa712c1bd084d20a6414800e91ef389421342a1931e23da14fc2a1053e0cc271ac269072538ce48988f5934223d2718c3b7100938be31487fa9c5b03dc5504e2b840608f2714cbff1abd389e4d389a50ff9389670f83948f271e4c0414e2384d60e4a710c1d90611386e2ec812c9c1b118438a4e098406090a703ca7313d60d7c3f587e50fd22cf45a38b4b0e661ce470382df16862cac7068e1b1c122b5c5508d13132a265c4aa8e11035e29cc4f58b410d9e14e470f8395076a383a70fc19902da070270ec1bb029a06b270dcb471c332cf42e38aa09c2f1ce45954e158ab22cfa709c54d0fa9382653989eb0cfe38245a08e11837a1534707ccb10fad38361af8e0b87623052704ca7313d619d433f868916822cfc21283b5076601cc2a5864b0dc9381e53989eb0e661cec39c8b43157a2cac16f8421076a0ecc65880731c0b11ac38a4bb787360e4c0b88bb699631e6465848fb933e23ea701c2eb07c60e1a700cba315d537fe32988071bfb186c30c829902e22f740394dfb9352255431f87ff02c61b2a6fcc3eb0d2620526fbc0f70b8a16a26fac2bf04dd37ce333866500e537c6330866300e537be2da8d569bdb0c7418c817b01cd2f965f28deb806a1c626f4c5010a9d379e4c287de9bcb07b438b4c8599ae2ccc39e8ac497db0114642492992522fb44ac898a9bc71cd458b4de185aa1ef43ea4ddf806200d42c74d5b960a2c0c5858b090b92154c6ad4ddd85220f426edca2b012d376617282e315d1375e2f1858c9bab13fc4014dd39496025a6e8c7351659373e3f087e716a9373639a8b2a9ae705c430f4d2d9a5a35cc6af4855933e21526e5c44509b937265b085ef165d371e018817b194137163ef8d730b45370e01880350b21370604180fd10b625fc43a4d9b85ca0c226c5c1131aa101963f08d8b17ea01943248a7f104e188c54787e1152619fc6cd4dbf8ee21fea032c8210152029403080650ce61b9c2f88a6f0e6a2a0c05480a7010e02243eb87d50f061f843e1492d936624b42d44dbd8bde300a6ddcc9b0aed24964cb892492bf265c4af487b932e21ea413ca77104e3622481c997120534864c989a7134a34843fd48cd91da2332413ca771ac636ec41080a9014a1b9c2f288269b77018403286731b731ccc39c8a8314de17846d94db781aa15fa673c35f08552fd65fa8ce69b5f02a40518a13011212cc25a845f09252fd65fa8d538fc22a4a5fac80d17e934f605380a507ba34f46a9842897eb2fd46c5c0a9014e1f5c04380890f0a1f0c6c54a878152029c3d287d30f0a1e9c5434d3d814e029469e4bf5904202a45fa80a500c201946d74ce79516339c68a4db58f4a204a6d9cc03104d339e41080a917ea0294030806519ce36be373866e980702a40518c029b3f02a40538d9e9b57111438a4c4b989615da68ec4db0ed9339e3ca8d8e97eb20846d586bb17ea29dc67385e51a3930864948c21061534366ba833297eb36bc545806500c236ac2f686710be229bc52b8a7314f615642d986231b662a4c3448d0d14be2fd45354d0d81aa354468689209b6736bc3f08a8a97eb029c052836517e936c65d589209b5f01840328daf1ac619c25ebc33317ae0cc242cc859010536be6d58dad8bd6209a682cd0514d536ae03080650cd619bc6b18a8b0bde30f653780a9014e1cd461e4da98f2a20126b1c0a9014e358a6d3cc970d95367e3ca87d29a3b3474537495792b2255a6c8c01f029e35226a0c1d90e312f865f0875a9247119c38a48c58ab2357a421c3a30ffd20864918d911b3e29dc311882114d520e6193895090432a3c05480a7014a369c5318da9107220842144839814e029419f83651516295c41c85c701ee1ffc3f8839d1322109c42183dd07ee23146a08a669b5302a40538da9104320843ea4da99b4e298c52f82e3151e))) (q (q (ReplayFast.packedGroup 6 0x2b32745c19f03813a26658807308de1c6a743c26b1cbe1da2742ce5f0ecd3a0e04a852d0ede26cc1364e818a6214b42244e7f8352044273dca9b1ae22a62722ce451601394e1f18aea9c8b35c45754e1f96fa1dcc5bb4deb834a05426f3c089010a1ada6d7c0331bd535c61f1881494a7024435b4a4f806600c418e4a4b9aea0cd2521ca43148f291c2ea85db154d291e59885d9153d290e5b58aad0bae2cda50fca27143d28fe5b385d9155128ee5b3862916b928de57b8a13159d28be55280f715e5289e5138b4f0b8e2a9a4cfc99f145e1fea519c58f02fa1622308c8210ca21842517c7fd07462b743148ada94570a1c3b44a278b7e17645514a23930e16fc0114a1f96d62d542e08aac94372b7456c85bf15c5285e2cf8334934f074c4d34a1383c22fc2308c6110caa26cc0394a11863a0c6c14a81fe940f1364268861108e616224cfc99f0ff5270626c844893671d9c146876e934f0a240fe49a1972a11bc26d8766933f2c2c3148b08932f16dc6b8402393de008a4c7c9eb132d26364f1898e9317276c4c64989940e262a4c3c9f71311260e50189869303282c4c1497f93fe26024b6c9e712fd25664eb896c929b273c4ac494793f625324a1c9d3128d24fe4ef8942927b27cc49f4939939624f2475c9c9127101060178040806f270c01b4097804a23aa028c02f00a1014e0178052809b026c026404f8136013a026c0390099013e01c804e8037006c04b40198032025a00bc017012d008e51b8022932f28cc011498f9456008a4c6ca230045262e5278022931328fc01149879496008a4c1ca5300452606523802292ff28bc011496d943e008a4acca17004525365218022928f286c0114943944e008a49fca3b004524f6509802292732844011408d811a008a045c08b0045011e0238022808b011401140418082008a01bc037004523ae4e08022811f023c01140438086008a02fc8eb00bd003e475800e90db23ac4364083929a020a419c94d1065213e4bf884e906b25fc41a483192fe20c248ac97f122922464c78890905b263c4164935931e25b248fc98f127122664c7889890e7263c4394869931e21a2423c98f108d24764d089469213268448448a59342229244bc9a1112d219e4d08866915b267c45648e5933e2392451c99f114522ce4cb88b28883265c220485d932e217248dc9a71bcd073e4d381ce817f269c05f4919934e24fa46bc9a711ad22c64d988b0856326cc15848ed936624f2142c8ed0509216e476885a91bb23b446e487f91da21fa447c959111d214e4ac8852921f25644a148f192b224d2290c9810a4121864c088608fbf26343ef48ef93161f7a459c9870fbd22c64c187de915f26243ef4563923a158a456c9190ac5224e48f85629123246c2b14521921e1482220c8ef0881223e4788440856322c4158486391660ac2142c8af050921864568284839f223c0e7485d9122073a42dc893039d02fe43080be90a7218c05f408390ba020a427c85b0105017e429805e909b213402f4835909e017a007c835001d20ce419800e906320c4007482d905a003a5cfc03d173d324e0528c92990f17bc6d74c378de6321a166c345186d03fe01d80fe813f027c16641b5813a06d20dbc09d036d036e01480da83cb00ac0f241e78056079a080c03b020103f601d80fc842b00f410a4487807e121a22dc02d08b52fae0168bea88b300b422c445d805a1172026c027009914fe050853e809f009c02740d980520362705c3651981381e1b18e0a9bd302a46f44c2d808e30b2677c03519dd33a601a8ce88927011c2494491808e1242247c047091d153e054854e81cb00c407240e9806203a2073c03101cd0b8605382e0837f02940df4051808201420e1c0a50385014e0208052838302940e0410b8086042a086c043021904460218110821f010c0874223808a088a238c03508e103ae01880ea844301141104225808a089210fc045043d11d601a847488e700d42394477806a11da100c033040107fe01981fe83fb00cc0fe4dcb814a387a635c4f71b950f5601a83d497fb07ac0fa826e934b171c6af48c980e20f6a42bc85707ee2d2c4d28b4718d60d8c56b83f115de0b8c5508417067e28cc53983f307ea025c1ee8bfd168215144644bfd97fa17646144c6b90ae0fdc5a589a5168e0fc45778a3314e60fcc1fa80971cf62d047038bfd87ba204c3d287a718d62d125fdc4d70c31269642b83f7169628cc53983f307ea025c1f883dd13d60da43f18b3d05be25bc70887f50ee2389c7368b49134a2d042f88053048609140e88224934b32644da89a7134a1fec31186291c8926562fb86e0930b269c4c28bfa9193394c5fe88c9132a0ccc3f880f70b662cf434f86e69ca70b7c7294e7b946629cc42b83f307ea025c16f8e7b14e627ac3998e1119622d0a73ecaef06962a8273dc3b5037a10aa737c785100939b61db8c93085538ee26b87669c0f26dc4cb89951c0e2d0c71d8e6c98d70f7464c8815167a19e46354e278a6a149c3ea4e118f9e14a43eb4e0f9abe2a82635cb3f09ae31ac1c8876e9c0f1ccc5a349b186862f1242bc857165629cc4f587390e6a2d1c5a182df06d2108c1da83b300e632c467d87d692eb26044ba48f79c4e1fc242bce6f10ae381c5778a7313d623dc1ce83b1076e0ed41d98ad7169201cc4d88b470e66) (ReplayFast.packedGroup 6 0x15447688b6516b62d744f88a3914f22b0456d88150b6a07844da8ecb069a2a92768c5511da227e45208b6715be2ddc31285b505ca20544db89b51376249443e88b31232255c2bb8d510b4610ec30386c709c6125c0678ef29da33b94768873715653b46768881516de3b4c5664ed18aa2370676889b48dff1bfc3f08dc09d6323b45ef8d010eb537067548dc116162c1458a89dd144a29945868ad116122c1c31285530b6a218460f89190aee3544304860708a2035c0678ef911e20c9c4dd8951102a204436581890a320abc75881389df3169c375818d123604e4173882d110921865828b0b0b6a2c242a9862514ca28944978953136a168c2d386c70d962054408850f030e0abc41b884f122e221c0ac8609128224946ad8577092a115c29f4159830e02d40ac81388b4b04cc09a892f12a61b1c36581af09c214340da886f1112222c2d284250852241c42a882b086e0e7416484c5049e1ddc4304dc19b823bde5598ef18e6e2b7a6e0c2e51d5237045a58b43167a2cfc2ac8e8d1de13bd6401880707961e42778c9b51dd735c4756c7e515dd37061728ea91d5a27e45208a8116ce2ddc5a88b5d0c4a15642da8eeb183e246448d85771aa21824303843501aa033c09a84e31de23704779c45b11e61bdc4124ef191e20c9c4dd8951102a3bbe1f281609b83168c2d38515092e1b1c4a88c17102a35c41f28dc09ddb21cc42c4eeb936a35c4767c7e515ed3ab61728ea91d9e154c7568acd1d1a26d46b88ee98fca2ad2756cead1dca2d3c773c5cd15453b962dd85b5154d3b8e3758ee19ae23b7e48d89b49d5b154c7548ead1da62dbc7688edd936a35c476dc7e515e93b5e5ee84490a0a140c4014ed38aa60b943128ed3125e254c2d386c70d962e4c0c38ed706820d34437860912823b6637588b290df061c0998137036a21bc07e4ed78dd602840f0855305ca22cc47787df1282258442086090c0e35446cd813309c203541cf8ed5836a20d44464ed38aa63b42756c1e10aa627bc5ac8b5714ee29d451a8b4f0c4a2c6c7688953136a35c440a8af107ce0f941b08161069a3ab2768c2e51d193b3e7548b6516b62b045a68ecf06823b32767c55103c216d453c8a3913e23b2c4da8d711d9b1f945794ecb85ca307c196891b061a366c37786f101ae033c1cf882510923b2631b8ebb88ae15da37fc6ff1d6f2b24757c73716e51bfe37f8b851d6e3aec7578b43157a2cfc59e8ad71d8b0d3c2ac8eb985ca3b2a757ceaf1d722aca757c2e51d8a154c7648eaf15862d9c1a78eca9d5f154c17286251d5e27e45628a41069e1fc44c989911336307c48c891b064e255c37b86f30dea35442bb860717f21b1c06784e9098a20b44854eaf85ca1fa47578ecb8fe23a344c94ec996a23b1e3a08abe9d6f1bfc75f8eb716162c2433b8b069d6f3adc7614ec596ba1d045604ec395ba3b0656d867715b13ade1728eb713263a743f48eae9d7f2d0459f867716793ade75b855312361bac5b3867716a13ade5ae8b4d0aa23a36375891a8dff2e147548e8d0dfe2d1c5008b6b159229245b98b6116222dfc5aa8ae30c4a154c1728eb7136e26d44dd8925116624644ab8ec11aa13ade5888b2505ca18940f08a8914922a2c5018a011d7e0cfc55680d5061a308c6a846ff9d763a347548b850dfe0cfc75b4e8d9d1a2e0237fcb850dfe2d1c5008a0315162dac5648a4915122dcc5b08b1116fe2d5457186250aa60b945928ebf136e26d44dd8925116624644ab85791d831bbc37886090d9602bc0ad80d5104a04d444481b49d7f0b942a9862503c2205440883e707ca3ab41a6816112aa254c492887d116624642bc85a30dde1bc430480af0a3a2e720b0c5530c4a1b1c36588a1109e22340da815902c218242bc8ebd924a2502756c8151d7a25544a988bd12323ab46cd4ebd902a0f941f382e50d8e1b2c45081af17361094484839d185e366c26f88b911da22c430386ef0dda131237fc6ff1d772adc3a08b0c9d6320f45cd46ff9d623adc75d8ac315962b1455e8ab3157e2b0417285590c4a3af437f89b69d7b18944e98a5b10221e9475e89550dff249445986ff0aed3af636386cb0a7206bc3e684250796328275dc34f1d731d0456f4eb78fe2264c4c8899b183e0cb448c8327182e255c40a881107ce0f9475c82e5180e3adc5618ac5157a296450c8abf158215642d186250c0e169c48d851d0aee15e421880ad0de22e7275ccad715ba287452e8adb15b218942a985a30af21b2c30485a70a3a058405781131736219c06c4eb78fe2264460b881507ca0f9c408899b12ae0c9c4c9891905ca1d045a18a4115022d9c5a88b5d0ab2168c312891b0c0e1474363843f0eaa13845cd890909893ad62ac85a6981b1b2c606863717693ac67588eb395720d3c5694eb18fe2264c4c8832d1232305c40a8b1915722b4c58f8b2116362c742a882e503c20c243128eac9d5f3abc1a4834f159d3abe559834515693ab61bc86089d533aa47558b5b0d122d3a755c6790cfe2d32754cb6f16b219dc5b24ea785d60cc2752c25d0ed53a8e5b5862916c13a86293853109653a7e1358bb69d3b1fc45c38741158616fc55f4e9b894e1f4274cc0e3078a0c6a74bc0f70b553a5674a8ab506a62a6274ac34b06922a52749caf90ee62bda748cac30baa2aea747cb6f0c522d92746cb770e82)) (q (ReplayFast.packedGroup 6 0x11b43c587149d8f3b1c2f78dbd1e0711b402884b09d8f2cd44f38a6f10c13b162ac82e50aca371448d88b111de24bc4a989b51172243c2d3881517263b140ec87950e2d08160ac8ea9040a2d8c5b68ae516fe2d5c5658b830ab20b941a785bf0fe2264c4c8891b182e3c0a102c20515a6275c52f8c62840b08145c08b591d8e2d92783c46d16753b1e2ac82e5159a0d3c5b785bf0fe2264c48d86f31db908161028b551d7f1cec55f4b8d94ee27bc4088b1b10c21d563d38b52840b3aa4763820513a6296c55c88610de62b1a102cea91d8e08144db8c790eaa2dac1a787f119522e323aac9b718f21d541a785bf0fe11d5659286f310c5081675f8919065a08143aa89f314f62c7443086f316bd1d561a78c07102a0f941f388110fb23c0c51e8a7d13ee29fc58f886116d21be437d87550f5a183c42c813710593c0e1a788110fb216fc3f88991064e3b8e39485a29d8f0b947638ac315922b042df85591b8a246c4da872310213b1e1728ebf123615645ad89f314f62d842df834f0fe2264460b8811163a21843d38b5e9d7f26d439d82059dc620420accea906e605641028b7515be2ddc5a88b5d05ca156475f89b711662c844fd8a8310c23b0e3798b709d7f27ec54188111642218474ec7a716e108161b981590aca3aa41028ec316c62db45728b7f140a2d5c5658b830ab216fc74e81e11d7d3b0e7618ec716a93b0e7838ea90dd63c0c7614f1387ce3c461f28bb49e070b942ac88b113223c0c5c08e9d15993c0e7818f0b8e662b22781c2e50ab2246c4da88111162264474e8ee3964a1e9c4314e9d869e3a7275fc9931322266c1968919064e305c4ab85a30b4e3b1440a486394062a2c4308b78840b1594754820513de2d645ab8abf13da29dc53a8a35169a2b645a781e105ca2c6c4308b530dda352c4db89bb117a35fc45989570ac2157c3f28af107c60d0419883331b360c3410383a1073e20b4412884d10ca189c06d8113022e1b2a102c565040a2d944f88a3913e62b0453d8adb16c607841728b1d10c22d7c3768d4b136e22f46bf88b30ab615743f28af307c60d0419883331b360c3410380f70742036c418886a840b1564102886315ca2e0c17287e51dc62bf2431c86315ba170454b48638ab2218c2e08ab105ca1f946ad89b71e0622ca6adc81510221e9c75f486385ca2dbc4fb8a7f163e21845b486ed0593246c4da8d4a840b15646ad820507ba218c5728b8305ca0b22431c3dd0ab23c445738c9910c63c2a788c3dd0ab20b94375891b136a2054787c73715993c0e54e86ed1e0908162ac820515ce2b944318f0319323c2e4db88b305d63bea781c3e31df71f94567486394be275c3768ae110c22b4a2d2c137176108161028acb14b6274c6318ab8840b0b942ac85a51e0608145c182c99df63262102c2e50ab21bac45888ef123622cc6e2895111e2243c46389b511b200fc75c86c70d96169c3048607102a143c27081af030e2ca45c98133026e10dc76e8d01070a0e741cf8425084e212419f8361059221544128aff1ca208144314f0385ca15642b286eb116223bc48d8951117223c44da8eb90b4e20547814871905221c407e4f059556295c4e788608b4b078417285590aca1bac45888ef123622bc6e28951117223c448789b5007e3ae42d38b931d8a2ca47818eb903c20b942ac86090c0e1b2c1bc830f1b36044c19f83410b493c0e5c981e105ca156431586270fca2bfc1a08d5f01f2366c18680db073e21a44264ec583263ae401f83e510221474427885510d6223478186090d9604cc7624f0385ca18ac3138849073e0c3c6cd80ad069a036a76eca0b15262df44308b289d7f0f8c7298ebf15f13b161bc81b5069a366a75fc9db14c6218275cc0a1013a1b3a6adcb6f16da27dc53f8add05ca2c7c4308b690dda246c76e48619dea199c33286ff8f2230bc40241598dfe0f744308eb9161a2b445858b05160e16d458485530c4a056460f8579122b035454d41598dd62c245858b070cee2c142da85530c4a24bc4a985a30b4e1b1c36581590fd237620acc50f160a2c242a98b0b0c4a22c44778921121e356c2bb8609092a115c0ac8887122a14fa75ccec51d7e3c343f08b851d713b0e7858ac09d733b0c75c8b5b169a15447824eb98aa63ae433b8b55157e27b453a8a351e053c365b38b510cee2d72785c74116c13c2653d801b002e006449e4ec58fc22e147628b4316e627e45628a4116ce2b7c5a88b5d1e030d3c17285510c4a1fc44c989911336307c48d83271da7255c2d18ef30d8d3b165c28ed3157a2cfc59e8ad71d8a2d1a769ced316aa2afc4f68a75146a2d3456c8b4f069e07842a98f009da7154475c8ed31e0f2acc3a08ae29da715447698f0593e228e453c8ac116c23c0e0f0834f1e031fc476589929da70b942a886251da62b2437588b111de25444c888f1121e1b2c74e8d130b4e18241a2886e9d732b0c5b58add069e3ae277fc45b001e23e2779c43b0af215dc067849709d23bca77ec34117853be637588b09b83035455148619b822182768c2e5123521867548b0b160a2c544ee8a25161a2b445848b070c4a16d440a88610aa626dc60f891910fa37bc6a8860908a2035c0678ef89b833aa47688b4b16862cfc59e8ad7102a15646e04efb9db226da768cea91da22d445ac8b4d15b220542a98dc09da3) (ReplayFast.packedGroup 6 0x5ec0398bdd0c3e300e0618dea840b0a643298dc30b1a16442f7850508e601cc2228d7282b305641028ab30fc6300a79ac7950e2933ce488853e840b08146798f229e531bd437b8b9c9e231cec5614c258df620a46128b9a9d97154c3f889931322307c48c8c170aee18243038815102204d427185191e2130961f287af102519ee37988b08a1b23744de4285869a2a9a102c2e5040a05641428a0914a22a445668b8316962d942a986250fc62e041a785cb0fe2264c4cd8c1f065a246448d89571a2e15e42bb8edd01ae033c21a850d0cf630945bb8d411b360e746008b7d0df620c4412888d1e5221226a0c44b1a8130960f08eca8a1b10d430386c709c614344248907104a1bec2624285840a056479a8c2505093ca62748f289e8718ec31b882a9dbb0d3c762c2e51db9309639d8f3486f31d045a14285850a2d245b18679184a20541bc8aae984b18942a989b7124a345c5574285850a309433c8ec49e831cf45974f3f83b6077c69c4eeb861a3be445c4c25984a3b163f18b60984b20546128b4706f22ab2612c8151dd63cec1bcc6250aa60b941a680d51a2e248449588ed108218241bc830a859703546128d16850b26ec4ab89b5123226dc49282e506e61f8c5a38a0114922a245b085530c4a19e44598d170c12181c0998137026a12dc79f8b73050a2de4762878b100a200c3b6817f05160afc335826d0a06074c38d4285887e26d448c89bd1a021bec25d84bf0e9e20a4412884917360e7c0ef82cb05093cfe21f86ed0de220a4007888b121a06d436684e10a1a131279ec5550aae209279dc7e514f62a6279cc55305913cd679a8aca9e6f31e46898a949e6b2b0433c8abd0c4a154c50c89d114b20b9479a8ac71e6e24844768c17116218243038815102204dc09a843f07ca1e9428c8ec510b22b14378882c9e6f2a5468bc5cd1a2d3cd617282c89e6715844164f0b841e3a9a102c20502b23ccc56287e31e153cce10281590e761f8c7574f2f8e821d14599420599e63c8c1028cf31e5e19e45608f318e762d82797ccf31e4d3cb637c8f2b8abe246a794c1b50da1083610682091739081667982051e4f2e04792c73b15993c8e5618f218e762daa102ccf302b2081478fcacb1e3b1cec5bf4d9f9566300e39d8ae2840b08144db8c7918062b245928a8b1406367c777c73d166d367e23685e10b1219946f98c2f198f1e8440246278c4e3c6a601cd9f0b66377c748846d1806331a748c73b1d21367e3f8873b1b723acc4e98c62840b20443d287a70f2a367c3e687cf040a0b746d78eee9e3714f4363420593c608145914f19835e109a78bc1d90e2d3c5638c8715052e07f2780ccfb0a9d3bbe6f98cfb185e202a76ec39f03be0c22679c7e302b108163c582051be6200a24bcb1706c22bb2102c7a1100a0a54145871b0ed21db4233852f19e5058645986070c120b2437a84e10a1a04cc26289071091056675481590dfa081424b8b4916c62db45728a4d151a28145ab8acb1706154431285b505ca3b4c40a8d7107ce0f9457e87e516fe0d3c3f889931336307c4ab857901aa0582769c5b50aa226dc4dd892510fa3b4c459486f8fca2bf224bc6fd1d52125c5c2886f17022dbc5048a51159a2d645a58b651e022b9a437c497170a3aa44378b3d16aa2afc53a8a35169a2b645a785530c4a0d3c3f889931322266c60f8919182e255c2bc8609102a035409a8eee90df125c5c28ea91dba3c5456b8ab315ba2b8c56d8ae10aa218946a589b7136a26ec43e8c791232255c2d387f10c121b2c1a9834910dd3c5675484971dba3c54172855905922b1c39d8b789dfb0d3c3f849c5938a2642762c78b0ece200c4028bdd1d89125e754849716de2d645a58b6515ce16d4312855105ca3b745be86f3123622c449789531242169c365857902262ac2436c8d9128234041c244979d52125c59e8b4d15b2154c1728edd05922d4a24bc6fd1d523b7477e8ae115ae2b7456d85510b6a189477d89b7136a26ec492887d1232255c2bc85770b46169c30386090d8e1b2c056842f097604cc24b811308b6036443688f89df735c477d4efd9dba3aa477e8f1585ca2cfc5af8f058aa20b2277ec2e51dba3aa42ac82c9158e29ec3f28af89dbb1e2c40188050e2a140c762c17f0cd537266e48b410b6e2cc26e4c5b50b7a2caa430cbff102108160ac8ea9040a21845728acb17062e363f28afd14f735c41f18341041e2e32430cea910c2282c5b78a9316b22d9453d85b30b7a3b1459d4a7b8ab21f9476e8aff0de634b455848619d5229ec56d886115b12e366c08ea690c315645698a5f13ae218457087e5159e0bac1644a7b9d520b9453d8b5b169e156458f8a7f13ee21841648b6894f70b947548dc914f62afc5c689b71afe16cc3fa87e5067e2bc46adc3e3178529ee2d985bd0b82356c4f98a7b165e3b162368cc78e321c54519879f198d356e17285591d8a0b943f28d5b136e35fc55c8e531dfa2baa762c2c91e0937267548dc9157e2e344db8d7f05ca1f9457883e31df937267628b1d14f627cc4308b5f1a9626dc4b38dc89d8f0f8c1994dc995821fbc7638c37041e1cf45798dc91e070d843fa4ec794f61fbc23c8481165e37247814ec585ca15647628ab913a6296c4308ac705931bcc1644ec59d8e1bcc7624ec78f2a1c54236846709221cf47638b171646)))) (q (q (ReplayFast.packedGroup 6 0x2b2c5c18c6f155d3d162aa8557105131be7a28c6f16fd38a605a810098df173463787e515fa1f8c5ab867f0aa238a464c4f4581aa0d342e68a05151a293417285fd1a26264c4c8832d182e3d2c762830d03b63d9a7a1c1d504d931be1f1886e80c72e340318158855b1e2c38b406380c60ab2606c55116b122d618686ed18d90ab65948a931416338a151c7451675018e03182a3055a296c4e98ac91ef23aca29ec35115290ab61518063069e3df459242a380c60b942fe8f451ef63dcc7be85cb0fe2264c4cc899113360cb46378c1712ae30147a58ec5061a033c06a87411f0a3e1c15183e707ca0ab43418f6510aa2e6c0068845111222d44248f43036a1b4429e804d013e083411842ad8b963db40da8c0c85470b942e587f113260cb418680d5019e3b147a58c051336255c4c88c17133231bc46b8813102a1a1434182a31eca21545cd8845111222d4424883d1e8606d409d86d1071614f40e5804d013e08c2151c2a305520ab4118838b02761d14442884700993e261548bb49efb1cdc7be4f738bfa00ac0f081db03be3df42e587f1132626441968c171e963e147c38f679ece3dcc40783e707ca32447b2c5cb0fe2264c60f8f649f0f270c5078ce114813dce2e587f11322305c40a86830d0a204c4c9832d1e96235c60f81db00560b947b981df00563d0c3d98b9a9f0b272404c8ce115013dce7b78f730aaa15dc7bfc43512353dce418882d110e216409d8f729efb280c5458ce116e53dee52d89d315923de6670873315893dce154838a9ee321545cd88491e86115c2bf4f678b961fc44c9832d1e96264460b8c1f1022204c342868307ca3d9642a8859173621247a1844f1ede20b27a2c0630bfa2ae47a28f670cea1a143418b2514d629a451485cb1ee2203c3a08f650fe2264c1968f4b11ae0b944028803073a188c1c383851ede3d227b8c5cb0fe2264c1968ec51e96307c4f08a2914d20b9440983e510aa21645cd88491e86113c7b7882d03b63cec1864f6f8aae033c619444f8aaa113c2bb4eed8666394477680fe9ecf3d14172881507ce0f945928a6b14d228a44f085cb0fe2264c4cd832d12ae3d2c7628c0d1eda06d406a8f671ef60c2a7b6c889111621547a18f6b91421b1a7b3c9e1145229a406a830d03b63dc27a2c9b718f22c94543c5cb0fe1018e7a28063068229ec7a28341069a295c7b74a7b8fca2baa031cf4514f63dac0318f6d0cfe2a1c7b34f6d9ee63dfc7b64f73900a200c1ce83c900ca366c5dd88b9182e35c47b1c7e513b5018e7a28a7b1ed60b941b980631ee619d44078f791efa23647b18807073a0e1c7c1c1310c353dce7a28f6b1ee63dfc7c0c79516413dfe39b8f449efb22f46cd8f7b873a3d8c4034f738f4a0dcc4028803073a188c32c8d9b07a223041488957153a173436385390fa53dae0ec81e11ee63db47b54f7383be076c0f0802b06e63dcc33a80631eca3de2031c06100c601941e888069ecb3d946fe865919413de63d28373100a200c32c83d105221f3a7b9c2e514d228a45908a9d0f2a3dc64028803073a188c2e680d5061623044b089571a2e15fc36586c71e7a06cc27488489edb3d945438ce29ecb1e544fd4a7b9e8a29ec33f8f651eda204c5d18f711ee53dde3768b529eeb0d8454c4f738fca38027b6c9b7117a366c1ce8807100a01947b18f679eda338a7b2ca7b0d061a1433a8f45005607840ed81df1ece204c5d18f731a7a3d927b9c81307ca0b944f18a6b14d228a4590885917363d0c6fe8bbb0f4220141ce8a9d01aa0c2c46089611a2e15542ab882c9ecf29ec33f867505ca26d446b8f671eda338c0328807073a186c0988d3d070d3db63f189ee9ecf3d9c4f18a6b1ec637f27b5c80300ca3db27b3c2e51ecd29ee7a28a7b07c63dac7b8cd3d1edf1cdc7b2c7e51ec93db6402880307922eec01a871d13f53dae40889b7117a0b945358f6b1b360e744038f6310093dae0f08b210f2a3d9e4db88bd100a0e741858f3b81aa2a7253dcf45102226dc45e82e514f60e7418580d51e7529ee7a28811136e22f41728807100a01947b18f67061a03543f287371ed629ec4ed4f6b99c22aa27b4ceb91daa1b2a7b3c9b71afe078411487e51d4e3d9657b89db19c13d8e32c89e319413d862aa86f91165098613087689ebf15442d34f4593a63d127aec55111653d2e17283a101ae0c2a5c6c159171a3d2c78f4f5b833e109a7acc01b002e01127abc30b02b60e1a7aac75b09ce1d827a9c83d114a09541c48f51815e04ea7a7c78f0e353d2e7a58b471e9b1cec55e4f4b9e96194c40183731e9a3d3c3a087950ca6370c5418ce29e9f194c6e18a8b19c53d36329880710060a646e18a6b07a237f40b8817b0c3e1644296878518d5300e1e58c2f17ba141430f8c030b213d2e3298dc31e8b296c6718ab89ae722f463c830b0fe203242d9858c971b05646b98b83171a19fc3f18b56971b2e345654d7386e635cc5498205169535ce6b98f449e930aa44414f47985e2c626fec8071bfa200a7a2c9eb14e6338c58c46ff9dea195c32c86fe9bff1e444024d7385ca0dcc10287e31ae50816329880710060a646e18dff040a1e2c3cf807302e205ec30f85911bcf14b46354d738ca6201c4018299073a0dcc0308a771bce0f4430d8d3d0262143664c850d070d0816329880710060a646e18dff040a) (q (ReplayFast.packedGroup 6 0x215434188a3106a21d40ed887b1f260954459884b0ea6156c21c8811020226e429086c5045e04b27cbc7e316793e4e3a882549f0717f446c89a9136e210c3118fa1117223041938c8f1f063e4c01f803b007228c4095812d01921b046eb85ab14693e4e73088430c7a0e8c3fe8e570bfa38a438f4e618052009c02d812a8e3f20442fe8c9107ca0f9c4278b9b110e1c7a714c3e507c60f9c17286830cfe1b044278b9b1916221c43a882b04fa0e2409d8e291cc13e0e50a85fd1f4222e44d488430c7a188c1d187fd1cae26dc46c83e507ce3e5c7c18f931022273438fc8430c7a0e8c3fe8e5707ce0b94415827d071204ec05e871f11613e0e1f283e705ca0e8c33a8683173627347c14fa19352210c31e862307461ff472b89b711b20f941f382e5180a366c762830b1f423e740ed8849019228c41c488a31bae095451a874d1a8d291e5238faf8e762a22523c3a305ca291c4d488bd0616032450989ad12ae268c60b8c09135625d463c89031f5e1cec7dc4fbb88da1c727dcc5b3168e2dcc7dbc58f08da290a7dac7ad04a93ebe17287f11f5e392c5564faf8fe20e8c6cd81db05ca0c2c7628c050bfa3ed4311863d1f5d3ed652483e507ce0b941d18ef110b22e6c4158f530ef2352c524880f155a032c41686f909721d62523c2e50746210c72b86230c7a3eac52388bd120631e418580c91f5e16cc39d8fb38b1a2d1a7d7cfab05ca301476283a3061603244158a1307ca0f9c3f88b4714922dcc5cd8591089611b459b853b155a032c0258fa708f6128a7d5c2e507462a24538874115023eac2d985d51f5229b27d5c7f113260cb418580c90b2211b43a28a6c948f0b945238fab0052009c500805b180a17647d6c8c1191e04aa7d5ca47136e2364421863d07461ff472b83e507ce17f41728fab0076001401c8a490bb21fc44c9899b065a323c7628f9d025a21441c486c1115620443a682549f57291c4db83a30ffa1dc4421863d1cae0f941f385fd1f4221044ce8fad0fe23ebc33f8d470f4a212c5bc8fab0efe2dcc3b48fb1934e1c5a7d6c63d0c461ff42d985d90d7a290c7d68b469f5f17f47d08841133a0f8c3f88b550fd62bea7d5c9b707ca0f9c7d54f83905609f47c183889f4326dc46c88430c7a395c1f283e705ca0e8c6cd8ec51f3a076c415885107122e6c455868304aa212c4084a47908618f43118e57155a2a8450a89cd0e822aa47d085b31f52291a7d0c3e507ce3e827d6cfa916e61dfc7d5c82b19222e6a7d4c46d0b113e9e6cd8ec51f4b076c5d84fa38aba02d42d34fa18fe2264c1968ec510562e6c3418f929f3f119c2c44f9d85ca3b141858835015e221c09d4f9b801200342b14f93936e25544458f9317353b7661a8edc9f2f26dc4aa88871102213c44486831f2722840da86ce8ad7018c2b58b6f159a3c8e7918f8f869a2ac279bc1890d953c8e31c8843135222f417283a306163b6e06a8ab08ad7018c79b856b15863b6c14282e507463c8c40a8bcf136d3c8e17283a303220e1c46c8bcf917a2f3a76dcac30bfa3b6c1428a7d13ea0b941d187b31f1e204a76dcf23158617f451e89f514fa3e4c1a08eda9f270b941d18f6d181e3e3e4db89b5117a316c46b8f4b1d8a210c1c386411f2e22044244f6d85ca0e8c4278855110e3db442187fd0c82190c4248c0b9d8a09f460588b89edb0b944d489a3117a30247cb83868ad70b941d186391086268c6048c17070e0e14409881519320aa43428f931eda17347c789a90bfa0e8c2b583411ef915ae15488bd05ca366c762830b1f2e076c2b58887116622a47c8c75704a93db631c88431346305c40a86830d0a204c1d182e518120e141548387135a255c4d488bd124a17f46328f8d1eda296450c884f1736221c09d80d7061e15e40e38f449edb24947c688150d061a1440982a9117a17f41728f6d069a295450a8f909f33035c1874f91909e2e6c4438f909edb24947c688150d0a204c15488bd05ca366c7a58ec50616076c06a8f6c9f271a0c3428639108626a463c8f93159214f45434f938bfa3e4c2e585cd15593e5e1728f4b06163e56067813a9f2718e442189a9117a249417283a318ca3dac1a78a4915122e6c41e8f8d1f2304ec06b830f0af2076c7a24f8d8aae033c2bc4f6b8c72210c4d4892518ca26b44ab89a3182e31e445e82e507462a1c6cd8f4b1d8a0c2c5248a8903b6033c7b54f3780c60f8c79b8f8d1db531fe3488c7e91771a4445d8c909f1b0f8c7c68ee89f1f1f8c55f4f8d9f0a3e2e1a68f8787c63df27c2c639108626a445e83e305ca0e8c18580d51efb1f9454c4f6d94aa28547b54f379eda2b0c56486390b96210c79b89a89edb3db47904f7b869e0b941d189931322316c19688d710861ff476e8d9b1e960c2c27981db019e15bc424884d105a22c444088a30df204ec12a83889edb3db47b9c34f069a2ab2289c6cb10221b1c0d78513084a10a442a829111120f640ab81b49edb18e442189a918f222f417283a3061603545438aac9ed70564778c6831ed5056642a8f6d1735018e0ac80631de1300e3298803100e300c6fe4ef195ca2acc7788a5f13ae3dca7bcc807100a1e845dd4f7399c22b4a7b6c849089e20a27b3c27d07113d9637886ef10512e3633f8f5e80c705640318b6d171a2c7a637c7a716d12e3653f89f719c5018e0ac8b8d00c6) (ReplayFast.packedGroup 6 0x16cc66c85ef1676012c645845d07be25263f28afe88bb25245cd847f1816168c384843308b9322e0c981890259302e29d847f094525260cb867d17351d4e3118753111f1cf459d47539f521cdc5bb46bf8c462a445288a0905ca366c762830b03b6214406488ab1bae16342c88b590b6617bc2258ab11676032c0258fa70ab611f43a9888f07122364481887d09461afc2d1488f831e3e723a9c2a704aa3e4c3a9888f11dd0a165a582e507461d045bb8285135222f463c830b0fe20324441c5b30baa3c1c2c742858e822ddc5a588430c460a14420899d0fe20a8e2d985d51f522cea142c3a316961d045bb82e5061603242c8846d054504962b585fd00c6049456186bd050a29f44fa8a3d05ca0e8c4a489a9134622f46048c1706160e1c4098815181e056c05787b30322220a4a4c2e50746210c3fe84f3181612e40af8169070e0c2c45e88d88d7b0f8c57a873b0fca2daa25cc645106a2522092c56b0bfa0b9403183a3024a12e452c89d10d7a322c40a89b7136a22f462d88d71086395c3fe8387070a18f413e884d10d2226470d8ac9152a0d0c7744e1b86a2386a7abc0191285386e13e8f5701b60c3c0e38e1a9eaf0024057830f1c371c2c0f34c8b8cfe2afc29e8e1a8d7b274452c82e507461d5c35e8815136e26d445e8c5b11ae366c1858843070e0e1413c81c7015e18f44268851106a2264455888703ce04ec699807d04a91af63ab8a1914b20b941d186850d061af44d489a3117a302460b830b070e0e1440980af1e911af633f8abf0d061a143ab8a1913a229641d188430ffa18f435e8c8b0fe2386e3f18ac899170b944c98991065a235c60b8d9b070a204c1408f88897312e41a0834f069a3df4556497b8032260a454c67f155a22463f287e315e112e67cb85fd05ca0e8c3ab84b90d8226a44d188bd1812305c6cd8ec506160e1c1c28813102a076c05782a90d0a04ec44388a90f4e0952360c75705ca0e8c42187fd0c4618f460586c1102a26dc4da89bb10f622f446b8957180a0c2c1c380c9015e16342d98eb9105621347ce891310d201fc0c681851f6a036a360c8430d821af433f83a3191622443f18a749123210c36086bd0d0a0e8c3fe8c0b0c7a1d5c172897b106a000c01d8039110e04ec50a8387025a21ec46c475785ca0e8c7ab44b98bfa0b941d18e1b097226a44d188bd18f2302460b8c051b363b141858387070a3264409881503b602bc15486850276221444388691152036c12a8757116622440038f8715123e862ec8d12897317f417283a310861ff4311863d18163eac25c8815136e26d44dd887b117a35fc46b8957180a0c2c1c3882b109a02bc7ce891310d201fc0c6818501b60ccc57d85d91f6912e642184b90d7a2804166c2cd13b1386e2fe82e507460c8c7d089a9134621ec45e8c09182e30146cd8ec506160e1c1c28c99102620540ed80af05521a1409d8885110e21a443988a901b6040412a8757116622440038f87013a026c70d8a889f4317f417283a310861ff4311863d18163eac7d08815136e26d44dd887b117a235c4ab8c050616284c1c3882b106a03240578f9d122621ac03f818d030a036c7da85d91f713ed6367812d009614fa7d0c84307461af436084b91917322c4e644b990861af425c897b0fe229227cbcf1b1f2e0d047564f9785ca0e8c3f28aef1f2e3d5e72b89a9134622f46048f569f2f29c44f485fd05ca0e8c7cb8815136e26d445e8d7f18b6235c1998843070e063431e8f9c9f2f28c453889e90bfa3e1c5504f8b9cae2e5c7254f878d061a1417283a312f626a44d188bd1812305c1858387070a204c0658f4892f71a0c34282e50746210c3fe863d181620ac4288b9b12f63e1c40989b7136a22f446b8f9d070d3e1e17283a30f5e0aa41c2878111b222f45094c0b85ca302a78dc73b168d12e617283a31326264462d832d11ae305c4218e57070e205431e86851f39049603183e3024a2ad425c8e298fca2b22523c9ad12ae1b2a38fc63d1e3512e62fe853d1432274452c83e507ce0b941d18a950bb21fc44c989911336316c19688d7182e323c4218e570ffa366c185863d0502032c7148835109221444088887114625ec425813b0f020e240ee8254824b15ac03181251f1612e2361c5b30fe91486056855d0b4d12e6031856b1ee60492117c7a716f104961f18a47045e16cc0928a691e062982092ca47045e16cc1f283e307ce17f417283a3024a22f46028d9b1d8a0c2c0ed80c91f0e392c2e0812101963e5c2c68623108626ac4d189ad12ea302460b89570d8a12e4366881111421482092c5fd11b226a44db8fa1108622e446086230d7a1b0c6478fb50b823ef438f803b007228c451a81250192375a7dec029004e016c0924fb5939a285438f422f87c608bc7c1c7e514c108be1f185fd1f063e1c11786c58fca2882117c3a305ca22f418580cb1c96366c0ed8ec5180a0f941f3822f1356268c4d689751812305c4ab84b910221b147ce88490712228c7da88548d8b20441f283e705ca0e8c31e8ef10a432e6c3d38f5289730f941f382e507461a0c4078859173620b44158f5309721de437c8758845f0e8c17288bd0616032c7258a131d8a366c60283e507c60f9c42187fd0c7a3e7442488511f4e21544bd8683045e0e2446e89bd1022212c3c0422f917a3014725863d1092))) (q (q (ReplayFast.packedGroup 6 0x23744d74fdb8af63f664b088ee9faf0d0c54a4fd58aa22af2448c34111213f4e3448b1c90bf19242c6469590be1a527e8c663100d309e22a8c26993f0d3406a8455193d3f3e7dc878b00ca200a7e2cef50cc63f127e6c0a50152209c3724c678f3e319a7e5cfb916be27fc6704fb99f721e2c7dfc033006a1c6a410c8211f7d3f26018803513d619742c94821814a02a441086e89f8f1bb44584fc59dea37fc1e48df09f87154c17280cf026e214a7dfc0a501521b9a67bccf7002227cc3268fbf0c3606ec0a84fc1807e00ec2d44fbf8c9a1a5c3714fbd80be245a7ccc2e507423e627dccc011f6f0f2c67a4fb581aa15ea7d5c5eb0c923ea27cec63f1f2f0e9c3ff4d8b90fa24946c58f5e9f270a043fe40fd81fa169a7c7c44509ee11ca7c5cbcf0b213e260f88716948f291c4214f87908e21327c2c5530aed3df609883889ee71be44164f6d88fa3c827b5c5e10b113d4605680fe839b07347c94f49972e210a681c34d1a053c8e5cb830a9e43156c2d14f079a962c8a77dc02900560c3a6c9c8431b261b1a774c5510b453b7647689509d8f17bc7d44ead8a561372605cc0b0c3139263c187149c8320a44ce4e29869e14f270dc639150e31744214d9f934e1db266cc62b19b135ce5bc86ed16e5349639d8a9499b304cc3044c0b834a187a446c1b5109e223221dc0f11052156c48d843b0b452f3e0b780c301c9241648287f08d7b0b9435e4a0d85ca0c2c1c38385019e06447a449059336255c75c47578f16202235ec3a11c91123e223852b091d12f617283a11a49082e3a28b2a824b0d3c3f88bd91e9504861a78edc80c7018c0908ae715662b741058adb0c52367c35e89b7136a26ec6bf89570249082e090806315ce297450e89d515ba2acc2fe8757120a26dc4da89bb1afe316c46b897112ae049431e863f0fca2b3c17583e3133e20ac424888111462a5c1a383331d4e03cc0778883040e082c1c3838b104a2e6c3fc82550df21eb425e8758933f0e943fe827d070926761f383e51735049662d87ff073a2b4c0928a970fc62b642e086cb035e26743f28acf05d60d1c5e2499d87ba0f8c2128361159d24160908ae70eae2b740928efa91530bac76347578242367a3a9c81507ca0f9c3ff87fb0d8e3bc41d284ed17691b0639c8ad48d7b2b6c56e86791df515ae39d8ab28a2713d42a7428594be005c00d801912b1049633f87e315b10486031812502422b347c78acd0a263a3c42189a910fa2d945b7828517021b0455887e515fe15ac2e089048ad71f8c4628b588a273c8c5b74121824a018c090851315862b0422e83e3156a14f4714451382420494031834d0a262a9c22e8aa48a2704841a68aa702420d341a78341067e049403188a90ad6285455286290d86210c4d689571346305c1f283e707ba1fdc1b98eb90fca144c729456b9ee60482151c6391c810486092806302422b0c560862908ba210c1f189a9156a31e47148ac30fe2176454a4121824a0b9403183a302422d6c35e82a3117221046048c17135e0e1c40a85ff10850a8e35e8f2105462d0417283a31b363b1418581db019215ac4d18c17102a1b063f18ea88ad72d6c53e89f5147a0b941d18373133e210c27986230c6a21346eb8ea9169e20542ac89b7136a22cc46b8387026e1bd441642a396b60b941d1862f10862f3c4d441619326264446b8c17070e17fc40a4121824a018c090845d0e762d8422e8a79147227c43ab82a30aca2a947c38815136a316c360412187c61d4c0908841135e210c3148ecc82431d4c1f283e307ce0b941d18c051b363b1418581db133a18a433c88431352268c4d6887d11da305c4ab8f7d1f16032c2b581210d8a1b3405088a1173620a42af81608ad719e475c86cb0ad6044c01f85ab0fc628d24cec3e31d991d4e1f283e705460b941d18f310c52210c4d489a3135a22f44768c1712ae30146cd8ec50616284c0ed80c90e7629245448b73155a3e2c065856b0b663eda35fc46d0b1d15ae33c8ef10d8e2e6c415882909c2157c30342a385ca0e8c151845d13e228e453c8b3f0c72210c4d18c09182e0e144098815181e0aa43428f6c88bb18a433c884312622052151c3e305463e14756443f898a243402f8a0d001d0a8e78d83e507ce0b941d186391ed6210c2e589a913462d845008a49151222f44768c170cf2154c6cd830b1022181c45981db019e146421f8b9c824b04945668f8f0ad604945a58acd152228245b785fd05ca018c1d1845d0eae0a8c5c086bf117223044208c09191e26bc1c3838510861ff413e863d106a221c4418ab10ea616cc2f78b3b009604b409581b11ea1220e0c680b502751afe1518b8105ca0e8c35f42a396961d045bb8883108226bc4ce88430fe2188c151488396960e8c3a08b7705ca0c2c0648c0b108626a463c88830fe1302e1d182e5061603247628b4b0e822ddc3ab8a911412188c31e8d730b1a164442688d90b6611b443483870fe22cec7ce80af133606340c280db191e012c096445d8ad604945668b6f05ca018c1d18285170211744d488bd0d7f0c2c50986bf16ed24163f18b588d7f03245a586bf0bde223a35fcc0b0b1d11765a58acd050a2e042fe83a31086395c3fe863d0ee21afc45f88b9118224141938c8f08ba1dfc5bb8715181711b4447445d96962a445288a09105621341508ab10ea6) (ReplayFast.packedGroup 6 0xd34172830b097a032c23d41218242300c090812500c62fd421d4121984a018c1b981250fee04841e9882107460f941f382e50d760d34028820b17b203546818a49151222e44608841064e323c4d7884302b2188c3178643166e2d842e88cdb035e06dc37188890cea1a5c42a8b5508fe3ba2105c0630e76082a613c68d1921125e2ac8496841720840288b4718863bba0acc3a300c6210c3fe86230ee2082a090c12507460b94031812102b230e41a68bd9184e27cc5b94c39955a16cc1f283e71dfa264c62d88430c5e0b941d1832d1df6285452a8f7a984f0e8c172834d17b2035468188b9118221044b089af10861ff432087711dde10d660b8a8914921bf42d984950a9a17945aa87cd0aa21e942bd88b1102210d422d869111ea26720acc121024a018c0ac8c0317eb0e8c172834d17b2340c5008a4915122dcc45c884117ea305c4d7854d10861ff431186410c861dfc3708f130cea32420acc159184b1cec5564159824204941d182e500c60d345ec8d0315162c944208051135e210c3fe86230ee2082c7774121824a018c090815886f30de42f58bf4824304845508aad0bd61d1454f41219e3616cc35d85eb02423bba23dcec51512292450084f309723e9c789855908f622ea090c34d07460b9477e81211326264462d832d182e210c3fe8efb097a13cc3a28a6d145a3c4c7f38c9082b3018c0ac8b250e822c8458c8a6b00a2310c7db415982b210ec601caa90e822ab221dc063024a0de421d8bf59e5e401c59b443b88762fd431189a910850de61bc8b4697eb0d3445e8a130e762dca21dc54d07461b8433a843b1172210460b89af10221ff43d288b58ee21f3221dc34d07460b9418580c90b1905660318159154210ec54f87451559224601880350b2510ee410805118850566031882100a205644f58c4319c90566031882100a204940ac8841135e210c31183a30ffa1dc4105873d087521be2a28cd290c7176c2e28b5488771cec59b420b9042153425986e90fae1f3438b853303760b5c16e801903f90566031882100a20d3409283a307ba0b945f88efb061607640ed80cb02b2082c21d8716892f1a24685443b904232c432f8ff68417082c5a3415990420f9c1ee854d188629c451887170ee21e0c6588ff702b21ff45a2864f037a188c4d489a3167e1b9c45988ed182e19d437c8607102214646124159946229c441083dd0ee21e0c6588ff70ffa2d1432781bd13462cfc3738c170abe19d441488110f5a2672092c3e300c604940ac886e870717b4781415987c60b9421d839d02b20e0c2d985e70be2125c54e8b1b162e03546818551118225842bd844b08aa3cd459044979a7a3d8c24b46db8dd627ea24bc3cb079237c4650880282b310ec1728f1d092e17b42f38a7313d62c6459e8ce31dea056224bc3e31f923fac431882118c510ee1f182e508760e0c2d985e70be2125c54e8b1b162e0d3406a85511b522c840f08c26892f17c42f385b307ba34f46d4849713f6273c4f789e703c2327a24bc5f1092e1b6c40544979b5232840de842506c2125c3a18af687070e0c431c7e51ca50e0e41083e305ca3c0c4ed8a2113b229846718fc51fda2be42a986f30f4e0b2445888b30d1a1a2445c894112e626744488ec51e9620ac31684bb1eaa0e0c306443b887617b42f38a7313d62c6459e8ce31f8a056659f8159168910ee4108fc919fe3faa092c2e500c630e445a839d024a2dfc1a78ff916922f645574125873a0b940928b250876218c75749f39a0622e477c85510e862d542f28b3690c72d1c5458a0319c23ee45b08b790aa62ab4681867b117110ee5458a0305ca0dcc2ef886318062d545b081598ab21a241644125873a16cc172834f1dfa1d044c9832d061610ec06a8aa9069e0b941ce85b31dfa264c196830b0876035454e8795069e0b941ce8efd13260cb418580cf024a0c240ed8c05183e04841f283e70792200c311864d17ea37c44e189c913e63b2c346815888770e741a782e50b663bf44c9832d0612076c6028991182e0c9c3a083731e8e2c845a18a4113f62a0454185df18062d445548b5d200a10ec4084f47a0023c7632e86610c9a2fd44f58f46916b22d478e4ff98bd63fe245ac2e50e762c9480488b5168d40262f5865d166e202c3ca90078e862dca36dc6db084e0b746f8500596862d742ef8f818d122d4261cc2e500c63e0439d8a0315162dfc59288b5073a30bc330854b0f361b843748675083a1f4c55687a51872340a45acaad01aa0d345458a0319c63f145b08b790aa636a45b981e11169400e2a586e8a0031e544014ff7996206f47fb4fff85ba109a7fec5530c113e067c08a0315162dfc5a38c6316493ede3a28b169f030f7403187411f022d2453989eb16322d0c3ca8fb7101637c416e8ffb884e1b743eb4f818e82018c7c0874116ea2a3c7fd4f818cba3f24410880318c63e027fdc05118863fe63a28b388a3b0b743e9443b8b8e15642d385a3087614744ce4ff7884e1f2c3744bd98ba603546898bd906153fd62dc8f5e9fe7071c13c82549f2b0c3c7ca83889fe307240f34fef81aa04aa7f6cb1d1e062bca7f5cb191e062bba7f4c0c101c93f9e25c868d1e253f8646c89b71fc13f960148027172630147d689cc9fc71bd44594fe1870a1d3440940fd8aa2033c2b880fc9fbf268c47686069fbb)) (q (ReplayFast.packedGroup 6 0x6344c7816113ee19746e1418d9416004400980151312260c1a583e305d600d401985d318760cc40c689fb0f2a1c720c6c02f0066080c3a0902282c3282c01a8031002a004c008901912b23e844c88c171ae219e4816411793b600440098015015a262480c89592056045a0afc6eb1b89045e0098011002a02b44c489db2052282c08b89f7129a05844ef83e305d619fc102411793be0f8c17581170026004400a901912b240ac4a6815f1236231c19980f702c31f8c011415f8026004400a86f312fe3f3c36d4117822e005400980110aa2154c011893d0bce1a5c67b4117802a004c008898f0bda3f22056c9df2052276c7fb80ad13ae045c80b8a02822f276c81480ad13ae282c52783e305d627244e181170fe2264c4c88c7918b6235c60b8bab102635c46078333066239440ca808311560bac1f1899f00620054009801100660c7418f8363073a250c3fe8385040e3f8412a41178b66005400980111bbe406c4f540ad8d76282c1f182eb1392270c00a8013004a00441d1902b13de260c0b080ad061622e445e8c17175630244d488131ae2303c1998e51070e267c42187fd032a2154279815f109102b61d183e305d627244e18571108633f44d489a31afe305c60483331ae2303c1c380ad022e06342cc8eec8ae316cc00a80130022188c2b88891131d05861d183e305d627244e1802511ee1fc44c9899118b60cb446b8c171086267c4098d71181e058435e84f3141a12e24f7d02b0746282c1f182eb002a004c00890330bce17b44f789eb129a03dc06a8c42a067282c1f187f5002a004c0088369129a00540098011128640ac17a82eb006a1f8c4f780f71e2a0ccc4fd88c7065a284a7fbd0291416277c4ed83e305d627244e18015002600444fb903312b211741d18ff7108633f44d489a3117a35fc60b8c091c9e303c1c3838505522e6c41e902b06160ccc0ad8882a06740a450589df13b60f8c17589c9138600c400a8013004a00440199017063a0c7c4c1833f073a25342ec87f11326264462d88d7182e2eac3ff8f9d133e0e147278c0f066218f442482a510a940c61a28e1aa05f10c42614d0d81ee34346af42058b820812816cfed127940ae1a189cea053004c00880150fc23fac4c1501f8aa6407a79bc6811e6d409e07d85a6a04b20d447183aca047274c16f823ea04312046fb501f81aa110280bc0310066405a80ec8b11321406e2e9894ca03300c401983c7063d293e19f8345149e275a80bc365063940561d883929c9b0f9c726501386a22f62808c01500260044311864d127a154c2bc500f8b723542275c4e909d6355a806c16b02ce3542805c3a311ed402610d83f90679401e4158b9b200b0fa472888129ff309a43b44ff7802a004c00886230c72370c4c74fed8ca616427f5cdaf0e6627ea381cc5b0e061fea2bac57506191c0e60f891b0e0615da7f3c30d0e1e15fa7dcc53f03661b427dac02f00663ed27dbc9f70a9a12d2378c6ef0de220927dac2df04893eb67d6830c9ef723bc4788df69aab15442dd80d51aaa357a7b3c2af17693d8e22b845117613d4e45889a29e8f16d42a88d5f177a345a4e5c52d0c3d08164e580150026004407b8333119623c46af8f5f0ab2263c102893c9e6b0d4c3f84f2f8bbe16323c6c78f0f1a01ca78ec06f00da1e8a78dc483090a2e721e7c3cd079e01ca5f7c80510060f341e78bee98232014401871702fe3042781c5a91dfb246c4974ecb8aa6189468b4db18aa216ec7da4c25984a2cec59483690e7a2b32612cecb16ee309422587e515fe0b8c3f18b59067e11b45a5855116520da45588acd01ee16ec06a820f066a36c42bd4efb8f061f3277ac5510b760354610857a9d97334c7874ec58a9a12ca757c4430925396e2a686e89c83170433e8e969a7b246c4634ce58b763462621c333177f2efc4634c258fe62ac461287e316b21f9457f80f705c60cfc62188b917560cd41078acd19a70da45944c9f872a0e6c14583da98871f9457f82e3067e0c340ec871916522ddc1b481e1159930e61ca828b0735309606480d50b1e2d2a601c2a50396094a5fac39507320af472d4baf8fb60c22503c85f0c922f3c30d8a070c3d27ce0cf81be935f138c22c491d94fe006400b8986920707745d744a387521dfc3fe447d8de20b9c48d43d3807e20ac1e9447b975622c419983310dea03bc0798b9e88830e8c317843b8616308c2bc44358342042a1e9c51b032e2e6a1bcc33305560cd2105c55b08fa16a20acc0cb05d20c2a092c4691ed50486092806302420564601873b16e60e8c17289f306f1056639d81591559059600c801b008505665448a010b660e8c1f382e50d760d340ac80d51a0622e446088411812258464789af10861ff431786410c861dc421a8b370096336c09581b71112222c440882b11063d9a0acc34d1512292450085b307460f941f382e50d762d1c2f585df166e2d5402581591352268c45e890310fa302460b8bf11d8a0c2c25e81db0192032c24b8b610c9216442258165094622844ce8f131ea620a4270855b0df211020b2c47d08fe39020acc04b069a2a245248a0107460f941f382e510861ff42798159117223046048327191e059466d812d01a2125c27986450972251413e888111060e220b2c165036e22244458855123a1a4423f8e430c8905661d187fd1086) (ReplayFast.packedGroup 6 0x2a4c5378f090c5e154c3f88c33132626440698c1f18b6246460b85770b161fec7fe8607102220542298283031e14647b34d8d9b1a209c53b8c3d151e02a405380a5010e0214044839d0dca1a8433a869715263c242c589a3182e35644084d8d94ae1dc4827839d0ba630f454780a70146363447b504f8ee2295c2e9882714ee30f454780a9014a021c042808914be1b9434b8f090c5e2e665cc87f0982b039c18f4a5f94ae0cfc1a8835314be305452d4d6389b2186261ecd63104217c461e504d9a1629ba65cc31d018237b25ecc35117b2035465c504b83621b2a6b1cd63151541260a783989b1b0cfc1a883531b193ef67de853ea08f244c29f5045810e021404486390c5e29fc34d8f08a08718bc3fd5041829e187a7e6c5e710411a8653b86a11f9940fe48d88c7178940f64978d5e9dbf156476f89cea07712cc75784b4a0730fc481b816f174940de1ac831aa06b0b7c3e74a178fba285a819c17d19de40b600f80e6a05709ac3b65019863a0c640bd9018a0530c64811c3b9077601ca80dc31d06321c5c38c817b0a0a406614c8072a02f0e541cd817f051601ca808c36700a1401e2f98051095d3fde48789ba9fdb141c0bf80729e67157c7994f659232181c7fe88150a32063c057815b055e213c42c8b9b110e20b47b2813905e2246a7f5cfe10cc637c465083bf10093f864038803078232827e7c54d0bd61b827e4cfc9084a06e40394fc985ba108a7e3c71f0d8e1b2c29d81631769262e5318019002e006c4c54fc585be1f5a4bbc8dd12ed3c8602f897d0f01272e4e5861a929b295c00c801b002e25320afc2e302bd3c2e7858b0697df10bc790401180222fba1e7c011079d0596008816498cf0044633478d80221e326ffc0111bfd30460088c109bfb00446fe4f7980223de237fc0110dfd33760088cdc9eb300447ac4e8980223a22743c0111d0d3a7e0088e9e811b00440464e8580223a12308c0110c21022e008808a80870044021408f8022023a022c0110089011e0088046992700446494e6d802239b26f9c0111be532c60088cb09be300446f84bb780222eda72fc0111cbd37b60088dec99ff004467f4cf1802233c2650c0111941318e0088c6299c300446704cf5802233d2617c011185d338e0088ce2977700445dd4be780222f9a039c01100e51e460088790977300445dc4fbf8a0a11ca7dbc68910213ed627b84da9f4b05c40a84f498cba200a77ac28904d939661e38179100d377e3ce88049abb05d4213493992720d944c1836312860f1c6ae88049b8705e40e04daf82e6054a6aec7950e82251a49cc939078e20140088ca1063605f44034d3586360c7c1b381fe9a3300447e24cfd8cfe1b1a481c45708a2240a67bc1bf0dc9310e2d4851b0b4d30ee17187e9131530860ee82e70619293e1fe8a0d86be0cf2505c0f70251280e7a48bf08343068408649ff8f8a1b924fdc4810ab219dc2d149f78a7239624f7c3ab01a20c424f5c691192111fe23f821e93cf06ec214447f858611fa4efc55913bd278e3d3881293bf1a242d349db892612ba4ebc7a50ed1274e2f887f4939f1a2440a49c98ab219dc2d349c38aa216a20c5c6190a6a1d9a0c4c18903162052008cfeb14061f9400848e385de155c48d45118da2144429f4891889a2ec236dc6230dc116662dd8d5e8b1718bc3ff45718aa618bc2bc44a18c72210a24dc269073511fe15d8768875f0b1420742b184d2101c1cd41df83be3e9214fc69108fe168a008c01113c5081e228882c82c320546078694815b19dc4d240698aa216ec06a8ef5061622e44608327191e126a019c0d50b76308468c40318aa616ec68c86891ab900963ff839d040900460088daf13f5004e0958d350669004600880131405005679187fc80271cdc4e983691f6900460568031006600444eb83b1063d004600a801300220094033c73b128500d63d68854805f0fac1998195102900964ed8067004a02b401a89e7002a004c008894d0bb60b7c017873f13f500be1a287f113222eac1718069005e004c0198fbf0f0608fc3b8820311ee0cc41ce83dd07260aec13740f387d603cc199406b8fe235942d440358c460d141718035006200bc00a8013002200cc16f823f04062534035899117560cd407b802302c227dc31c898f0bc2162a0b0c035005e15342f284b4804b019c8148a0b13b600bc00a8013002200cc16f802513ee1ce44b6823f1c260b0c1124025804a17644e74025868a0b8c4e489c3004a1fc44c989911336316c60b8bab12ae1ffc3fd8e571c9e3bc41d487711f7e27ec3be900680d700d401787f11f4216cc7db406793b60d1417180ad06e640a45058015002600444c483b7129a0b7c10389eb0ba6035403388070c4619344fb8fa117b230cc4c989911336307c1968c17191e255c2bf830d1c9e3bc413f816111be24441d7805d02c61b4409784a10a7d019e4f580d50ba627ac0088015002624f42a9806700d6201c402866b20221e143ca892113fe3f1c4fd4207802a004c0088207100e24f4311865d13ee17647d086791322266c60b8957102a1b2c1ee8f18840f00d40188fec840b19e440a860907ba04c41ca4161975627244e180251e7a21540e281c707d20a7c72882b0822f0ebc41a88e2815b276c81489df015a045c0b089ce831b16e43f84161802a004c00889831312))))) (q (q (q (ReplayFast.packedGroup 6 0x11b47d487150e3228cc283829700e541f61b487f489ab008426a826ea0f7018426880730c9e050430d5079803e0432082c0ed020a040c56c8acf171a2ffc5d15077828e0e6283ac34b159d41ce3998adea0e310041ff8284a0df01843e787cd05ba152c6f88c2f101541b6082808a834f069c0634fbd8c7219fc4cb85b50aa226dc4da89bb124a21f462d89571aae35442d187fb0ffe33f422b8167090a1dfc7de506ba07641a6030823b00a1144e2918512a0cf26d45d1506587c60bac19c506380c21b5c0de8e5f0fa54186270853e817702ec09c505f848e1d6a82ec3e320b7246c4da88189b2f365c684505995ce415e3d38ae0a0ab1cd456a444380c215342f887f50dc20da402884b50966110c674505395a20bac567504d89f21372822c551203f3d4c3fd5009961a078455b4a37946e2ad27b3c6210c3205cc0a84f5980da19ca0b2c061002e05927a1c2a3168218bc5ad4f3f87aa188430c81731e6b140c3394f1b8aa216d46e287df090a120c4668bd6977f2efc5e24ef58e6a2ce2779c0610032006c00b89889d071cdc5654ddb889612c26decb511b731cdc55f4db3858629fe0308a7e9b1f1cdc5604d8b8fb23bca090c2f5024111062a984409aab0bd46aa4d1b85c6346a336c06102de01ca334c66900de19b207ec0d501f90486113812097b3174c5ec49038056240a6c4c03f1e35110617284409af716ec6c54d7980563cfa6aac80d00c5083601e820c9a430b9480f4d1b86863552446c09d111930962e38f3497db14d47414b9986be40224d7c431135d2a4e3f08c24839b09f40e64a8f85763d0a21ac1d31de9031606284348a4b12c429284b4951701846ed41a1818a0682541c06117d929fe00c8f5894e72d245c18b8d16ad21fe43f892a94d70edc4034a6783b2298e225871c94bf11b42c84a5b85d60cd252bc2eb130902a61f18ea6814b18e46f74089803a07cc6f64087819215fa030c0611b1d021633c86290d8d01964d3839280c302a454187710f2a2a3c032806115150196535808506ca1f943f080a480c302140308a7300ca29fc31c80a91506172c54989a9124a31e46bc8087019215fc2258719062e297a043c33f01522a0c18e81f914b60d4c52b408594ce2e640448087010a0a143f28a630686295a5ccc089010e02141428d7b1515299e5cc806114e6019453f8a670b9a295a5ccc92513522a4e0308a7300ca35a453f4a678112021c042828500c229cc0328a7f0c72299c68d4a6f8e52351a533cd8900c229cc0328a7f0b0b172c31c8b98814f0e8c00a40a381aa0d0c185406180c22a2c5378087014e028c2c282431a421f94112458586d229aa030c06514fe021c0428061011216141428a570bb2344c6de89931322316c60b8e2f1e1236cc0728bcf0ffa36d41ce8a6714d62f2c1ca867507ba0fdc40a8a929b6701940548a830112021c0428585050a295c6de859108da1fbc2c68db90bf12e463418c908b0b02a45418db300ca29fc52b85d901522a0c53781f91722161418e831f067e0e7447b4b9181522a0c5c88a6e9b7b019453f8dbd135231e47d04dbd8c461fea6dac3a30ff936b61b1831894df296c0548a830e761cf45458dbd14dd368650b8d5e9adf074c0ff4d5384d61da2691c4851c8102a669180a91aa535ae17183349a7f246430340a98152348a052c0a7014a021c04284291ad610aa054c0a91a7d26c617189b09a8711cc643c01f01c902a60548a730fc6321a054ca6b01522a3c05380a51b4210ac1db8d42815302a4535806514fe18e46b78da186d21cdc52d4d6f814e0294214842b07ba0e74656cd9d102502a605480a7195935a631c87fa995f19fc2a88639195e168a6b0c4f309da1b425c6c5b5171934c64db887d1ebd348605380a3048a07441214d118f0a200a410c01d02a101960328a73104217b46d68a8a9a0f2054682c1930b4d32be6d0892e987b190c3ff49c78c82114c2bb46a18c0e1fec04cc4b71ecd01966578a9314ae1a842dd809900ca2a2c68287f080cb32bc54988210d42154452b85bb187a2a3c05480a500ca17c43728a6f0cea41144e3892f1a15271e2a885bb183e316c2bb87fb089611543b88d60813302a40528d070cea1b940328c3d151e32bc549899318b6341c33a80a9014a1b9431187e914c61a842a88c1f14ae16ec2bb8991064e34442d4842f0af2034c41085950aca02644e385f7092a1ffc3fd84f10506017c69888f905da1c0e381845a9a2303dc6b44d0793220c9c6578a930d42154452b85bb1add32be05480a7014a341c3728675195e1a8405480a51a0e1b9433a88210aa2295c2dd89b7124a21f463c85a70b4611e468885f1209934462a88a570b7616542b280a901462a2c2fb87f1022a34442bd4d07987a2a3c3508a570b76029c052862300ca2a2c69089b7136a31e462d87f11a0e1ffa690c065187a2a3c690856510421a842ca85f71516295c2dd80a7014a1fc4535833f0852384c1ee8db49a43188c05480a71a4141461f48812a09f03d434985a698ff0c9c60b8c7e9f9b07cc18f4a778f66204a350ca770d423f345454f678ee21d9a6c6c9b7136a249462d85771a2b1fec662c44b1989283e64d85708d431a8468a48278c5e3e12350ca571b1a297c2e9882714ee30f45478a0f0152029404c8087010a271c04488210dca1a842f286750d2e) (q (ReplayFast.packedGroup 6 0xc6a878c2c521e145be04a8410a2db024c0d18c6b0c4145ae0b981a302a145a6811831e97f72fec00b51678346186a8b2caf706962aa28b1cbcb228e18628b0c0170a5a41028afc73916753f761728fdca2bb170c2dc8b2aa2ab45545a5515b89ee11142385159a19e0c7a8abcb1115c60b941c35155967616dc5ac51539cc227328a8cb03229f1cf455b4c07980e27728a6c9e31645452e04a840ca2931e9c40c514798d611140475009a0122b428a2cb7b15fa2b945ab8aaf0f4e26c48a1cd81103145063d38b7a8b9317245a7513f97122c92893c0c3224d44f65bb873516750f5e037807107ad44ee7878b76a2731ce459c5137858244d613281d6a267101c2048018a2632d0c897c737157944b616282bd0ed144ae0d581a30c3944a689080e303de01ca893c16f02a12e3e5c78b3716aa16f45b54cbd85ca32f2892c1d70fd2088a891c6f31689427684e8ac2a243433c88fc35906314476583855116093b9e7738b42a2370d9c861511986ce0c62741ce8316e9445e5c18b570cfe2db2888d11116a13b0e3758ec2a22b2dbc5a585b516b1444e5aa867f16d52e1e5c38b72a22319fc5b34ee78c722d9a772cee71dca2a842e08b409dcf2d3c7738b3c9e531fec4accb190c722c7a470c4a709fa11c223dc14702f60e62227c47b11620fa4794433b80da01bc00d801702e605f40bf911511c2264c62d833b089e405c49f48e18fe20cfc18d82851a262532227c44f0c46005c00d8a7f02ca0cec421833d131a0d644ac444f80da05f488a817f0c46005c00d898b089e444c49f87f11326316c42188e113190cee0bf817d0c46005c00d911106760c6c1428843127e0fc44c6511180da05f488a817f0c46113c88851158036005c4a685d30bb2263c8488986a223006c00b893f081a210c470c95906361cec1b18f56889f006c00b898b02fa05fc88987f102e601bc80b844f21da0fdc545444f80da05fc0b9839904de01bc80b83dd1322305c4c98c5b0c46005c00d87fb102620543b887a50cea1d9c26d844f0c9e261a227c98b00da055c037801b002e00dc475809706e6051c30d86231776195480b817d02fe3bcc4c783dd0b964444341868522262a1c4c8899b18f2305c5d5881312c216144d487ff05061ecc5cd88e110560eb422782e31f1a2e7c1985113867e0d1418d8958a22320544db89b5137631e462d89570c72172c5438d690ffe1b1c1a284ed2155443e03984d11d0944363b487871cbe41de8119076a2170b042074fd180de01c41ec43df87be0f845cd4cf59fa233d2876c01921d9442616983f90851441e0e084269bbf0f346ef4da1925e231c6d05105939631ac30f51038b22162406485b3186a0c2a880c5590cee16fc2d150ff85e622c25f2c1ed17c943f60fa83208b4b04cc2d24fdd874636d47ee8386a1f7220409c50f99006201c1e58c66a1ef163c51980e4802b035400a50f58ba6173c54f50f387e20e52878c2b70fa543be25b8448a1db005c00d8980a1d71f543e6829305c143a629c87d4a1cf226442650e589b2422a871c01b002e006401150e1908a013a86fc05109654376039846f0b1137b66f680e700da07fa86dcc5b1c5d436624685b0a0f71a7483d50d785aa1f4208bcf471b0a346c31c863b0c6e078c08b50d58aa2371201ac7af0069434e2e98d12a1a318bc30650cf878a0f0c03950cd8c3618640a384d100e52f5e6bf88b30dea2f5a865c35b2031432654e834b15d527ce37489f30dc142fe67f90bf100a200c33283cea18f0a2c13850c58cbe397a861c1eb063143064038803217f1e6c1e74f0b95e23c2c55f50bd84ce006285dc3b5076601ca85cc2e3130942de1e083bf00e542d640388030782319a859c4bb176942c61df8df297c31bb4699877317c132260f68c88a15f12046e250ad8f6e1ee400b4fc98e661cec562406180c23f227f6c0611fd940460309010a02f018480b501980c24062814c0612051401e03090069fd701847f54fe180c23f8280dc061203534660308d188023018400843cf80c20f3a633c06118cd3f2e0308fca8f1b01843c64dff80c237fa608c061182137f60308dfc9ef301847bc4cdd80c23372744c0611d113a1e0308e869d3f018474f4e8580c23a1200cc0610031005e03080168037018400d4e6d80c239b26f9c0611be532c60308cb09be301846f84bb780c22eda72fc0611cbd371e0308dc699ff018467f4cf180c233c2650c0611941318e0308c6299c301846704cf580c233d2617c061185d338e0308ce2977701845dd4be780c22f9a028c06100a1014e030805280e70184039479180c21e425dcc061177142ae14190249b5f0e641c981a31b5d40762a8901d031942a62aa8557173d429e03086550ca201ca852c2950401428e03083cf100a428614b831e92f7018400d897a9ba7018435786b11ba5427e03081f918e61c642829018a13b083c57a502380c2408a84dc17f07ad426631c8d08a12f01843c887689eaf018400d8f56a12b03040854e6583563992849c58d0b2217ac239509180c2196c32f8072a11f16f4685508d8ca2187a845c76d0ece0afc13650898e762ada843c0610032005c00d893ea10b0af4136508382fa0c6a37fc0610dfd13ae4db89550cfe351c31c8e4f13d61ecc3638dfb0ffe1fec5cd84eb050620aa840c0610f2a3814608507f80c2) (ReplayFast.packedGroup 6 0x44142c8491d80362472752ce5f0f723a92984d0bb07e6109a983c01d01cd4c166a58b34a5ff0f741f18b2525fe2bea981cb0b05ca2b72980c0a1013a1b4297fcc2f06be3342180c3010af54b2e97992caa5f70b6c97d52fd85be0d8c8678422a5f70d8c1e18422a5f318f43be87fa9a7315fc2bb80d71a714b7e3c492dea5ef0ee48e052f595c20e8c58752f38efe0e943fe52f189462122977d27125de0062872c02121c94bbe3dc91b6a5db2c2c4218adca5d7461486652e982ee1b92815c4d120554b9e0be8072a5cb263c31c8986834f49d40d38016a5c713649388ff924bd4b860a38620a0ef41dc03952df87720b6c13181f505354b764bd814d18724a4296dd02b1c46134485d4d4f80be20ac48b8b9b0a7e353a96cc3f307ea25ea96bd0a721994b562ec8a54a5a7408c96252d18f0e13442a484690ca214227abc0171ead4b3e1e78808a59b32447898814a5973e7478952c9a3ba29c42e58a7ca58f1ee416b83f320c6109a962c3950726051c9624fb992223ee2962c26300e530f61d58c3c9adf0a246b752c38c8640343ff4f558a2e40ba47ecf55086e121c261890911f9166e28d859b0872121a960c3b710154afe0cc92bd82da06fa95dc54d0bca1b8295cc2e312354ade6018760a4ef19247e7527387e249ca684c97118b6342493b8be2a1eb43d455085db1655432e86583d724054ad63d38b0ea56703842c852b1a56207ec5dd8756a5630a543c581f3079e134484552af8d3a186a956c97513714aae7838b1f0cfe2c6a954c1730c412f4e1968c5b1b6a2fc43b88bd2a54f4a448538f8aa54b2b541a28aeca5472b5c1a28aeea4fb038c93e52a191b226dc1c2881313af091c4eb529f87460b941c2529d869e0d4c54b529b8d26206294ccab706922ba294bd0bb21e54a561d99293851a0e4a948d0a70c354a3e1078336a51b0b8c945cad50e7a2aca944c7bd05ae0b1a943cb3909022d5a942c7bb0fa54a0e1df8bbaa50332cc0fd8bbaa4ff258c409527da14e164293dd2770eb149e630d8619028e133403952778c4612dc30c5275829e2f2c61c83950c42429c8c2817f09f219ca939c2470725498e4d3926303f925ee00b897a9ff31ee47fc4e35a25a38d28c2c64b230949c626b87b70ecd49be5e7839aa4930fcc924526d87521ffa935c5f90b1149a661c90a6a4cf134c00d4f5980e23d62932c39507320af4137451d8a3a01ca4c1c29507b5019e0338982a4c70a541cb526186ca284292fc01b029a188292ece5316513ffe7ff8072a4b7408c60a52598dba109a92bcabd041e2bba8cac545232948ee8b4828924752e563da8b94a4ab011c02185b0a4a70b7485d829aa4a342ec1cb4bdb877e2f6a927caf50c722bba90bd21716d149361d8836524970e4c1598422a4930b5c21352479b961092922c5b70b762a7a921cb3316861744554524185be0d7c21051af9f4a46ba91fcaef1a562a8291ec0f71ad548ee8118392a473086c16352378aa2342a91ac349157148ce2e18b1aa463149c29a87d2a457302c0c591d300350b4e169922aa45f2be45a98d1b155548b630f838f0ed948ae10b82c6a4531e9c563519f8f7a467a913c6190c3613dc912c14700e5488e12f81d6911f223c5665221a3ca2bc290fc25f00e54876135839aa4372c8490cc7731645485e31c8b44a26b44d400c521587623052529c09514a5484e8d9910518d6024c89345c99b922cb42e48b3ca423476c5ab520f983e355a906c7ff241745d458051a981ee22a2431d1a910c6171c59652098f4e2c8a903c31d08360c7a6d6d0cf1b5948165898b0b0c722c12889d113170130366068b4a8317135c0c5404580860114506520386b60c62900c4d70d3218628ffc61b0c3e1abc63551fd87120e148fdc18f027547e65a98d5f155547de5a08b4f15ba31c455351799c322d545a385bb155938668bc8e18a3eb0e241c382a704a947ce0a08072a3e32c1c8ed8842a3df005c0a291eda38e01ca8f5c69b23b247a63da8822a3cf30144ea4e7382e239ca8f2cd0b15d9478e24086f323c30bac6e251df967a2d048478b2a9abb05ec6ae51dd9d7229f28edcb4f0c722cf28eccc6b237e1abc41151d785d62bea8eac0f91b1103060608042a3a71d9c15f876ca3a30d141a88a98a39f2c345d18af6a39b26d46b851cb802e00643998946a3932d5c5a48ae518e22aba8e3c7c104ba1da28e2c14b0115470e3998b74a38307d418c51bf8a5e31aa8dec28b063d46ee0dd8e5aa3730e8c1c451b7a17a1da28d8c141029646c403951b59636351c58f51b38c32069430f51b184c2022a8d7d127063d46b65ab8d0b1671414e6ec9052a3570f8c57741a5834a449a8d4caa30b862a7a8d3cb6b155a17345a351a596260f8c57e51a39f1e11cc2818618a343194c674519f85ae1f4a8cec01702a1466e6e58426a3332c846848b22a32f0d9418d51958d3214da8bbc2bd056e0a6a1c8c4450eda44b45ca83910c4206ac8bb519395ee0d1456f519184c61db28c7c40f22db06ac8b64f779eee2d428c6c0c50b61462e5ab8ae515fa26c45575189872218828c3cb1110862b8a8c2c64f00e5460e5a4855116ad46065679057174545fe0be817f063d45be049916ea2fb0d6c18e517b960e03dc54d4417882e1b9a8bcc5d30b722a8a8bbc535003545d61d18ad2a2e73acc5925171a19e))) (q (q (ReplayFast.packedGroup 6 0x2bdc5548b3316ee2b142a883e309024eda981c0490fea17c40298cd721cb0b7c121824503a2089416182c10faa1b7c21450838fca420a7bdcc0d16762d645588aff09023dea841cb2100921fd42f88dcd0fea179c2f885b30dd6420c1eb861b0c462bac1758b1b162e15449f050838fea179c2f8905315a6420c575909b86862a72841d1750dd64fac06a830b11721cd49a450098c423d6427c909b210619ca7aecde3164101263f080489e7f3d744db4ceb8e6e2ae2286c73519d501262868049163d313e39a8b308a1b1f8c286488b9dea2dd21ebc0e706360c741eb93888a1b0124593804916321f9459493e51601012679f93ef00920cfc1b483610a1a2db45b38b0b16de2b745618af5213a284c1f18c4f1d4d14363f190e527b218e480440499e7e4fbc3fa85b30fc614345b689f5147a29f45b38b4116162dbc56e8b4f26060e8c37585511da222cc4588879125e26a449088b925da190c3208aa723ee03548278d03061e2b0c0ec81e312060b7c122882b01e2012444581b7024d14363f18f3f27de1f9430d861920a604c49ed92111b9614345028a4d151a2d245ba8b83222e2b945578afd234a1bac78dc3431e35143631c850d15ad4f6e9ed82df1b9625bc215842902e2068c1ec8a83052a08f29f8d3e31675143690282e50c720e8c5a590e505be10a41ee850ca7df0d943f187f50c3618642f980e70636433c26884fb0a9213243e687d705721f0a073c0c302de039a9f6cacd11522ad25eac7dd17aa0c6a6e6cdcd16854f9e56982e527ce2c9a9f5c735153d4f9e90689a91166154458d4f3f9e7e4f9a9f4d3c316194f9e3f287e316022c7c5948b19164e4f965908aeb163627845348fbd19394f8e37593e188aa337279fc6230fca3cfc19f836506d24f343f190089e7f3cfc16f93dda4c24f8433952618a0e4f7279fc7e30c464f6c79f93d70ce6141c27c84ff0c421f343eb82b90f86024c8938151003a498279fcf3f05be0da49ef93e182fe05e421553df9cbe19cc9eec4ff0fad3cfe3f18f3f0c464f6a804d05321ca018c88e8ad120120b2c54d53d997064f645ab53db8fca414c9ed8b6d16822c2c56e8ac3169e2a9c1d193c500654f6e82990e500c6447455b8ad120122a6c9e282caa7b346948298a05149a2a345ba8afd1596445c57286eb06823c6a872c06316093cfe7ac83650fc61fd479f93d500a24f5c72f867326ba43942a489daa7af0f1484153d58fc617ca9e9c34105954e3600f938d0c413de67bc879f079d33767ec8576995733741b283c719562eec9e8c29706314f3e39b8ab6a79b2d9c9e5c73715854f266ef8bbb21814f1e1ee89b0a78b0d041a68a98a7871cd458153c1858208929bad375155d4efe5a58b59277b00cc55851cfa39e2dda9ddc6490bda16229dcc4810aa24ede107930ea76b433c9d9d31d08494ec608880c6a75f13443258618a69f005c9a7530f9bee03dc1a3930f126d4eb63a18abe9ef70bac7bd48c38902230a9d5c4810cfe3a5a7eacfd5157d46ae8d58b04a7532bdc1758b0c8eab1d545ac53a7966a1e9c59d53a59d3a2dda9d1cb450f4e2d2a9d0cb390e7a2b2a9cfcb2b0e7a2af29cec28f052a109a9cdd18526d94e663298dfc8f3f1e7c32b8802a6ff4dfc41153978a96192c4ca539581ee0d1c19a539387fe10044bd50458c7241129c8cf5d16a94e3e0fd871aa71b14bc26e517d83f245f29c5d01d1635452e049914a89a7024c00f84d302a218829c4c29502e201ca9c3c0c918654e1657a8aef159e345c54c538383ea480a9c0c73916054dfe3249362a6fb461430d4e3b8f7e38ea9bdd18520f618628f7d1b723de02329bcc4d7136549ee93d87fa9df3421c00d801921c6005c4c5898f128e0bac2a88ef8a2e30d8c8b84bc189a22f029bbc3ff08023bca9bacb4916ae339457253738f7a0ffc4115371881249d4045536f8f3232c40a39290a6db186c372936b833205b48ce5369899201ca9b3c4f90c414d9658292571d4e2bba91fd257247d4d8e30d85910346449a9b0d12d0ed210d438d52a989ae4d749548ba8a66b1e1499a535f8aba1a045cf535d9cbe49c29adc2eb12354d661ee8822a6af0d3c5095355969216e45ab5353967a2d3c84c8b56a6a30bb417780fb1b114d3e00c801b128d4d2e9a58b32a4d3184c9345217a42e2dea9a6c55d173d4d163f49344a6972d0c91b8b50a6932cac5968ad50aa24c429a3cb07160644746855345812602543dd840d104535268ce801b1a914d0e34d864f268306f4372433b80320cea99fc4071d3e023299ec99318b62c0499dd1750ff94ce630d91270b214cd699a8bbb100548ae26c922aa66f2fc4569533580da1ed484b828b100949f6036927ca5130ffc944533388021ac44114bb9a36616423c8c7910cb22ee44035331979e4412997c5d90ba62d02996c6370afd4cae56e85d9152d4ca6568835115354c9e131904883ab0aec0ea8224a64b1f742bc532389921334249494b8ba62aa2323c05f1296191a694c3451a514c8613581d6a63f18f43fd531d82ea05dc18d531b8c96151c370531986be0fc419e53178166036a87fcf3d21fe2092815c78720554c5697790ed130209a48244f5b83563d6a96cd2d907294c4e15e8394a6230b94458506385ae1ee4831530f919a0cda986c25b07254c2e3298cff1a22200c6508dc702e2) (ReplayFast.packedGroup 6 0x472a0d3c14f034d362e01f8d8a918716f4461540b80da4baa8fbcee523ed048640681209177121445d524b87e6492a851c0712145502635792a8a49b0fcc926525380e2494a91dc0712475484e2c39212a2cf06ac8b340a785ca029a752c06d1d4948de2db9236a67f1f0499f51b985ca46e28b0d161179544261af910893f716f44fd513f8ca616227aac4e31ea940ce17a913e90c71fbc43144d5812a1352817c4e3205d3ed62c39032888b11147da4fed85323fb2a03c2e50c723d4c42141b58aa2345c36386d10d0206d2a02c049164906160c2813aa8071ccc59054018e662dda9fec67f1a954fee3c19270a77f02bc8fa538b9ea64832981d38b164947263c591a18e2a4c0c38b50ad8f164ac438b4f3f9d86246a6e0cadd152e2b3c07b8b8c846b3cfc58d40498fc201248e4879f020b1f946888785100a2eec1458bb323424f24829864d27f61f8c1488e1109260a541ce86590c46338c0758b0124ba1db430a80630f9e1e943eb8bb327fa0cfc3f984b1046a075c02090ad018e03b458c8dc115ba04145734dc1a77e4a846e089251afe1f641999384a7fb1fd42558244a39301248e48d4d8c9a35344018ca102e2186a8e4c7e523914fee32b86591776328440293ef85224df28e4c7e323914df63eb8e110a9d472602493c920a61f846718b0124ba1e7c9e48dfd00c6338c58c8ec319c6188c32c8bbb19420b6c40287cf1c220e7414a87a50f860b0c11e833f15a637069df8813136e22f4459830b0aa237028a7c30b262222e23cfc79f0f2a3042716ce2d167901263f180489b03360445446dba7ce453a1ebc2511a4d012602483d70db60d948e487f50be24df4867864b0c32456c27d8714a6fb0c6418d81fb01ce4df29ecc1f92405383e59e8ee51c1d34ee2ae8d3aa03707cc80d472d8e5a0ce28e4c04907ae1b6c1b287e127de4f5c658867321bf140c38a46db8fca1b6a5dfc8431936339236dc3d7009217f482993d90d761b6c5898a05151a2d245ab8ae515fa2abc2dd834301ee1f845c191a511522efc463839f0742307c67291c909de191a7bdc3e327f13c2e1b489d29a833dec5a546dba0a61f8463886db167a2c1c5788ad916b22a8c1f183a301aa0d0c18588b9175630247858cbd20fa04c49fe4c718f0621c493887150be2153475793f321bd1b6e3f090530db631c45328b05144a44745688ae9161e2a6c4c285bb01aa0d0c07b8879118e24bc09580f306f235ac2d48c4310aa083c24090e098e31f8436d8f7b0aa2414c6388acf15c22a5c1f189850b7603dc463892f066616a419f84810fea17c456a4c718aa20e8c9fd8a9915f216ec06a86f30fbe22c44208921061e350463853ff88961c629fdc3a30aa20f8c5df8aab0de626143ef88c711ba32f409893fb27fb17c49db53fb8fea41f419f8bc315292efe06a8343177d4fe63d38985136a204a7bdd05313d229c45188ad715de46ac5a293a315420e8c4d88343118e35fc19688d7130a26dc0ac8bf1253e156c40c81c7049e1a443498b9c8db7414c58a8b4b15ce2bfc7bd8ab1074617c42a683430db600ca9fbcce515614fae9f58b4aa7b30f5c02487e127b24fd682987830e2a1c5c0ec887127e6018c54d8b051616481488e8ad115d20d0c16553f3a0fa0b7c25387d6a7d72d0456b8aef23562a8464e8d8113614f6682987e127b22c2c583911d162a2c3c33f82c8a7b301241eb87e100c64ee616f836927ba186430d896f1b9631ac215871502e232c21ebc3d7164d21c64388d9ea2a3120c61b43d780920f5c9ec87e11ba24f9c8a88e538fca4f9c4478e5316322c6c5758a9d162e4ee455c53e783f20d9c80d53e5848a090416a8224a7c31cf455a4f7b96fa1bcc7bd52bd8dca4af430e53d987ae1f949ec53db962e1cf455c4d9f8f061c5438b915b1b3d4f663f08dd11636414c5808b19153a2c5c5758ad322ea03dc1a18068a76f186c310918522b64e263cc871487af0f5c59353498f061c5438b915b03f607cc84548718f061c5438b915b03ee07b484541958902154445e887d11660c3c91b85a90dea1bdc067819510e14c0e8ad9083a3a610d43b643d787ae2c02804c5b526050f5e841934906ba0f5c804861aa6931f840248b191dca2c7c981c63916362bac59485511b1a3272841cb0116322a7458f8639241a4f9c4d487d9124a345c5694ef59dca2c6458f86391dea4f9c3c187d90e2a112c6dd4ef58c723bd49f34dbb9b76483277ac6f3164514366728a9c80931f8c2868b750092420c2218ef4a107143402487e116ea3bd46e8c5f120d61fd2676c4790a7212b2286c04919da0cfc841850d06c2110c1b283690fc6414c66b8b0d15ee2d4456f8aa9166603dc1d180688a1b1f8c3f2804919da420c2868b0d223a2ba45838a9b1ba22c0c2f893489ba316ec22a84810e7a37dc55b892f06ce307c6388ad08a1b2c840248ced0a1a4c0c6e893498fc241aa981d0830dd60cfc3f0906b26064faa835c54d0dce1b840bc9185037e024c048906b0fae1f543c487c28a1b012467690830d7614342f893eb0dd60cfc3f093039ef6394c981905306ce335a981c5510dd6246c4638bc50e6a2bb2841cb431632110c1b48cd699db01243fa85f127d2420c3f28cec9c7b0b7c121824503a24294100842b052e38f2676c0490fea17c402990e50fc21aec9818b4319da)) (q (ReplayFast.packedGroup 6 0x167e3f0804916962f5c35b87e51696012433a91ab15de20544db887d1c1e012433a8b4b235620544db89671afe2bbc1758b3d1ada2d0c9fd8dbb168a495c61b859f067135b66dd912e97af0d9433a81ab033e1f9421491ab15de0b7c40a82eb24ae26dc6bf8e2d0671279617590ae91e7012456887e11de90656580819501fa1f8456993c916322c6c3f286eb16422c7c8048b26913b2f5c4db41959602065458c487190fa2e32114c92f036b307c62d891b1ada2f520cac0490fca19d47728a9d1636154447940fd836a04145a38b11032a1a7434c897b10e203f437586f316e62de410ac2d70f061ee43e740fd85ca2d549c889731352338c34d8b810d3a1a644bd867516fe0e8c2a88ed1125e48dc59b82e5116222e44da8965053a29245448a0105ae153470987d70f4a1ee43b8881916f220043ad83e307ce1904321824b04a221444268f13113a21cc24280fd0e620c3c1148214832b04145888b55168e17f45c289e510e2338c3798b790dd62dcc5b58a49151228045bf8783032935063e082d70f061f3a4f2c10516222d1ca068871964a04160da82f5020a279443886eb0de62c345878c71160121c634d86990cea50646c987db05ea1bac3798d4126760bd4a0e87e510e238e2a0ec05305ea2dd45a88b3315520e8c91b892f065a340c71e8ac4a83717c4917541985ea1bac3799419164221c459154198d321a7437982f5282e08dc3c18b22846f17c43fa854d19961f5c38b8019051e08dc0fe54178dd62c824f2c1b5020a1a6433a89e516022c1458382f526762c0c24085b721aa1f94829534b8e6a2c324f2c1b5020a19d44f28ce326954fd63fa87e506d54d2e326880705ea200c14c83d102ee0b943cf8b191e364d2c9f5cb2d275b1cd45a8534b8aa223bc4789237162d3c6e2f88e5a93cb0b940da81050d361a6434e867505ea3c6c6a089e516ae154447788f1246e4cec59c53058aa249144778dc511e212047af8a9f0fca03dc57649e58d3a1a6434d867507460bd478d8d4105ca27949a5933b26094d2e1728b5915461f945788d7118aa028a982c551248a23bc48d8dc511e226d4240934b167631c4982533b8be21534966d07d00a240ea4f2c6fd05ea27949668b2d00a638f49d652cd8be23e5683e8db893cb0b942a887351162246c4d189b5108630f46da84a30c4619043b88f95167629b44f28a2d25993e562f8854d1cb63e543fa4d4196922cf499d8b430fca31c46a0533b8dfa4cec37e8053273e38f61b48e3d20f94cee2f8907d22613c6e58c8f1b163548be54987f49e37154417282f5164e23bc45888f1134648dc99d8a8b0ee22c5c665c54d199508d616a87ce820b06d411a82f50dd61bcc3f081051b263c6c5868b0f0fca4fd278dc7e1020a0bd477acdbb00c538e65bd83a3245d36ee1b482df1c4e1adc0d58e38820b2c043f086eb1b761e7c0828ec29b770bd45908ef5164d364e67086ff1d85362e3ec82f50b6a18e49068dbb1b2626a4016892510fa362c2d14de98faa37a43e74235836a08d467186751e362c1c5828b0b240a2a6c7a391f18fca2ba278dc2f519c619d43f093eb0fca3c6c5ac8b5715e247c4a0ac9311ae13c6e78d8aa716da2bd41d18d1a9e370b94a0a8a05151a29345c18aaf234a3c6c57e54158aa2501aa09cab11abe2bfa9f5cb3d0fca4faaa02c017003650124b6c017003600644b654118e6e2ad2a02c019131d08d658081b5163219d43f08234a5432bb47e5c73515ed08d617287e5165208d472248f39a5a2baa46ec55b090637120dac049036a501447988dc9f2b107c3eb48f38dd62dcc3798b7907be2e043c18b110bfa3f2c5bf83a305ca2d1c5248a8914022d5417a88f3117222f460b89a9254227ac8c38c3d07ba0f8c090899d0c822bec564882b06be0b7c13b8423194610a40bb807291e71bac5b986f316f20f7c5c08783162217f47e58b7f07460b945aa8b4711e6299c55648f39242249460489a91f292376a0281b5009223cc5b98cf500922dfc0248b4716220b945aa85510fbe237445888b9134622cc4798b73036a50443c183df1f2a2e02533c0d51b62299c1874f95936e2c441d182e514922a2450082f50bfa1ff48c38c3d13d64a843208f13133a0f9c140827d107a3e52a08c049168e2c441728b550aa222cc4db88b1134629245448a0116f250445c083a30ffa30f44f189eb0ef61de4789541180922d1c58882e516aa154445888b907461fa457d80a3155923cea0280491622338c479540f92ea22ba9b0c41d0fad23ce1728b7f07462d1c5aa8551116222e44908aad01aa36c4386830e8a7711ac03943df8f061ed441187cd0ece4d842a6915a836b01245a38b1116aa2e14a08940519c61bac5b986f316f21e0c5b58a49151228042fe8b7f032b18e41d186f70dea1bac17285510ffe2efc4d489a3135a249443e8c0912ae0294a078f8d0896209441688290e3a2224479888503b206d42748d8b08b616a40ca853b11060f7c65e541180922d1c588940d280932962a48ca4a81f035c31d8578a81b2dac5aa8551280e43466718b7e9ecb154c7b241958b6e0652275c5b509d5212e3d7884aa0731aec6aa4eb98aa643426efc3bb207133e66ef8df1218133d667a8cf9185d1d4e75c87529ecb00a47b24d4f9d72353a08bc343022d3f1e75c8fc689d7319427551cb8036) (ReplayFast.packedGroup 6 0x410431191d5226120fe2a8883ea2331fbc030850d22aa1f949e4836725be27048b08093071a3b940d39119205203241ce878709a248b43118b1923ab354449289a923a945860a7840f002e45841ca8fed24e10e3604981a7062e4124732838c834f053c0638e7f034d27063f780610a1a45543f2898d1382154458c51558f7209a488649c189b214349e487ef00c245540498c0b24be188c33a8e65073a408c28189c108f23b942d1892f18b647563ff8b26a2ab006c207935d00de4b4a897c14f20460c4c26880c71cfe1882895cd6f03fe0a54824438d829e433493a8621071a1344973831a9deb1f8477a4a638ee2298a702c7971c093d7e0f993209deb1fbc030850d1ebe1f948688ef5004207cc5f3806f22fe0eec0a39077072a0994207809309ba44aa77ad0d11dea42ba868c06d03f62f9a857d02300e6051c9324ef58f2e3bd2856c55115fa2be431c8d8d27f941560da89b4a0131cf45764ef58e2a13dc77a4f79a0521e5c7354f5f8fde01842868f790fca4fec72487831ff21c5c0f981fb1ebe4b4c81180730722103c732808b01ba069a7afc4d11deb11942819041131934ae2cc8aae90e31e2c94087168a1b2c6c58f87ef00c221c4286879f16322c9c56987e114d227842da87a50aa22ca433f87b30f4e2c8c3c193fb1c923fe43b387691a2a2a2c225892f030634ac05285a3015624843948d8905ce22c2286c50d136e2c7c6a387e116513b8e61c826e8a1b2c64438892515a62c7c3cf8b270c721432770c2e315fd3b4631d8ec983661b2a73dc8032506201271cc4091cf50ac671c814f056139ee0a6921d01221ac471f93709ca7101c2048a8a9c7f136492f4e398f8209a499f84d90edd21c63f7806110e237367f086570cb242dc650880490e32b4c5938b1b0fc22ca458c8b210fde01841b98b1f0b6a18e46e689e114d23ef464c8f37032621c44aa4dcd8aa216d445d89e1145229a47de8c991a8e0abc6e688e89c1f205440883dd0f4a3a7a6e6c67f0aa216d4391815e9b27135c970935c9a571364135808a8093012434e86990fca0d9434d85270fea4d2436a86d31a560b5c21482c50fa934ae3e184111cf531c607d91d493cb012434c87e518e2012434c852727d6012434c85270d3619d42a889e51a561bac5998af7246e2ffc6b84d2b8aa232ac95049e596ee455459d8aff0dd62792638c5271b9923ce479847f15ae2b6402486990cea1f9499d8c7120a62b84379930491e7012423f869915be4cec82a447f88fe23cc5684b8d95d2166454d48f3809223cc34c85270db62c0a479c0490d322c3429393c288ff2b4c23f80490d361a6472985278be215343fa9011207511fe58d94171632012434d86750fca2ca42a88cab15d5018607e8061168e2d545718b6b170a15444798b81222611fc37586f316e62de48568b7f0c7234546c6892f1dc6204223fc06111e62e045aa8b11170a03f4571852722262dac6958ce3168e15445bf8cab0c722bec1ac901b036a24bc4da8b8d102a4ff407683dd16f20cf43c1909f08fd34ae5a38b8516e643445aa855111762dac5248a8914023ef440888151a5624bc6b6c7230b4534ae60f8c5b1d924b2a655c2eb1dc123ce2938061170a03f45718b55162223cc65586f31a562de268ac639183e316c68a80a49a571ed49fd93331a8225ea655ccab168e2dac58888f319c22dfc31c855105d622c466e8921089615e40648b11168e1544175891b118e1c6438a81f90f2e2b24867820f06362ab419f8d2a91e723cc655c7e915f523ce67182eb16e61bac5a3855116d62dfc31c8cdd08aa2cdc4798bd78e6e2b22479cb4716d62dfc31c855105d622c4490857901920d8c16f917111e64f742a486751c7d23ce2a8859f9a5a2ab2293c061164906567778ac880c3065407e88f30a4e364c02486eb0de61f842cf8b7516f60d94030489d8ed210d438b459f81fa065429388f30fc21bac6c987d9009219d444e87e50b3d22765838b0b240a2c546b68b0c8b3f03f40ca852711e6167c3f086eb06ca364c3ed87d9009219d46558dbb0fea16cc44e8b5924222bc46c68d70913b012433a889c94972bfc5668ab12826083c1a380f7149522761b287f50b662f5c51e89f514fa2dbc57a8aa7158622ec1f18d71068e22725ebc63917ae36341ce83a7063603242bc8921183e2494193895313523f04a098f5f17261d4a655cb5115ee2ddc5b383e30b6a32644db887d1abe2aa22cfc7e10dd60d940249123168601863c193fb0e2a1adc9a4846b0356433c030452791e61f8465580490cea149c583911d16162c4c9028b150b3e35b658285b506ca1fd46c693fd1a8e205458787a507ba1e0c9a48e7b094e1c522cfcb0d1b764f3a293c7e500921f8470786b70a6a149c2cf8cab0cea35b45ac8b4f16ae2bc46b889b50f9a316c3b88d689adb32ac024859f0cea15446b68e389cf70d943e68797276a32c26b6c59f1c1e01243f08a5308221adc29a85270a620d9433a8dbb0fea389c3e682dd0b66401c6b68505073a4ecc0394e0f8b3e1f846558365009219d40d5819f0fca10941ce8e0f16b22d5c9088af1282a1ffa707c0490cea15447078e3996da2bf42da8d2d155d383e02486750fea16cc6b6c55117ae2bd46968aa697af154431c87ff1352268c4d6892510fa305c4ab8d511ebe504c36581131cf5)))) (q (q (q (ReplayFast.packedGroup 6 0x33dc04a8545081e360c32791851962384414382910725360e37292bf0c3533de011915522c247548fb912f19ee192c32791851b223c3a67bcbcb19ee360c0f981fb24f2023267bd0230776152c67b51f79fd62a2c9fa93b7028e32c45f387151306269c8ad83930c321b6487851d58046014c54582d51946459c32781470c35459e16a8cb100e608d40fb8db3047d4586724878322b64b8c67784710a964af28aac023029a4eda897c96d22571cf47ab42cf859e4c2288cc2630f1a1db2886c1a10c3542b616c81f720ab014c122504da2b640ae9c487151e4713ec03940a385c6028a787c1fb24b538fe71f814d24ea48740454e3f8122024c71f4ef581aa0c3a770c96d1eae1d0c9a74e7b85861dba075c14f002e031c0758d30976b27f45228a85176937064fc8a4115022ed26ddc5330f9936e65728afd05c62b9457e8aaf1b470d0c6c24d9385aa086c1214d83982a051c698d313073134ae1ce8c56989f1f5c3e682b905c1292e39e8ad4930f196465049478ee62b8240bc20127c91e4639a8aa880471f8c01144658c42413430d40eb82f603aa1edcacf15f22a646a58c551b090e4614c83da871b141423b41e98e6e251a0d3c7911cf5008e3f081e9034e1fbc030838d07222b6470583b106ca493418d8a4b1c1627044c3912b004635bc0ff878917650e460f48b4f16b2069c6718b5724220e345a886eb167a28d453a89ed07222d4c3aa87732132365c4d489ab13461a143418925117a25d460b87e50eb6204c5518af1054e03541a18d17173630847a2439183d2069c1c68b510fde01844c38db8871b07a40d387ef00c2338440b8e0b07620d940f981fb0fca49341c69265215e053c3cb802308ca1c521c6c1fb03e64fec724878321c60e441c6808a902f07a45ac81a719c22d5c59e92110fde018456c87e515e20b8c40b8755215a2afc1a0820f154603545fe839d19f60f746274cfb9b06204a627c393072a269c0a38be697fb3c8c3ff48e19fb2345a40bd3fb1c921e0c8158ff90e2e367c87189a71c0a0fd40a692508b37166c61b41e98fc207a40d383650fde01841d8831b249a382c470881714972604073839893032ff46b7481786ca0ec418d8e0b01ce0e644c38d6e83d31f840f481a719c623843f7806106e61f9440b8ec30aa2260456e89f514fa2d9c5b78b6916da4f3457a87a720fa0b8c2d98985115e1f7c45888c7125e25d4420892117c647dc55384e3068603dc6af80a3178a392c1bc85a907520f4a4c0c5511d86260431c8a4b15ce2bfc17188b112424fda525c6390aa219fc6958cfb0f4e34c24c4cc4f16cd261e67182df06d236ec9ee90cd0c3601b41d9814d038210aa0f4c8e1034e1fbc03081e9102f215c89841e991c2069c3f78061102e2d9c9e58ce305be0da46dd93dd1796358c4c390cd04d607a43c49252902f1f9447081a719c61fbc03083731302205c4c48a4b0cfe3c3a525c6390dd6205c2da85511a56292ca0882e31e8e22c44598a55142a24844d184ea9a57297450e8ae7159e3704497887d183e316c2754a4b9dc2292a67dcd47136e249445982e32709262631c8adf15ee2ddc33f8f471551205e67182df06d236ec9ee8bcb1ac6364c866861b00e21e241d9814d258a4bbc3e78ff9262a4d3c1ee88eb012e1e9433f8fbd102d26065728b75140a445c5468afd155e045e17185510b3224bc196811691c3069c3f7806119c234ac70583b106ca07cc0fd87e50fc249344709265215e053c3cb8cfb0e2a1f34232808f0f8523863fa81fb03e64fec724878308960e4447087cd0f4a26244c08da31a8e26dc49280a5131e0e34a024da3930e0e3448e498193020e3498a498993120e347794d2b8fc2069c3f28ce10fde018477a90ad1a562d0456b8b45157a2d2c577925705c64ff41a0867f136e0b246bf8967142e30da695c7e50aa234ac56e8b691586427457a82e3130a0d044638d6b01ee2a9a695c7e51a5641542da87e51b462b9c5708a970cfe03dc6574da385c618e42da85511a2a3634463892f221a19fc5668ab10682368a886d1f927fa504a856c1a719c236ec9dc50558b6a1f948568afe9a571544572911716f62bf417186f311de23c46954ef58fca33849fd8e490f06112c7fc87172056367c4d38e0508c242ec824910d22323bd4a029055131d446648e9055130d3bd62a887830e2e269c3b487a503b23bd431c80a51242305c6a38ae7159a2ac417193d2a21b3bcc4c4905587ea4b6a815c2df27e63c043eb4ef58b6a15443c187171ff24fec57e8aff249e262c33f8d8d07ea05346a38e0f24c61e9481a4d3195563d1c57c4caf9a62352a286c621028e19ca0d3c1a71635081e49288b30aee0bbc1768206872311941c892d2834f3bd465791310fc232bc77a850d2792069c74193cd164218e490c87fb1346305c78793fd164532be3f08caf163140a64d78710995f14349e481a706ce3bd458f85511d8616d48148caf164d40a62da9028995f18e40da89b5165232bc3918d46a05340a490c8b26a05315447618b6716ee2dd49d2863920aa351a0d3c7ef00c214344e087e1034d27061359155221a1edc00c814d073240ac81141a78a1a4f2477a87ef00c21f948aa91191382053c8b0912b0126069c06e9029225e4c9c1ca82e127be459a814d15522c2024c0d380c91dca40a418c84d1073a) (ReplayFast.packedGroup 6 0x195416e937d19624a924c6d219131a1f845c79163214e195489c9199135231e43f8833f00a64afc7e48cb103f61c74909831ca57f0b6c0fa8244a333429c31190d1233144e68b186532271356629c8d58a433458c32987e1171e194485386550c46412416e87e922724df43b88cb10ff626a463c9218a0931ce458b498d82e2458c8538651131a0fdc16e88230f76153c94a87d6931b458c95f8651214e05c4952936f08ce3e244c6814f11e64e3431085230fa20a1c1489048a57f458c95f90a6a59b014c11f52bfa7124a928b1c7e722c61f8492b925aa4c732f4580516382e2186c30c814722c6496a927c8232056493a8b1cf8f22c6489c6588f88a49f1eec9314f8b9f16186a8ffc2d123fd05c634d86af02e219442a790a70caa1f84358924f12f62cdc3de82d10fa249e66589278a49f1a6c3578171214e493c3de82d11bd1086e10d922c82e31a6c35886af0fc205c44bd9283164905c634d86b10d5e05c4872d283249905c63f090e526161aac34d8b8f254a49ac909910508ce11bc35886af249a1a6c357854f257e1dc46588713028a02349668171063d4b3689c933d0fe20cfc759821705aa08f295fc7bd0f994af63998b70a54b1ccc934c739166543963f0926921ca4a8693c8b36a5071ef416b8de8a5031cd459b52798e6a2dca934d26921cb206c34d86af1e021f343cb8cb1028e497c87252698d5e1a6c40d8de90d62321416a924ca4c71ef48e5525f8d5e051c0bd861f1a62475426e525b8fc249aa899c2db048a0a5c3e84265803209948998392a4af484c2fc858ca49f1ac4357924d8e7225b20a5c14b08c948b686487f0a4331fc4952873f2325484662d9199164d47fe2a787d0a3ef2de45b9877316fd2f2e45e93371601160e00f814f26e204445e58583018d043e204814d021d44fe89f858921ee49a493a51d58d5e1ac400d4e4181ee39045cf8d6aa32b005c00d8040a2cf46cc2c651619f1e1dba8aac36725ed43968ff8590a0ef35740724deda4fa01ca508cded14212e365838b05223a2e32269c6210c3205cc269506ba55a1d826cecd9d102111de28184769e2b35bc1cc4ee39dc60e6a770c5f1096641f40284dd196964fdc5ac4d9184c61e243b448f3829e23cc5e548c980de2322479d3671b21070e3ac92ad1025043e08781c3035911fe56f82e315ed11d623a84ac846f1f8402441058a5612b2024c7e3002b008c3f780150092041423f8c9f11e5012601180150be201243fa854d06ca4cec34c8443082e08da64fc36513a508ee2f892cc846f17c483e931b21762a4c1c98147134e01cc94a87168093008c00a85f10a9a1fd43f282370092149c34c906a846f327c34e819d0dcd01260248023002a17c43fa8feb0a9a08dc6e886990d3a40ec9fa823b15161f543eb82bf1e3a0e441c942379ba21a6434e82370f3232c48c281471e3605dc1ca4049804600543f2854d0092374434e8c9f875e327c2074049804600542f887f51fd615340248dd10d3240ec9fa823b15161ee43ea4e3d80a212d270ec7170e2a07cc0fd846b215d382e379875a93cb26dc43e818196322c6c5758a9d00cb15442cc40498d3a38fa00ac0230fde0054082847f11e601244f293e8802b008c00a80651c160ec41b2831b01d60fc40c0805301ce0e6478a8d6e83030ec470581f303f6039c8c292650c3e456c72440eb81ce2e92032c015004601941fa83f107e6367c01180531e2a03ac34c8cf70a5e06047088799196246140de89fe81d703aca024cf78a8a1a643ea82dd0832461437240eb929a438c4b6828513163d5c07b85bb01aa0d0c02582e3041e004a032c023002a03ac6cf82d70046019465182bf21760e4a075c02301d6005467b8d9f81d2321267bc0230fca014c78a8d9f0f861a6429781811946384485d84919c4a32c20c0c2dd230a1862075c015004601940748feb0fca03ac93a8181021e387477085450faa1f3416e91850f4649e42648490830303ac71f8ee10a8a33dc3e640eb8d321a7477040e980a638f2032c0230fca014c78a80e90a9642ec07580650e2d03ae2a590bb0f3232c43e59185037a051c6ae818081d31f543e682dd0f2e32c48c290bb037a051c0c086e5255e03a484a869901d53c561b490e520f93c3e40a89310ff9360e1348bb6892312448ca4cf7a816397a00ac0151eb9332614b82009527405c30d43db95262b9a00ac0230fca33dc34c869d002a44bc1ed8cc9075e0adc15e8ca30f9e1e6483b4cc99b06051c0738cb1247601cc2a58cc91945360e1ca839b20460acc65143db8d3a4fd436983db075e327e15b87d487b73fac1ed814717ce260c03243db993e0e6c32782650c3e456c78a4015804633dc34e869900a62a2c16a8ca322ce051c00a82bb873a34c200ac0231fd61f9467b869d0d32014c9f38a8b1b060b546519167028e193c33a83db05760ebc8858235048608fc3b8833f03b2005430f84b722a90aee0118feb0fca33dc33a805327ce1a7434c8a8b1b060f6c16a8ca322ce051c3278f0f0ee2187c1cd84b722b60aec38c824303b20cfc00a915596321f6c8aa82e3152e2b6457080f70b7632ba8aacaf115da2be491b87a70eb225c449743db96962d6457f8ae71a362ac200acb2716320f6c8aa8ad9002a2a8a8aaca9d1a362b4a787c235057e0e6a6c1c7831ff133de3f2802322aa)) (q (ReplayFast.packedGroup 6 0x1f9c50f840b19621c740ec81f722e63c7c9068bcb1351096610e90a705a2195407293730f7a1f840b8930b080e1fa49c48e691fda260c3e8836d227e12ac1228fc9164908767c580e582e21abc35880e5002e1ef412c8de7043a03841bb90a705a242843e7437788d244148209167028a01cc1688d771d35087635786b101ca005c3de821d0caa429c1688e8b0fc205c412c821d0fd2188c23686ab261641da169c733170d087635786b101ca005c0b8825908d244140a2807305a208746f387bd22ce129c3ea425981ca096416992b301c2429c850938e85a7039412c86af0d62005c3de82d30caa429c658831385a21f3a169c1710f7a007c00e821d0b22037c8d98cb109ba1c74038854921ae07f212cc0e50d56096495980e10c26031c3f48e7e84b31abc35880e5002e1ef412c8655214e0b4474582590c461aac98587e1143e0dda12cc6af0d62039400b87bd003e087412c82d70a0213745dc42598d5e03943588017043a1f843558a1f261616448d984b70fd20b4a10ec01f261605c40a79041080e0e5426e854909f6467c46440e58d621abc0b887e1062611b475b8171062611a422f846d01ca1ac435786ab26161f843de808d04ca484c6d68623214e0b440f7825922b2087483b4dad8d5e1ac40b8846908be023413292131bce11b498587e1220a1fa46f58fa522ce46bc78e831b094e07ac8cf83708627039435886af02e249f418991d50032011c8ca84af0a9201cc6d686af0d621f8475b431381ca49f40b8831306f732c4653431381ca49f435881c10d561f8450f930b0626188c85382d106ee0ffc1e1842686ef1fa4205431381ca49f435881c10b2248f416b83ff08520c4c21342d396422c9491690c91326264462d897117562c8c5938b010ee61bb4699875f15d62c6c54e837b06ed039635886af02e21f84072846d05a63ade8e58dd285a705c4072845f08da1f8498586ab0f7a023475b8623214e0b4412c821d20ee0ffc1698272a0ef287c205d211132648b4592421d881608741634eb78f7a03946f3817108d211b49858eb705ae0ffc3ea87cf094e1e8c94a91669d6f03940b8846d247909ce7e48eb681cb1ac435786ab0cea05c43f082731ba6475448e8019050a288c0239195095e14e42a4894d09ba344c4cd89570d8e188c30f80e502de1642139c6af02e248e483f8ca70e3238149c485b30ee232c48538591179e187c26e802103fa0b5413983ff20ed09ce35790a70b222f3c30f84dd00421f84985925f04e64864592924f164d48663de840b2431493e5c4920b11ed48e63de92390caa429c168923d1d170ffc3e78fed1d16109a91ec7e1238d48e63f080e50b22471c16b83ff1ab9486616a92389aef0a6414b8d76848308fc12082d906d947ce8f99290a1433fb485051ff96ae2abc5728afd06a248f28f7c09309ae3d9a8e3cb210e662c9283ad1d120ea2a5a505c591019225344d28e971416157421c8a17090a06c45cf51bd8a56111c232415180de13340458150a1cb07cc38d4e69880e4c322c1c1710bc200742c14e398812053461c4be98e763d5a1bbc377178926be4d78be9205d09968118264988b13bc27486c6972b2c4c9888ae484c3014425740e581ca16420b8cb9502e21ed490c826121ca1f843248c45275e2ea46b191b126fe25ec8d1878323dd2e560b887b524322e543c193fb1e021da438b87d105670acc21a4b9582e243943da8b95012646c432a86511cbe153c3e64b958fc209840b887b5172a195485386511cbe50248ff897a972b05c48729219249d22761ff87c11045134e71c897a84c343940b882610c9231145d48d630c3213443da91b12332493c3c191ef1139098687281710f6a486492b826109a61e0c9fd8e4921a239a438b8769172a4a448f7843484c3024c8d88655214e194472f82610a9e1f441438291051e2ecc6bb808a89a7495c90c81710f6a43949278655214e397c8e38261012a135c269808f0ed6038421a91bca38f05c48729219249e195472f90a7238e472a8d8cd630c32186c26881411cbe46c292bc1710f6a4864952878327f63c0438b87690fa210d416a89a6a38f471c0b8524f9ac6468c99c521982e243943da91999b224b5a7a7c1fb1e9d43968cc869b0d5e1f8487292831ba5237637a88dca1cb466434d86b10d5e43928fec24723f947ee8fd8388a3331f840b886af0d361ed482491991ba522d67c784730ed613f445a5199966e1cf439a8ac916e60b543c18f010fa1458e3f4898aa2730a1c3e848b585661f420b8c171116a192430c8c450fc244e48b18b3726e648648cc87bb237e207439e936d0b223e2c564854b25f619b28b1c8b5227205c43248619188a4dcc8b191990f7646fc9b5936d2672152c3e48141080201cc21383c31f154666324861926fe208c67b8c6aa2c70fdc0a6814723d6493a89cc7e120922c9273ac739166922d63f388b49b5b07ec4c6c7990e3922d63f0898d166e05c48cc9219116a44e4853865105ba4df414b8dad22c522d64c687e123322cdc57188b50caa429c32882dd24f24df245ac7e1131a05c473a919924322c445bf86190c36496c09891d9237e31ac1ee8523116a3f7290cc7e126e60fdc41187bb25b946663f0898d1649458e39e8ac8a273495c9354e7582e24e624c6c7e713192e3e16c8e74931b458c328898d214e) (ReplayFast.packedGroup 6 0x1abc355806706da01843de82d70a021f3c85d9295244a4b621b6c0670d562e1408283ff0cea23cc5a78ce30f7a0b5c5ab85010f9e1f543b889f70a720cfc1b687f091e71aac0338b85020a0ffc14e867519c61ef416b87e90a021f3c3ea87710a7223cc4fb833f0fe2266c4ed895716d2485c36349f7884610a485d90cf053205dc1ec49db8aa2264c4c8899b183e0c9c4ab8c751fea3f0477492c913060db457a93511309260e2a88b6d15fa121436386cf1abe03ec31d888c91e72d045a48aef06da1fc4399833f06924a8c5a18583a13e2af21b6c9931336316c4ab87fd0d9e0e7478c42d39fea1e4c365410580ce08dc3558b1b0d56019c0828061170a19d42c182d316320db40c6833f0e661cec10dcb2115720b540fc821b04790db64c98991133631e410e832712ae3fd49648b23090a307c63a803f0aa20a74379891b163e0db431c86cb1bf635443c9c187022622321b6c0b7053a2c4c1788d8901ea2aba169c0670b061aac0828061163215441b689931322316c1698b69161e2b842508b7a85a71bcc5ca82d30c2718e490645838d56019c0828061170a4f243f48b890fe22c8c033810527922c642a889910de62c049888ad285a72b749888b0a820b2c943558105163509963998b50820b0b4c082826528050e463998b4284cb1ac43578e0521a20994857410580ce2c641b680670cea1aac5c28b190aa20b4c24a829d132626444cd8c1f064e255c7748ff51f824b2458f81050c72029436386cb188a143c29f81870f2504160828b2685a7019c35582d307210c4e39c8b3085a72c94355837705a60c4c1b9806727920bd43558b850cea160c5c287e92459160e2a889931322266c63c8c1f18b60c9c4ab8c7501ca46b49648639014a37ec3ff87fb188a42aa169c06705a50c4e355806706260e46824806086272c9403386ab05a60ddc189836d831a1fa45c443138626019c08286750d560b4c5c2899313220c9c1b680e486ef1ce4596436d8d5619d42a88d1523590c4e95292a0820b101c0828fe085a7385c5a3421d93220c9c7748b1a82e331749a941059776184c5ed40e596822cc491b8b4e80cf05c4033869b24ed019e07287b500ce19548538e5f07220412033c21d06261f840b880e525a21ed45d4861b236225ec0338dcb05a6433c6618be880cf03945d487e1043a0c4c3da91b126163bcc00c861b02622fec6b1828505a6208c1ee83f700ce421c81a87711fb90b4e0728ba9043a0c4c3da91b1151508760b880e525a2087432a836c84b30b4c3f8421d843a0c4c9b98258843b05c41bb831326e6087229bc73316190dde07282b101224ce4189c7e101ca1ed433a86ab0d5e1ac408283131ba6475400b891d0032438c04b88eb14460ddc32a90a71cbe0e4616e87ce86ef05c418987e913164b441bb8285129a0d2c3f8899117560c9c4d28e970fba156c2ae8485142e2f145cf83dd07c24b4c84343778fd2262c0b883450fe226444cd8bab064e323c1bb834514150c4e0b892d10f6a0b5c1ff83130faa19546ae8591094e16321bbc46d23950c4e72f831300e50db672f91ec820b041412cc7e1164904160b88105043b11b4a0141058fc2039472491c681cb4c2c0b880e5020a08749b9825908da117c2348537219e160c30c86210caa429c16e8cd506ee4dac8b5842684b3039410e9373020a1f840b8930b24fa1f9c50f82590c46429c32882dd078633541c8836d1a921e942008427084606bc0cc83632712188402891bd095e14e47e48b7916d62dcc5bf86d11a12254a1c8c3c307ee38e4168cdc3084d0966072821d02e204143f3927d0c32186c6e5825926c60b448678ffe85a3152427d93230fae12bc16f805084b305c49b983f7076205344a78823084e499c02887bb0f92276a10ec7e9043a05c416887e1261611b412c42d1843a429c32a810505a232c49c742d18fd21f84985821d04b3188c168421d8fc205c410e810524fa039430c902b2479041607287e102e24c2c082846d08be11a412c93730fd214dc2c186190c42188c32a90a705ba33548ce936b06ee45b4999808b0852109c3d2833f0fce431c14a81d70406287c1c88b7915c62dcc5bf8b55155a2bec68480f71193231c6b54583a37e31ac2a18cd50f9a0b743d1453782e211a485d83f723b2186431090a705ba466a12cc7e102e2041410ec46d238d041607287e126160964082821d0fd20db43d287bb1f16188c32a90a70ca20b746a484010fce4e240c190531d86287c1c88a0115122de45b58ae316222dcc5bf8b5523ee2ab457d8d090746407c07b8343118e24bc5f0855b0aba0de472082511b110e468e1839108171fc439991928723264c4cd8c5b12ae1fec3ff92ed0ee20e743eb89f7084d0db60b8933326721954853865105ba33546a4421d843a429c9c4836c86ef052c6a4436d843a188c3f4930b0fc20b463f39076821f1ccc6898aa8820b0394087810507ee3e2c32a90a705ba0ecc71c9106821f05c49b78ca6820b0964072821d0caa1fa43f3810505a21eec0878a8a85a31f840b880e5043a1fa4082865104b24c2c168836c820b4c2c0b8858302090db61b690a70caa2a2c13990f70a860b6c89987d1094a0e4414685370c2a0e62082c8f3029e041431042d1829a102480b41058a86041212cc7e1261603949b9821d0c46195485382590fd2))) (q (q (ReplayFast.packedGroup 6 0x102477985450f761f543e682930a1b461430c8be10c351026030869b08120534549864b0c35086e030869b0fd21f9c28680610d36086c9b98b228437019c030869b04361e4c9b987bd10460adc3ea854d0d62173c2dc8b2c8d632c6c9168aeb080f15444c9898505d64e0210dc0610d36101c10d446580c21a6c6a6433b8dda2c82030c067046e018210ed17f1829054600b84651ece005c0a884dc834f1e643e840618fce01820b8d20d164d04169978aa10b962a9a030c067034e018419d8171020a08740d387bf0d611e7e547823c8d63135c9bc876f23de0074136440b8276071c1c4433b8fd2019c082821d02e2069c205879f0d622074479833b0802421c48e898b20621cec8388f5713070d8c84f48f3820a4ddc8f4481da80a10048f4479f8d62019c2058b851636019c58c8b2711e62c7a358c21d28060cec20091ca867705c408291e8834f05c410e810500ce0cec0d384d30f7e135c5d386211eb2051c5e08072867705c4082833b103a1ac426b91890edd1ac619d83f71ca50cee0b8833b0f7e38ec5d48fed17824b1219dc40b020a05c4033821d0f6a38fc7798bb704c6433419d8bc10ce5102e99a817180ce05c403081710d62087408283f710461eec66a897a82e31fa435880670f3e2e1410e840b13062cf45a78b5715e22d4c583903115b205c44c08ebe82e32d440b88d489307102c3cf86b100ce2e1410e85fd183615446708a23170e2da457c8b0f20622b844c08ac706921fc44c18992970f15445c387f10de61cec5e88af5156a2ba44c09407159d2f46379855117a2260494c8ac305d618e48228cc519b92f461a58345152d2e560e88224970f15444c989911336307c62d897117a20c9c4ab8c75014a18e498089c3201e1fec3ff87790ef6059c415805f122624343798985170e2e546ec902f173642ac12787ab0ec1288e7618d491326246c5118af905d62c3a6a4c7f11a831ccc8b24a2398b6288c48d9099275133865bd8afd16261bcc175901d06920d143998acb15ca26045ba4c1b820a08740338b49160a1ccc5a187c11e9a260616f83631836406c11247c180ce2b5c95183a30fe2402c4c9873b0ee2316c1968abd206a1ffc5f8862303b218648df871c88171ac410e810507ee102c41187bb19aa438a205c067020a2e143cf86b118e20fdc93a821d19c2350441187bb1a92102c3e0871488170fdc41187a500ce102c1d88ba50726051c4c092149a93019c63586210c32051c79a440b8c721544761840b1326307c8078c5b123635243ff82ff15c1352648d8d0908fd35061fb821d020a208c3dd8cd5123933861fb821d020a208c3dd8ef319ab05345498465099a1882638c8571e992f2e1a28bca97f704ec1c446b18d622c924edc35b213d1ac63f480670f3e1ac45918b1b170a2c642a89403164e1bcc58f8aeb160218e44ed82eb0ee24c0c66e938b246a112c5f4c1f90e391ac658d86b115d523ce68a899324591ac60338b850f3e23cc1b98b1f164e2c8c3798639219229a44f0818d2606264c1718c1f18b61ffc3fd900d0d612f860a393688f3f338c3f4879e972b26441938681172a48dc29f4bdb851209ba3cfcb2517b61e7c95e4bdb97b61e7c1324bdb9b9a2f6a5c4cb8917c12f6e4798bdb0de64f245f0d05320392f6e9e48b88970f12145c34bd18de6288a5e5c2e320392e564cd895713220c9c3408ff5030e1b3a4e1c03f0076270c51a4b878cfa3ba2511cb4f16162bd42a8935a843b019c11b821c93b72c9c57582eb208a2c6a4c3cb050b962c2a10ec21d020a4dcc37fc7e716350876082821d0a1b4dcc592421d8b2a019c10e8b85020a143437f87930aa24dcc3f48b27163e261c9168993183e276c0528a0b8f062f424edcb2314ae2baa4c3d3731601260e2a88d1516162da452b8af48f274dcc58c450d80ce087404a81050562101c37f87930f821c5463585030a191f066588797028e2a4a3c9c0950c3618640a38c6b20551bfe082937328051ac63bc90aa8d5f2f9c355c1f700e514863409026843b04143de821b056e1f3c4c38dfc84371ef4411410580ce08dc35886af020a00648ea8017123a1aac87180670cea374c10d8ef325ca458c03394050b6a006400b8a7f15161ccc9a7821d0fe21cec1a28f57050a0b7c60d421d8b6a025c01b89931322266c60f8957014a3544363853906da0c9c5f7852112fe48dc10e436d8f6a3bea12cc7f10e760d147ab8e07050908762da85511326266c60f898512ae02941768c451dfd086e0828dd30d5e1ac45458ce12395041603382370fd2041415886ab00ce018410d821d1a82099210ec21d020a0ac4355806700c2086c37f83ff170a1f0414e86750aa20db416b8d410a021f3c3ea89f70a720cfc12c899113360c9c4ab8ee91fea3f0436386391305143e31c8551132626444cd8c79183e0c9c4ab8dfb1aa23ba47fa8fc10d8e1b2c287879286db041415886ab00ce018410d87331a822d9a169c5511326264448d83270dee3ba46388ff4843b019c08282b104361aac0308d410721086e03386ab170a0414158829d0cea01841b688f3163e2c6c5808b270aa20874399821b15a6362ca03421d964e2c7c31c8a291636264c4c8899b18f2087460f832712ae37ec24282d31aa123ce0338b1884371ccc3f8873b067e086a1b6d335020b019c11b810507fe) (ReplayFast.packedGroup 6 0x6c00b80470082090c11f8363249a153425787d70e263322460c01b0032005c0208a7f048608fc19f836306be0764142898b129a0b8c6c2485385ca156409b80f10196056442988c090c3277c344886092732494765404995161f8402441e98c4a19dc7a34049809238644b6404994fe006c00c8017008231040f482850fc6438c1b287f521da24e477987e51316011c70a85ef123a25344c78a110092103475585991a2a24ba70cca7f0036006400b8041188244aa0f4d12f21da07a411b8f090032006c00b898f0fca262c02380411c2a247435a894d0c4a00c487185e924a907a67ab80190036005c39e896d056207a270ac5f11d8915ce2b9830c9c0316cc00c801b002e011c0208e1512f61ccc39c8e009c2b1f8c70a896d0b66006400d8017008e0104259854d123a438c2e0894c9c2b1f8c87185c5129938069a7896d096212cc236854d131e172c48e4dfd8fe22a2c4a1c33f0036006400b804114fe1cec61f89429bd72f3c6edc3650fe9374e60c93fc813338bc04c86069b9b156c37c891a9b5b32643f590e2972b2e5412244fd89fa140c3724d8b98f248b26bbcb4b0c722e0a6b1cf65102135361ce858a9a931f741a8830a9a130f1c6d441bfa076024c75086e10dce05e40df45278fc617c42a6852713a602541b2901121d633de29984b28e073fb438b46b186c64bda226c0610fd22bca06cca7900c22a42058cc5b183e154c2c587fb0aee0a0c0b384f1109220d402f886b11f225f422680b101b20bfc67b86b1123502c600580b10e05113660f85530aee13c448c8455089a1e0467b80d9016202bc48d874f1d7133de60f857709e23e3434d882499c3002c0578eb91ffa145c2624cd58cfe19dc57f806115e533162f687f498a317b442f4c1b928226a44db86070c121d4c5494c159d1e2e0a606cb4f16ae18a45a64be19fc20ef44028ca122fe05cc78a4bd1969e15445a04bc1981a0184206433b86762c8a1d7c3990726068c1d74b8787ba0e4c5d8440d970e103459e4bb1a4ba2c025d4ce9315f90cde753917b066d2e9e70f8b8297132d745b1877316bd28be5178b4c970f103470a4b85964e18bc58c487f90fe04ba2a0c6990a821b82549c7fb0ffe139c0ae90aa951f38045804a2ba38201ca511c0f70b8227224c0cb4b0aa608dc5b248f3841e35aa44ec1fb00e51f060ec83108c5718ac7644793885e121a35bcf4316c62db43128b488d671a7c86c43bf900a200c1df8df08d631bc437c87808d3711f417387810b071bec48d452988f2376a286cb15160e2ba45858ad11ce22a6a269ca8f1cf506a60d484658d66018435b4409881a10242bc440d8aa615445a644099e8618945b143dfa19e43f403943498a5214d437342d98162059c5d842b786ca3a62158c5ef20fd02b607e8715012a0ae405687cc81fb1c5470887d7015b129c78040698ab202b2033cb1b0b722c62030c067046e018434d806925520d2415b80610d3601a43f3806708ca0ac407e8ae3275e4e4c44e82d912f50d2615b8b2485630adc03482b109a50ade03480610d364aa403487e900c21a6c3f38067056e22743da91e926660fdca0290e307be16e46a48ef913210ade03487e900c21a6c1a480670f6a208c1ef840926f6103415b87d50a9a4a92204c78914561f3a1a4c0610d361ed46c892ea85b3018434d937b0376227403390cf084e0b6414782870526481c8928bb30182039c0d6421b83f61c5a034c0610d3601a43dd87e91046086c67b914a8437018434d80690f76208c2a2821b07ee43ac03487bb00c2151428682db0fa905461238e0a80d31f9c034821b12f61024033806101fa2b8c592939303763124564873d0e6e2cdc5b9854d1c0a43449a1807280d3018434d806902a21eec67b882282db03dc19a87270b5105460b680610d364d14034c7e70d6205b410d806102a22d4c40e87e915f22c8c20081bb00d20cfc1a4842905be2b1a034cb2300d2101e39d8ac680d3207403081bb08022c3c3f48af905d6019c5a2869b18924bd45708aab006603dc311806926da153459a415182da086c0a88b1b1d7e438c03081bb08021a6c16f84270e72101c596415182da086c0a886b0880f15343c9425983ee2f9a0a8c06700c21a6c3f481511446160c20081bb26661e9420386f304b20cfc21487c905ba4e6a12cc0610d36063480e899320a60bac62d89711a1223cc57b877121a21c548c28258880f101c19f8c512531101e3798ae900c21a6c0c6901d1326101c8298d090a9a2c349b690d123090546030869b003600640a8458380ce2c14a0293330f4a386403387c10fe2352439d833f0b064a8a3e0c06700c21a6c4c9873b1a122af45a189810f81288e5808b1915d60bac379901d17120cfc91a909f280509668f5861882db1f9c12c821b081205b440e450d80c21a6c286425982da086c03387e90812438ca029163151616e4511899304b23522511c0610d36086c2048a8b07ee208c3d286b100ce006ca0290e30aa21bcc8b18c5b12e2261439988f305c64d3c3b882851c3a1c549cb847082db018434d85450f761f343ea8293230a1b9430c861b02da4da24bfc7790ef62132479c0610d3649ea40ec01b002e00644bf47bf95720d4c54e46b18fce1ac23c9d36d1fda1f5a358c21b08ca019c35887e916ae2d246708b268d63086c23280610d36)) (q (ReplayFast.packedGroup 6 0x1ad403983cf185e42dc1488bb10fae1f3c3d28fdf0cba193436c854d081a1fd41ed838f136e20646f18d1d9f022d721c7d053071d0ad615a82250f86008468e4fdf8f9e1e943f290530fc22ec43f1937d1fbe19ac75485ef0fea163c19f83db019220644db88bd06162b4a7efd30b00451ad63ca86b49f4b2c1459e8aef224634b27b3caa115561bcc66e42b585860ad43e742e181fa0b8438b47a38a0e0a5c72f8cb10f453d9616b83ff08513d5e5638773158939ee2838fed1cf514f629e8ab29e6b197440548db8716236c3064ec195b23b0433f806115cd3cae7fb86089e3306ac23242e1815a0a3c1704f159be2200a06ec0dd01151e863d0821a92931a944a44f098a6a119277dc68910312526353801a91b7243c46d476b86a20d0c4a48b8085671f343e78545088a0acc3b54ef98f6e1ee400d4ef3a0f6302a764cc3b15cd0b2e04982ca9a7b0bac69e8ea69d8b1ccc5c04eb78ed214bc3b64eab8fc63b92749cbcf0729126e201849a98573a4c5738c2b169617bc9174e9b846e3aa2615c565046e15943f18e9315ce506c6158b6f16ca3aa431287e518753a4e1b380970fc62c545ac87e50fea2ac457f85b30bde17c45e0823727ce3aa45bb86eb1a5930ae3f19114881f0e641c981a3081d0cee11b8669012e30ac58c87e5163e2b4c58e8aeb153a0b8c2a98ecb124224ac458884101460e7440287850f2a0cea2cccadd169e2a9c6728bbd0b3130ae11b866906d20edc71885070cd605e46154e8f9e8e2a92745c6791b3139ee1ca929502e601ca738c5ed1bfe16347cf80df81be022a734c5890b1a11a45e78e53a1760e526d1c2e31b45283e50790429c834c740e048918aa617442b88577138e034c06688909c7f09ac1cc4e3b8f660f944094e398c523f7c7174e1f95ea35c45854e1d8dea3caa70cc40107fe006a700c45f0959218e4318b55155a171459b4dffa12243726fec7170e2a07ec23780729b5f038c6d6c65f0b19041608291a69a8b43d45568b470ba22cda69ac7fb170534be2b8862f1a8934561fa8392857b421415e8cc987ea006a515cb8116aa21845b0488995620d2c57f408d947e45943f8408b811602320dbc889036d023e1b18e99219e28aa046c08f011a006a61fd0bb07ea109a5cac7e500a62e541214c3b97822d646e88bbd282530465a3862f16c12f8637286e30a9a17da5dcc99d25362e6a4f2c80d1d5227947224a8b96fe36745c048c58b8e231253fcc291ae1293e58382eb15e128462f58fa8931f2c642e98a9c931719e4727891d1f8d25ee39d8ab892db154c80f494d939e2ffc4ef49439652018458e493f8e9e181a49ed0a71771247640882af102923ae2df86ca91832bfc7db8af0907b171c3f8481d8f161ad640187150a063042282c0a315d50e3ea0b88b286bb14142c44155812605549d842cb812a103a10ec5890b1a14143364097877a201c04b821d0ca608da04bc3bd100a201c2838097003a0a146ff807317ea030c851428580da05f469a421d877a20144038507012e36bc1468df300e608740be81d31a69090660b88ed0409025e1de8805100e300463387a102e645fc0f9926480930d941b38ab906ba0cfc02483bd1b522f82024c181126e233454e8aeb163603dc58082eb1a5d011e3bd83a90ff9011632080418ef21fea01bcc450aed006e00c8f5700921cec4bd40199516005e00b801b003200dc1b1804114fe30fa01bc04912f6250c1428a11123a01244bd82cb21da380400d8019002e23ac04b80370fe2264c4c88c5b065a305c5d58047127a01144c582e3129a03cc35a893f04820ecc1db90bb073a3bcc26f830901461ff472b898f0ee20a04424838f103a212c409881107d21a0c42a438fa14e134496b861f0cea0e3c40887a50ed5090600d801700320b2c8768285008e01244bd8e010fe2264460b80451316253435a893f127a20f4120881d009225ec16590ed1c021fc44c88c1713260cb440982cb21da20441ee801b0032005c33a839304c60b7c96b88c1131d0906142894d107a006c00b8019059643b4023804912f638043f88991182e01144c586b5127e010453f874910260f741c9826f0512090241ec2cb21da20f43d3881c907b284448e804912f60b2c8768e010fe226445d58c17008a262c1718e510036005c00c80470d6a24fc4c98c5b127a03cc19688eb0082025c01b8a7f107a0f7416f8ce31de61ec411f8e5710aa076418483a91092137c962483d8f4a01244bd8e010fe226445d5833301de0cc40798c170036006400b88eb012e00dc40a8c0f0cea113c8549199131d1ad6024897b1c021fc44c88bab05c603cc60b899311ae0cb400d8019002e23ac01b8ba311520f8c25e8ea71ca2303c5cd883d114a220c4f182110716380c13d8254808b284448e82cb21da006c00c8017008a0f746d6404794222474024897b059643b470087f11322305c00d8019002e17f462986b507ba01144c58047129905967788069911a1b2a023c04912f638043f88991064e264c60f80190036005c02381651d9601a44c790e30b62178492642cb94222474024897b1c02006400d8017008e01040b28a7f00c2293c784898b05be090c11f833f06c6076439c8733050a25344b6934f18760b2c4c7846d096237f42f0899121c60c9c03442cb8c4a154c1654a1185be29fc024897b0032) (ReplayFast.packedGroup 6 0x1fc26250998c5e154c17a89dd14ca1ffc3fd877d2156059c0ae8579124223b47fe90878fc22c5434490858fc62c1a678c35f0845005e16f854d191a1f5c3c287950f3a32846789341037a14d47ad8427058a005a83dc64301a630ca83bc18d1326316c3208c4b09e21fea838c6852097062436550418d0a412a058cc1f016215c2818c191032e455a768c5e120fd04f6021813d018d21fe43f857885a716e416944098aca102236cc5c10db10b6601482d8916b1ee445a4eab8aca3aaa5f2c7ef0241054e02492fe829f00845f240e18b9a3b4200ac0610029022e070808a8287050c045413d827a022a0a4c1490115041e083808a8217053c04540c38186022a055c0ab0115007e00f8152803b0074085410d803a0432813caa1154a162c5575011958218bc55e5007970a2c727ffc1ed047936663448d989b7336e45a44ff78c522c9a7faca9d14462c6a7efcb1d0aa62c62163c269058d3e9e8f285a71a1603dc54f4fa58cbe39c27c0ca9d15720d1c5754f6782ee05d418f4ef387ba109276ccd7716dd3b5e31c8d169d9346948c5447788ee2c0a75ed1851de505160a2808a9d17406c6f4c0dd0635378e26c8467127927162a885b9138a06326e3c5510b7231fa6e1c0611a6238fc8c74c4b8b721544625818c8d6717943594dbd8fba172c2bc42938a0e10942118179052601ca287c5bf1322143c60b891c82d7058c0b588ea99d318a474540698cfe248460f8925182e31fc4a98dfb1bf22474034482f905e0c2266ad0a70b12163488284690cd931be11b85ed0fea08dc1b38a4e977731bc5b74ac586d241f416f85ef172a02546f44a4fa7763144324933093cb2a9c1a18af4896312c4575492995ea3354578414b829618848a390f68297007c049814a902f10ac211819d1b851b6636788391abd0b06160822288bb0f8c22e45c9819245f2282c9291d9512c684d8ad2895319e46a544a7897e42ca23bca9b0bae2c2a23acac10d122b3220dcebd0c0d0f6e3308c2e8797324c215438f96ba154c5a1438d9582154c55e433b8ab22cbc39e8ac0863b2bc42ac8af282ab46ac5a54117925e288a04bc09301221f0a024c117012e3284024880702ee371c1e590c11fc21e1435a81550b1a17bc64241558fca414c76187e117621f8c00a840d116626dc594838f1e36321208bc0970f0a01247f087e121821f9482986b50f3a201c6e381171d861f8c00a840d0fbe210465083cb073a2c6456985051539045e2c685ef0b221fcc0298fbf0042205a063c0c7011501263f08155012e1e746f98bbb0d6a1e1467887e300920cec16f87e50639012635a80970f0a1e746788bbb0fc63aa46f98ca102fa05cc7f687710fca01247548623022e36f4761840d1dee0e345b38b4311c22aa21c6d13111de258467287371529045e829847f06e60e541cc83dd048e44ec20d89fd150a2be45708b6916a62aac08b8b44863b279459442bd8802109a142c735165d040e58a82e515cd010e081804282ab025c650817d0f3a37cc5dd86b50f0a33c47f687e10fc63aa402481550faa1e9404b879d1be62eec3f1840d0d6a1e1467887e11d521f94650817d02f205cc7f686230f361dc41428c8507b60e3404a8533072a0e64165826f085600843f98474850b103475486b51d86188c19d82bd20a6172445988ef063a26dc478881924420f8c9a34155812e1e746f98bbb0fc6103435a878519e21f847548ec30fca32840be81791fda188c3cd8155050a17242a780950092321419d831d20a645bc13888b3084e2e1c4db838e88371e9c40c92ad1c150126024831a850b025c3ce8df317761f8c20686b50f0a33c43f08ea91d861f94650817d02e63fb431187710a860af41ed82850636008402887f3092612c21edc7e3081a1f8475487e5071a0e541cc8d3107ba091c00d83f522763b0c3f287e1071e26dc4da88b312e211fc1ed82e328210f6e57090590eb50e3e3f087e31d52482440c438d9d86414c45988ef136e25844788ee5270a2e348fc8ec906d70f8c8a442bd8c460cec6158ee5056a414c45988ef136e25844789385171a0f8c8a491f8856b0d9c18d41558fc6103467887e11d523b0c3f2817902e63fb4311844b071a33a4253854300421fd414283db02aa0dac19d89e482ab109c15e8ee50732414c7b38cdd1f49025e35a8803100a05fc3f087e50fc6025c008850300e630bc145829505221f5c3e78e1102aa4c2c2c0865d056a1fd49be84a9047e0daa0aac50308ee00542a6866a812f1f8c3f287e11006201431186b5071e01c426f92610cc2195c33284ff081a1f3420d8bf3012e313c1b387f50b66055418ecb1518562ddc5a58aff05d64fc20aac7e50fc21f8c04b88030cae19847548bf317621e9440c89b70cca103435a8155149e3b645a8415590fa24941b3809717e6200c3328657081a19847548bdd100a05fc31185a308f23b5c0aa80c91aa22c620aac2b9063a420c0f587c302aa022a20dc7cd0f4a1f8c20687e11d520e7431186b50db238c420d82df0fea44ec3f28de315be2b145868af70682083c1f191431d4d378e2d987e520a61f8c37588ef1162246c4b088f1117226d440c91ab19ba270c01684511bc62b6455f8a75160e2bc41a08f4b1f1a3e9a6f1c5b30fc63ba423c90068db305fc627833b07a10e3e3f187e50fc2200c402817f073a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49b2695c635109933f60dd801a99971cf455f4c5fa78a2a5c1a38ace912318bc4484bb5954a035459f4ba9935226dc727884a974f2bdc57587350e6e2bb455a85ef20f92e2667b87c293d715342f887d70fea06fe83481be928f156434580f50b4d244e95b8c3691fb122c70044438a661f0a1b0d21b02d71fdc0b591f721ea244c85087f702d647dc1b089eb0bc642bc2408053210a16cc221894711fa1cf471b8d671ead27ae48987f702d647dc83e8c849227110c4a387f702d647dc1b088fd0fc217bc3f187e5210a2e9c83e90af17523d5c84380f7041e35ac6bf8737136e4e94408444386c21fdc0b591f706ca110c85086c38bde1fd2221c7f702d647dc3f190af210a17143fb816b23ee0d843f190af06ca23f4895844310fa26dc3f287e10fea2ea45d385ed1bf227ac48e90b31bf62ed2221d0850fee05ac8fb87e3215e120447e84431d2e2ea2221c7f702d642621b0c3610fee05ac8fb844306ca428c11b8b890aa618bc47e8ec30fc61f948428eab215e2ea40da903c86c31fdc0b591f708860d948518237171218bc47e83610fc6274c85789972141110e3fb816b23ee110c3f08ba68887251c406844321661fdc0b591f7046e2e2485188fd1d86317c3b886c30f4a1e9c3e68a45150a14e448985cd2109244e317808512aa254c4928ecb01611b0e2a9862f102236744db892511663b2c17182ff1eea1b0c2b844438fee05ac8fb84430e873c2c07444439eae1fdc0b591f706c21dc402887432142153466585f108861f3475087c291fb1fdc0b591f711fa2e9c489823717121a246cf49138fee05ac8fb89131b7642ca489c7f702d647dc47e8ba70cfe367a47ec7f702d61f848fb416ba54a43348598ec30fee12546958ba702d61ccc5b88a4115024e944898993133226444cd897112d2305c4ab8b911a96278c33c8685210a28fc67e82ab054e30dc47e876099fb44ac5da88550c7e3ee2489c733219a02340b587eb215d0ca6194891a82d743343fb8d2b174e431c85985bf092a317c8958fc90e660b7c5b88a81274a1dec6a58e79136e26ec19f8c7912ae0234784839d0ff205ac67e88eb105606bc48984210a7e142c84d4f098fee43347e487331a562e9c85990c716e2352c4db8c79011a26d462d82df0b2a1dc43ff86230c522e2487587d1012e3c2487d87c30a5e18740d090f6a1f744345cc50eb8e662dc486690b31a561fdc5d390c71a963f249d28e791376255c19f85bf0ee214e436781af05be40d471e82c5085134ae86690b31d86317c89587710fee01845c486290fce42bc2df8677030e1fc47e490eb067e0b7c29c85430d8e38644a98d2b0845061e33b8629132626444cd8c5b064e255c3ff8283123216fc2ac85a702d623ac980891b0c12061c05b884906fa43ea8a4c2df2285451e8488fcea28715343eb4e558c6a3952866c77121d61534866513f85ae44ce3de87cea263006c897c545250931b61718c6d01451f260dd87c90a9630fa895c77d0ef22dc2892c62f107d39e62df8e78a20f20f460c8fb6a1fb023c8b8817d0ce543de5cc82df00c21dc471e50ed846e31bc56250cda19a428271ec7cf1c221f0a6cfc7e3215d0e3e5ff8d4686c31fdc76190851b76428c11b8b89071e18bc876894701aa0d8423f88b1124215c42be85b32486112c83e854d1c790d86876836113a6367a876cdbb046e0e3c3fb8b89214642147618b710ef62a044fc8a410fc60d9485789d32142120487690f58fca2ea2876c5bb0c5e03dc6fb8f03125e0bb460f88909b7717b483e80511eae1dc43f1873d2142153470a8dbb047543ae7e28fc890ff012c43f50e38c5e02c286ec74b0c0d436616e90908b070bb42c150d789fe153a866c73f24d142ce8598b66976b43345b8877f176943363bd87731b81431e2ca867f222242ce3b98b689a0f1a4c68350af96a61dcc5a850a3968a1dcc5a150a1966a1dcc599509b87f20fec00d4409983e1022843d08717524284842909b1ead251e4a38adea143421c5d48acb155e426e1a990998fca47da843d08715960d1c55750879eae0d1c842caab0ee62aa25c6d0cf084a108c0de82dd00e528964a488228e0f19e453f42bd83760af236dc34505c600ba2bac7070ae9143638b8dfd03f607cc7d242078fca1f8c574850d160a2a6c1038b0b046e2c240248b13210e29945128b07171a24bc43e8c1f18b613ac3f08b14840f143411b8b09160a0124589862f040e17c43f187e10fea2c1c3f28b1515d200c456883670a4d081e581850d160a08dc5848553040e01243f28b1315d218bc3f18b0722f62a6c2db84810b5224bc60f8ce50db62b42286c2070a1a2adc39e82b11605143628683691601143610382b116061f943fa87e30fc24f9c2d985ed160e014c240850d1602359e1018c40983718a433b8d6713f5081e586820726962c0c9e785ef20fa2c02103d1f115362c1410385bb2109081e11b8b090fc22c545868b051536081c60d90991601306e19185530dd6306c3178049162542661b289d32785306e568905301aa22c44908578840f0c8c58586250cf217342a986eb13ba2994512909b1c9e309c48e88590092081c5898955135237ec84c8c1b20a6238284dc5cd0cf218942a989b7136a26ec103891911c6255c4428ffd01c2410409c4e3388b638cc29f4ce18aa618243038ce10272) (q (ReplayFast.packedGroup 6 0x76c3f08c5b183e1fdc5b28c150bda179c5a5862f1ba1076e917804b8046012c2f6832d07460b940ed826d16421fd419f8bf10616076406482a884db012c01181db065a0e8c17286eb123617b417a87e50fc612c458d830b0ab2032442f8b1c83b7012c01185ed1a6e235c19683a305ca0bd41c1907d030a2fc418581d90192217c1368a1305522d7470e8a41146e380c1f181db253d0aa62f68dad17cd076e19683830bda41f40c2830b015e056c0ed80c903b2301462d81df105a18cc45388010ee21de47f982a505520cc46bf89b710321c5c2f6885f0fc63472136c32d07460b940c2830b17e2301469b88d718b62ad454a8a191582380c1f180cb1c3a4a7c13c81c70b4a2094319889510021df40f3418585ea317c7eb8ab48097008c19683a304da2c7c0258b67030a366c3f289e4830b07640f090551585012e1368b1f13ea28f401188d7065a0e8c3f282b10fc62bd45988aa7169e380c1f180f70686171494f89b117e212f40ac81c71196076464788f120aa277c1058ac3105a012c4428185025909b60118d3711ae316c1d187f705ca395c6da87ff0ee213cc311826d0dfa11cc0ec802b05021c7446a885111363554113905503ce2e1c0e38f7d220911ce1368c5b07461ffc3118db50ee2008c19682e51b360c3c06482b105ea164423784730fca12c2239d37d05be3552136cc5b07461ffc6da84f31cae34dc46b82e506c21d2413689f91e42267c1f18ece84db316c6da83610e920e8c3ff84f31cae304c0118d37094609b44f88b1d10a220d4455886b08e607640f09055158111ce2b288d7065a0e8c1728d9b061e1a1c1a18ecc84db316c6da836107461ffc311877100460cb417283732456210c18780c90b22375c2c685ef08e63e3c45a91a300de01c484c908d181614d4410826d22c1210e62d8db507461ffc311802309461d242798e57182634dc46b82e503b200ac0f081dd0e0a214441a88ab110e47d4098861b0cea210c3f28fde90870f8c655929f017a210a7efcaeb20aa2ad26c0c3431b0235c2421cff3071b01f409d4023846e0cb40118b3f154a178c766402380460cb4172838d16861f9457787e3154210341a1898517e22d140ec88d4871b316c1d1858a8047316c17286eb123610347ef8737071a41f401188429a6f29a48758a7121ee2a2404d809d065a44545f881d920aa29640f08a810fca0ac43f18a6114da29d452a911b01ee46a42e28d36a0ab41f41b482df0bde415288dc7e1152144563f28a610686295287bc05900aa01dc03c805700ea43dc886c7331b8143ee39c8a6ca1ef316c6da87711e2e43d61a88a549e2f0cb478b8bf0a1d7316c42185650c5e29e48758237151143ae1d182e5202629527f8c7051fe13dfe23685eb0b1d10ce2198f7ea19b41f459450c79a6e35aa859c053257d334e669888ea15f042c1cc4259a14e195412c50a386a22ac217fc2ff1b792f260a68bc8a143316c61e4fd39fa61c5a84ccc0b08ca186260acc150ffe2e0a843c29502f601ca7e9c1ed03ee01cc0a2929083032c6c7e981809b3318bc6cc49319262410a74dc7830e2e3a6c38a50858a8e3c2623584b49cef39dc59e4e9b934e11ac230903a99db37bc2da844b0d8e33b477445998b322d0221ac2ad0f16420c38a844508d6118404a84352075223e784888f22763a6c5738b29081301245b787e50fc60ac457f8ab116b244545a582371c0a03dc5b290cf1392465c49780c908113a6e024888f1e122dbc91787e50fc617bc57f8ab116b22d2c76c8e9b1e8d41a67ab8afe9e133c24447503d837630fa784c5f128363c24293503b8ed21db429784da88070e4c202840300353fde732801a9f7317c43f1903a9f03025404886b88a4f17c429393f49eaf0b8c4584f4381ea03c45ce4f099bb62b9a750c8f508b53a5e774920f125d38ae2a9898499d7248419389de979b18bc11489de970f3fdc58e45e38746028a011c5e30bce008c7a14a7b94f634c430d861f0a5a006a53dc14d1799085e04a82172269285e1d48f93175d250e2e284968d1719dc33f89428d0f036c00493be8ca71a1c3458858856b29ec1918653136e0ad4333c7e31635194e0308b291e1208da15ac061165208dc6bf887d056a4eec58f867f1d42429c54e80f70b823a5c6af865306ce07d48aa831916020a4471590648ca70c8c55c8f81041e285a15ac87d0646018459482370cce188c2c386490ca62c7c593867f170e11b45908f09136a316c3ff839d056a33aa5c3cb171eea2a72333c96710fa35fc0308b29046e27845348a9d0cce03dc33a867f0d221a4c58f9277162e12042e2820b1bee1f643ee855d173e0ce440787308ccf21f47ab8d7f064601845948a9d01ee3dd458b84690bde117c039858d01162e1c0f78b010cce46a483283191f02080c148823c9eeb12042e28e969eaf018459480e30caa163462885b30bde2c7c54e8dc3a7562c5a5c3c32300c23d5c8118b87028e370c1ca4b878646408c039911b04be2a7455c8f81170e03dc9474f5788d211bc7ae4ea18b1216cc2f78a9d1d2e120458b49c1a5a627047504f099e0e391440a8e0f07ba4b4c750c4d10f0e194430f922b0215199e19f91a915390f366f983cd1be607ec333831e9c03119c38d46679be607ec3338c670b0e1c6a61acc35062136ee2ec86771392044c4754d9f8c52) (ReplayFast.packedGroup 6 0xe0e0218c5b1b6a0a041d187ff09e600ac69b83831a550ace2a2804303b2316c6da87710f9a1edc38b8360839b180c25c416985be426c2148b870376452400d80531b25041e2a28e110faa389c7f689fe80870b940e68d3718b60e8c3ff8db509e60cb41878029020e1bf40b48043130a3c8210acc5b1b6a076c46b82e5123604843a8929e80870cb417283a318b61ffc6da80431dea18e42b2877b04ee041c3fb8aa71556409c54e93fb042a3af400d4043865a0b941d1830f11ae316c6da827d071202bc098899f031e1dec08387ff02d21dc40648d9b05ea0e341a783510a7a036c4328881027617f460991d115420dcc38b871503da119c0638043154e2aac77c82b2871b0cb417283a3061e235c62d8db504fa0e24057899f0ffe05a46cd82a303b62e045a383e3071a036c43388d102420d521c6cc5b1b6a1dc408381db194e0b9446b899f05462e0459283e315f60f9419683a3061e09f41c480af0262063c0e680c91b360cfc69b834d00a62b2423981ed0e2a364c233891b0dee1bd444a80c70a16010c00d41cd820e0cb417283a3061e316c3ff81690c4636d427987710192366c15181db1a6e235c1b9856f0166073413b877b04fa267c1c4818f0262180c09d8885110221a44a280db0c8a0d441a686bb16f22d1c5b08ac91bc63ecc38b8ca70c3607b42fc85af018d0736059856f0dfa05a431184f30ee20324014833f106a3c84435874901b60d441a1834d168e2bec5928ac905be1644236812380a6364c71e4107865a0b941d1830f18b61ffc0b486231b6a13cc3b880c90052366c15181db1a6e235c1b08749039a15bc059838d01b60d441a18123022a0d345248b8116e62d1c57d8b251592128c42888ab00320e1c8dc91f51e2600340e587b1020e17f47518f2f1455041e3d888490fb212e44568b91090a26dc4b38730803320d444386230262180c25c813b16c21aec0c1922b0c36272c97784650032041c5cc438d98b60e8c3ff8db509e60a8c69b88d705ca21944358881106a128c13e899f16ee0e241f386030275073619682e507460c3c62d87ff02d236d427980291b36076c69b891b039a0d440658a4916e61bc497841cd85ca246c62d8db506c21d2419683a3061e1ffc0b484f300520a8c69b88d7071a29045bb8f2104fa267c1c480af0dee1bd44188833110e21ac45581cd0b16036a1c6cc5b07461ffc0b48db509e600a469b88d705ca128c23e883510a2221c43588ab0d0e47d43178c5b187a0e8c3ff8db511ae0b942b780cf123604ec0c7838c839b0f941f381cd17f50e3694f8cbd071a07321c1cc5b07461ffc31a8db509e634dc46b82e50ed60e0a25ecff3253d0e0e154891a85470a8c0308d37065a316c1d182e51b6a1ffc3b884f30dfe210c3bd838313ce30145f8830b0d7a25fc02f897d173a1a6c25e8a390b1628c225ec2e5097a2cfc2b780cf1ee6246a34dc77b09e6001434d84bd0ade2cfa5cec2a318b636d43b886ff10860e0c41089e785ea0cfc1a7853d05be44bc3e787bd003610044f3482198b636d42b2877b074634cc3ff84f30d7634dc19682e5180a2fc435e84b912fe226425e80050e76079a25ec4f31a6e235c1d182e5097a1dac48d438398b636d43b886ff10860e8c3ff8623054601840ed832d05ca30441c187e915f60d0c55643838616032479783828dff1bfc62d83a30ffe36d4279877100c234dc46b82e513c228a458e891b173a12f45918769048e20849ac838490430b941d182a318b636d43b886ff03b62c945ce8d370ffe13cc4f08a2900c22c7448d84bd16461d9c3fb90070c461a943f48445104112f637d877b09792e763da898516451bfe0308b1d0ab21bfa5c3c4231fa227da51bd3730f7633f44ff4a138dd62d4244aca4914022e721c1c38316c1210e03081db1a6e235c1968c5b07460b9444a884306c22d7c52289fd16e2284c4008bf10c6618d40f1884d0ed63cfa421c2a311ae1ed4421913f144922560ed832d07460bd438b81d91b362254509cb7913cb0d4455548958f6a1da481a89a687070e0c5aa485f85be1c7470887d708de11b42a7447385be0d7c12242a3854601840ed8d37065a316c1d187f705ca36d43ff84f30c461adc51d8ea308e627c45ad8e57112a25fc3bd88991092217c5f8830b130a03242b29103016611b42c68b2f0bf21654456800d0e7a079a45ac3511549225662d806108e62d6c72b81db07461ffc75182a314761fdc35b8b5f112a217c4f88c5b07461ffc6da84f30ee234dc46b832d05ca2fc41858bd3050202cc2378467109240ec44091fc912b0a8c0308c5b07461ffc2398b5b1cae27c40ed8ea31b6a13cc69b832d05ca246c42f8a171e41217e1a2844c88e701840ed8c5b07461ffc75182a31476304c2398c5b1b6a1dc478b44bd91ae3cb43a884bc8ed7180c79981c7237111ce1a88aa68547018437e8c5b03b611cc5b08b5b1b6a0d843da83a30ffe0a8c311877111ae0b943b3876b10870f7494f82470ed1208681991028ed7018441187e90a5a2bcc2228345220512f62d2838888e7018437e81db065a316c1d18db50ffe304c1b08ea30f6a4d5c5618b1f0ee240d21c1c55913090aa614090e71fe1012e030823700960cb455882a9111d076e025832d03b60184447823715620aa63b58bf103b24154594426d88de4df20edc3a30096))) (q (q (ReplayFast.packedGroup 6 0xb7c708878315091bbe35e85e714b21ce4536879522911af602b805900ea01dc03c805522191a6e2f487f08d0f179c52c873313b62a02322c6770cfe03622e3ca550b8e1fac53a45e98bd243d452e4603878e324c66145e98bce296419f807900ee01d402c805500ae427c88645e78bce3eba2e8c0d50ba2336a2f3c60314ba179c04d809d0fc61f9452a93c514ea298407b820f218d179e03a807700ae01e402a80590bce1f8c52a8a750b7629c415885e88c0729a43f28a610bce0d9404e80a1193e1f8c3fa87e114fa295453a85ef152219fc11b840d0db117a639b8dc08bcf1cf453645af88be16222b7d39d03f9144607b812c886b0ab428887a10f161c54841843509ee456c6f992ce8a2321c495844f394723edc51a44bda38a4aba25cc5110d9512860dd86dd08fb3be43e9440b96de172c5a5440987062dda1c6c26307310e261b18cc0870701f476242a98bd6320a151c0732122320203ec88f00fa0a8c7858b28854744f40248b830546223c4c08b4b167601f415487e50b66179c5588aff16b24f9c11b8ae709022d9406a8df7177a15c2159c7150e2e11bc0f681f71f4a01ca154ccd30fe90a8e03e8cd3198907360f681f71ce101f644790cd00fa17bc029888f16520da416f8c41158a0b0c5ca407d9652223c9ea8c2b17062ac42f48bc1169616cc5b7807d16ee07345738ed712422f0437587e520d10736447836918563b645588bc116b22d2c5b787e5046e2bfc3758b651d52288c696892f162a307c48d83b117a901f644793d518562e0c03e840915cd05a624080f706862eac1938d6b1bee082c7ba8d2326bd01f69ea85b30fee17bc2f48b4b1db22f045ac8ab1177e2ca46e88b151242249411b832711da26a45b28ea90c123054a098131073a43ca021c2a302b2010c0ed8f2680870acc0e6822705460564021802b1a6e235c62d83a305ca2dbc6098db50ffe0a0427988350552221c48d816900fa00240e391fa85670a8c0ac81db1702428c1518159065a0e8c172830b03b62e048af80c9156203545a58f7f280108562f58e5a839b0a8c0ac81db17020cb462d83a30ffe428c35e41598566056462d83a300321ffc19682f520723acc6aa81cd04290ace0ac8c5b074600643ff832d044e0acc35e834f86a22a72159cc5b003236d41d187ff09e6010c140802b1a6e235c17288350552221c48d816907ce28a41c1807d0012102a0b4cc5b07461ffc02188d7253e32f40e3860300f905660ed8019164902f6351801a80fb010c62d8db505020e8c3ff84f31a6e00ac42888ab109a226441a888711ae0b940f38d3323ea02f409d807d031e12f200ccc5b074605a400c8d55044e0d3c0ac8c13147a0e0a0accc5b07461fdc3ff86b70aca35541138db509e6010c140802b1a6e235c19682e5154a2d6c1a88e4b02b23e8441a884d0566264444388991a6611f21a7c1690032355462d83a30ffe36d43b8804303b2307c2fe834f0dfa1c74225838d10be35541138c5b1b6a0e8c3ff84f300860a040158d3711ae0cb41728b4115420e2472b835102b23e844bf883513222264443847d982e079c726840a869f17f400c8c5b074605a43ff8db50086307c1b08749069e3b9c3878389071b18e45ec8aa687130cb41d18aa106a20564159434f98b605a46da83610e9217f400c8d55044e0e8c3ff84f300860a040158d3711ae0cb41728565069e474418586bd106a2144154886b1156246c34380b305650d3e2b28c5b02d236d43b883a30ffe188c1b0922b0e9200646aa85fd05be13cc02182810056076469b82e506be08f410c80ab056628545538aa91cae0774382884d105a246c2ad87eb15450ace62d8db507461ffc2798043050200ac69b88d7065a0b941a88e4b106a214425c8f21110e22ac7d081dd23ea264409d8c171c99006662d81db0fee05a46da83a30ffe13cc311804305021dc401581d9054634dc46b82e5155a3a8c5b585fd0942395c5a3885111560acc56482a905be246c1a78afb06be091411e805304323eec5b991f703ba34cc91591f5015600621a7c0430056316c6da83a30ffe13cc1408d37106a221c0ed88d705ea0dcc70180bd0276220c8188d8085670bd4113806282d3010c0ed83a305ca0d3c0b48aad03c22dcc1968d03168e0d3418580c91efe3bba0b4c1db069e2ab415987f705ea0dcc564816915f60d0c1c4416986be05a21c4c34f03b62ab419683a305ca0c2c06a81591c96292415986bb008600ac69b88d718b62bec70183e3253e071c13c838910020e3442684b9113220b430181e70dde246a1c6cc5b07460b9469b81db00860acc1a7832d155a392c0ac830b01aa2d1c46b8afb1c060f8c94f81c704f20e24400862301920bd41b984df0c660e3444288a7027601f481880f31fe635fc4db836a871b29240158899105a079c21686fd21250e2656482df149207643b890352292014c11f8db303060e243be871716e50e260158835109a0aa4443882d1236157c09d434f85661aec1968c5b07461fdc1b987ff039a0d3c10ac6bd04290d3e17a833f23a205a429e421585ca34dc021802b18b60e8c3ff8db509e60aa448d828110a222ac35d88d7065a0c2c2b784b90706180c0028a31104247d20e6c04318b636d414083a30ffe13cc0158d3711ae0cb4172935717ca0d3c65e830b0d7a3c8410a856f0399) (ReplayFast.packedGroup 6 0xc51a806b143a1ccc01c8a410b6617642ed85d3147a28b4518807908da37fc0fb898c80730d4401e8039007600fc3998d13148226644cd8969191e30dc0958a4501aa1e0c5188ca70ed501ae51489830d89004e1418f2080230d8c0fc82df048a433c3cb871d08d6014a003c73b1431000e00380030fc22942003c0131472156401d803f14921ce43998a2d1482001c3cc80111f8216b488085b90cea28f48a38a30802329243998a41002628e40018a510e7628640038783148a1e5c2ac892f11e226144cd8011143a0b8c3f48a20802329240fc9019067e20f450a4007800e29343998a410e76286439c8a2d002628e40088ca7146100462ca85b9138618bc4978c1f1aae112c38e81f9143a339450a40078e66290439c9081145900160fc80110e39000e0098a390ab200f401d803f0d1216b44978933183e316c4b48c37148a000c52487390e761ccc5168a1914821e0c6398ca7143a28c40029081149900162dc8559007600fc317806b0ae20c143ff4003807e00f40098a390ab200ec34485ad126625a461b892f1232316c03d8007000a000c4df81bf147a012452686290c0e18242798e2f0ffe1dfc3be815d087d13ce0098a390ab200ec01f86890b5a24cc4b481bf147a0124526803d186e24bc48c8c5b137e16fa0dfc03f002628e42ac803b0d1216b443e89b70b2a13cc01f803d002628e42ac803b0d1216b44998969186e29142ca87a50e0a290439a8737145a28642f8854d20fa1fd40df87d48e0b1e0c72487cd0a8a11143b345bf803218a471787ff0c0e182414184e702ba3c82009c01314921c1451e85bf00c2294401f803b0cfe16ac478899b0e66290401e893312d230dc52287830e7628646398a1d1f4228523b5c73914591c160098a4900c229442ca803d007e1ce45168705146216e44e1873b0e6624cc50c8a4112d230dc5228783229228a2382c01314921ce45168fab0d8b1ccc52040138d8a08dc3f28a21198a0cfc62880c90b2a00f401c803b007e28542a08a2d0b8a004c09587dd125a21da2a0c2370c9231442f6854d1e3615040ba823b13e51b1611b806114a200f401f8a3d0cfe1c14499893710fa25a446689b7186e291450a8c990b820f74362806114a200f401d803f1c6e419450e89c1040d1c160308a51147a19fc01d803f0b56170450a46ff828a031a378d15d165a173c59e46d99d822b7234dc26b04c6052409f84cf00e5024e04880930806103a322c7850db21a6c32288048db3012440e8b728d3701249404645985e1e14024854921022dcc39b8fc5159117a67c680f919d5179e10385c7136e26d46bf81db1d91171e5d18929102103665788a9915de2bcc06a85bb0d124492050c6770b8238da04ec6411d75009e00c80271f0e013a00cc0191512027453c8237014217b434d40a180322a2404e8a79046e036452a85c714ea179c52c8a7d0c8a17048ee8951182e351c3d28ac514d1027652a85c714ea0064544809d014215642f48a7d0c8a1b647c145e994aa17a454685c714ea006454485e714b21f8454886890d3616cc2f685f114e229b43178481132e20fc54080d527ce297234dc0191512179c52c907d14d11a1e2de8c1a8bd300640248a888b8f00643f18a888a23264c4c88c5b182e1ff46878812877f1e943e289ff0dd219d42d98c291021026e3ca8c2f1e6901e62f0846d146501de3ca8fc51baa30bc40240758a8a389c37040598cb6400a02bc54d1bc22524646914905be1eec00d81bb057a3fb43724055a1223ea200cc09b0e7229b400c8a9114ca29a43f38a750bd2179c52c87331502260c52e9081151a010c4c987f1031a16cc83f8a70803329a404d8a650e7229b400c87ef101a1fb402a8a710bd2015c2e387f080af006453083e305d617a42f38a59132626444cd8c171756255c5d18ea70f4a1cac646891b14fa154c2e5930114f218e46718a8c80ab01e403b807500b2015402b85e1077d005e8a480170f3630ba04dc09b0d361ce453683dd14d20fdc5488511151a3fac6718a7d14f219e4343451194d217a43f88c190a211a6e34d85b321f601e403b807500b2015402b83be8ddf206c73d8a368a23179c52c85111026325453e46bd876e29ac73d88048a2317a434387f10cea19144c8899b14ea305c4ab87e726022a44314863913c6204c53c8a71150a1e948cc409b81361af42888a6d0bb6295235ec09b0d3729c42e3c5d314a9144604d851125aa29f2288c5e714b2026c2d98a690552023c8a48e7b1cd10efe83f910c8137026c64783be8137026c1dfc99b0d3504b60a18072813704b454887e714ea295400c8a610bd2026c04e8510825b255c04e80a114d204b453e86cf260219d433c862314f2186c0a38619077e4a5479143bf8c32186c0a385e714b21ccc5408717205607dc913412d8032298453485e900f201dc03a805900aa015c1df8a8d0fe2264c62d832d025a0e741d887fd14ba1dc4171830903b21c5c3858dc0825b0e5453485c7003229842f485e714b2026c04e82df084629541b1812d025e29745e780f701aa29d47978a708b8f29a42f38a591cf60b7c7fd43bf876e0efc73d8806803329a43f58a750b8e006453e86450d0f17a448240198bce296435e90fb06be1bbc54682df194645244fb86bd0d0e29742f38a5907ba0fc41fe909b14ca2a4400c89b513c6)) (q (ReplayFast.packedGroup 6 0x2b2c83e8b26815b0e3c2c6404b809602b43cc804b0e2a03f4056804b0e2e07c40fd818b0fc600543f284670b02161c0b880c71cfe052c08841718fc600540258467015a1c5c0fb81f103f61f84085817081fb02b4025871703e20a3c0c587e3002a1c548828467018603f42c640ad8316012c3f180150fc21f94853819f0e2e1c54882846f08ce01cc3368145028e05042c681ed0fe602b417084111ce5067e025818b03521f8c00a90a700921dc40cf910508de119c389821d00e61fcc0a28147046e31ac84c423780261f8403e820707c61f948298131012a45bc1388e7303ae2c9c25882031fba416467d419f8ee2012c0c581a90fc6005485380490fc21f942c8858901921fcc38c8f8b179e294c30f89cb003613ec26e81ab033e421c0108ee3084a081c59384b1014e2b4a0d4c7e3002a429c0d482370c3e441427d8dec846f1f8c00a90a7043a1fcc80d823724fa164481580c321323a0430c423788de1c4c80c41a98fc6005438b81f30e2a441423381451bf9062e02587e3002a1e0c38b8237214e48ac0c5909909a201cc14380e303e61bfc0a281a925210a1e3f1801500961e0c11b90a703164264268922b0e2e0ebc03987e103fa05c496b81471e32487211bc04b0f061c5c3f081f703f60a240f88295176642bc0b8c063040d012e20d804b0f6e08dc03887890a9e05c43b682870fad05c620d804b1df21e9402487e100fa1d940b8814d07360e641ee81ab073a186c3118cad111505c620d804b0eca3e3c26c87b7046e01c42a787890f721e9402487e3002a004c3f0807d040e2e8c4da8c5b052216242c7862308f6018c12c817088f71f8c00a87e5011607bc0eb822306ce42ca148c7e10fe61f5c16d828f05220c6403142378836012c77c87a500921f8c00a80130fc201f43f290a7181613447c78765046e01cc8f9927d08f619d410385e71ae22b6456a843f136d012e20d87e3002a16ec30890a70c2e426430c8767127a012c5f646178836184488787e3002a004c3f0807d0b76081c1f180490a263e3c93e8063254e1f3412c86750ee22c9c8ba8f0e8c231e244d987690a2644e22ddc7e3002a46646c88611221e051c30f8a7b02f608da20dc5bb083626222ddc7e327d5106e3f0807d0cfe004c642841b1e0e26dc43e8b170b7a370c3c8443f90fa3dd43c8441ba1da0da416f8b9500a633321c7cbcf14f5004e3f2801300922bf212ccac520fa0da416f87b90bde2e5211bc5910b1a17bc7c7404b80423efa009c7e500262e9c3f287e3046e24a457a80130fc201f457882b115da16f40258af90f06096493887b715e60c743b384970c5212dc69f892e84b31f940258af90f06392400982b115da08dc57a87e315e21f8403e8f01071e09649f380f504360adc627438f8b7a2bcc4d084970f4a0e3a12cc7e50026012c57c8e4908ce1e0c46a87e1046e106c12c90a700c6269c7c48295215e081a20dc7e50026012c57c8e4908ce11bc3c188d5046e1f8c84c843f075f3f4c0fb81ed0352185c03980df018d012e00c87e5046e2bd43f18af100260ac457685bd09021f8403e892913b21bcc3d393fd136e26d44dd873d10fa259c62d897112ae2ad44fd8f6d0e621c7c9f38af3159e09640258e57008e214402f88ab121a300c3b08d27096e142c84c42378fca004c3f0807d0fc62bc42f68237075e106c1588cb10f062bb432f8af91532293c24085c50b1a1bcc579831d02f605d434486e30dd237147c085451fee414a20dc7e5174e004a1d7c7e500260ebc6538ba6875f1f940098aed08360acc9f043058e2a11bc23384bd0e2e17b43f087e3012e0ebc8488dff0b1a11ec0ba8304875f1f843f28295051e0ebc1c983f31c7912f63f1903b0ed206fc77c84bd1f123af220dc7e515da1f947e542378fca004c2f68daf01ea2bdc6628367282103d66588dfc81b31f843f2840f226e0e4a009c0190fca1f8c3f0807d046e004c5768af115e62bbc4ec80f5159e106c57b85bb01b22bd47de862a8d8b341c41c8f3681b32bc457785bb046e2bcc2a68a9901b2035423c8a0f1dc21dc44f5441b8fca1f8c11b8aef15e618bc2068af1083616ec6c6441b8fca1f8c57887e100fa2bcc3448fb71a961e9457c8e490f061c14225876715ea37bc25b841a81eb1f9407a8aea8b7716ec54c462b8032000c344862f1f6e1c8c41f8ee91d2e24bc2288d6281eb006400187e500262bb43f187e100fa08dc5788af30d122bbc317840d13b2327c1b28a9915ea3aac45d815b15ee1bac7de81b5179a205448e895301ea18ac36588e91af626a43a9415b993e3aac1b287e100fa38148688d8d219e01cc40a919702ea3bca009c7e50fc62bc43f0807d046e2bcc3448aef0c5e10344ec84810b6e265c91b84f31d2e24bc43e845318b624644db860902b6004a28fd1970e2a1e5c867401380321a243ff87fb1a96004a279c4810b6e20fa21fc7e5156a0ac4804430586921ae437141bf8c9200520b2c3b11a2902f68eb8b10816b2e045888b7315f61bac655407b8032000c46b82eb174635c41f188a9200a00bc28f8eed010602e405a88ab1236380c1c5827b1f2101ae1d8924a807f000c48e8dfb02c900e600c85b9199e00e201ec5350f9900ee1c2838b02ba220a01cd00d2155001e34f80bc8007000c51a87e31492000c51a80070fce2942003c007142a) (ReplayFast.packedGroup 6 0x327c12287e306750cde3f08181193e091400a87e300fa0cdc19dcccb16590cde3448f4108e90c164a089a9136e18243038d710e3d09160c08c9f0fca014c1b282df188209140e893c1044a4bf4161850085671f8407e8181193e00543f1840d002601f459e8e77165612040ed93e710ae2d0c10386eb20fa16cc8f041db81fa4e7a0c0c0fd1632005458e80490fc201f43f18b1b002a03f4009900703022b4c0188a9c830306042f8852706ce1fd20e6c20d02e106069ed8f5d0cce1f8c00a80fd081a004c3f0807d0fca4f9c0c08b1d153a2c64569892f0d1200c417189851a36188c8038b23073a1d5a0c2c1ed02e103f6182818501fa331419f82b1009217b400a80130fc201f43f187e500a64fd415987831962197c2c681cd02f605d437486e30a8a1f2c33a86b9047e3994101820717620cdc8a288c71196076c478882a860b061407e82b10bda005400987e10fc641f4382882d041e0c1456c8a9715aa0cec240930e860b1f8c3f08013002a03f415881850bda41f402493a10e0a20b4662833f00fa0b8c5e188c71afe076c4db8207060a12c45968b2f274e3bea416cabf08ea2acc54a8abb136235d47ba47058fc61f8403e8013002a03f415881850bda41f41f18207060a4a3438284b1165a2cd419d86f30fbd20ae56c8adb152e250c56a47058bda41f40c280fd05624a2c46685ed20fa03f4662833f0562004c3f18705165a2a7c55d80f711e51c162f6907d00261f8403e83e3040e0c1407e82b1002a1f8c258cccb06761cf42408a95158e03dc2e286f31e050c160c280fd002a1c143c188d5134e0c120c2c0fd0bda36bc07a40fd830a12c42f68ddb01f912c61b38cc4830b061484885ed096241f416e8051190a20962a68e151c2614cc7dc44b18bda0784a0b87e50962061484886230fc2004c03e882b15a62a74344855905c640fc45983dd176225046c38c3883c31f8c0f041858bda1f8c0c281e196a23e5458d41858fca004c2f6858d019220ac2ac8bcf030a2b4c59084b1153a0b8c37580f7105a1f7a0c2c5ed0b1a2f3c3f0807d002a1624064882b104a41f477b85590fca061400982e300a220c407b8a9515520784775483180260b8c41689370fbe16b4375847909023854599482d80260b8c3f0807d10822334185833311520e741ee8395040d20ae2f6801516ba2c74414d07d1b1d209633a86891f9e1b8c3708b1d037a152c6a14169a176108a00cc01902d1208600c889490370064790465380323b52001c0030032194a3f9c0030032438a3f7c00300323d0a0b0c003003205823d0c00300322ea2253c0190006129a3c8c003003223a2034c00300d102c6001801901611e2e001898a8ed700640018bb883bf006400181de8ecb000c00c889085b3000c00c82d88ea7000c00c8f628e3f006454942d380320b4a37fc01912fd1a560018d3a8d17000c77f4647800643fa315c01900064b2a30bc0190c8d184600c90248bcf000c6a745bb8032000c34a45a58032000c69c458f800600642d240358006006401a444f80060064227458780323ef22a7c0192155150600c90a889d7000c00c84ea8a1b000c00c8eb089bb000c79944bd80063f1a23dc0030032240a22fc0191b110f4e00c83d28837000c7a243af80063cf21c7c01900063dc2170c00300322672167c003003235e215ac01900063c4a14bc00311190a460018752851f000c00c8eec801f000c0074287800620c2138c003105108de00c800310d90876001882c841b000c41241f1800600645cd41ef8006006442c41ed8032000c42a41d78006006441b41c18006006442740838006006404141bf803220d20d4c01910a1017e00c805e833f0064426418b803220aa0b8c0191091052e0018ed28223006410640d98032000c42540ad80060064680404b80322e7a00ac7e3002a1f843f2804b037e31449dd85ed015a4414909814d01b2087414c8297051a0e4c0888f9f1bd6030c88581d682234eec63782c12446042c22f8c8481b31f8c00a804b277606fc05691050bda31446f580d918de03f62938c8481b305bc7cf8dff1f12030a056c04b0fc600542f693bb037e02b43c18f9f08de2354159850d134e12f2056c7e3002a17b40568cc50a820d9c50340ad8fc600549dd81bf24023abc2f680511c2a281c7c78daf18163be4742404b8fc602b4025814b0569012e00c80130fca1f8c3f0801500960ac40568ad305c6036403e84b116422c7c4f08b1b153a052c37580f70b82360446e82070b761e9477c8d47030626dc6bf887d11660cd4691934c815b1f8c00a804b0bde04443f080fd02e2018c10390bb015a03643f18015009617bc08880fd00920ac43f0817100c6081c85d8bc9258a0fcc00d84d707ba01f431190a726f246443d2877124fe3a0a0b8c7e3002a096406c41118ca2320207ec7e3002a012c2f78dda81b31f8c00a804b0bde04446ed804b02221f8c00a82b101fa1f8403e80d90c460d844b192aa81b31f8c00a85ef19aa01c42c4858d220a117c90980c32046097c0f780d88223012c3f180150bde335403680710fc2044416e907d00a2018c10390bb17920704167801b0a8633dc3ea41118fc6005402582b101fa0d842f787e100fa04444d18c172555052e58f868b163504463fd87fd0c460e74056920a81fb012c02487e3002a17bc1588b750e6e)))) (q (q (ReplayFast.packedGroup 6 0x8141ca89b707ba053a0edc8c7125e26d419a85ad0e5e351a0c0c06b001e004c17180990ab2057c01887e503021bac48d907d118e427419a4181801e27d43f087e3002a3aa400982e300fa15641648b6705622cc424085ad125e316c196891912361fec3ff8a170c0e139c1d5881a82bf045c04c800f0c522a9a08bc03100d602642ac801305c60bd43f080150fc6003c754807d01ee0d0c6c0811702be081c2d985c10b8a188c5988ec71cd228ec1ee816b8dd640fa0afc06b00260d0c07b80310132156417187e1002a1f8c0078ea900fa1f9416480b116d2045c2e28b3105622d9c12c86eb213a246c46441178ab2169c430892f126e246c466872b066902c6171855905920d0c2e08a2301863f9449786eb18b624642df40698c5216f4034892f10fa316c4aa89b70ffe367c3c5406985c618a42de80c30ab23db414f89c90a4201a44da89bb18b6255c72b8d9f0c4e3da2034c0f905c6326448e803f064a07bc45e8869043a07245d7830d0756036a018c06b0132004c3f0801500921f8c00786b7022e00c201fc955007d00c6754807d006237242ac88bb00d22d048ef8b2b10fa306c46189b71bf606241f4829680d3372403489f501ca02c449740698bd2156445d82e311ba030c0348c650dee1bac0a5821d1bf224740f7403180fa00c42f9907d273d045e007801500921adc03580990ab2004c17182f50fc21f8c754807d1dca166422e82070592030c37581171e8e2d0c5a288571d35045e00787e31dca005402486b70fc2004c03e806915422aac5548a0b1aad030e2ac8edf123622cc1f5892f12a626d4511803e8133004c03587e1002a01243f1800f1d522d6c04c86b71d1e2cfa04cc015001e2d6c03587e10fc63aa40098099165e16f42408aa500a61cf471b8d671581026600a85ef056220a45ae406b802a01ac56d836501320adc07a8b5d0d860a1204cc049002a01ac5b1800f16b61f843f18ea9002601f42068b3f0b6a02640af892f10fa307c62d84ea8133003c00a806b16b62cfc2da80490d6e1f8c2068adb06ca1f845b18ea90026056c5528b5d00ca1bac114406b83020d943f080150fc6003c754801300fa01ac3fa85b30bde030c04c881110c226d45c980f70fe638b2061c00f002a012403583650fea17bc35b85b30ab2004c3f0807d0fca2db455780f714462534497887d234a24644db83b1040902660078015009201ac1b287f50bde1adc3f087e31d52004c03e8099073a0ec43ff9415040d026606187a500d60d943fa85ef0b661f848cb8319019205ac04c8a0f0ee240d46b78768813301ac1b287f50bde1564007801316822a8404c811682d705ac50793a28187003c00a804900d60d943fa85ef0d6e16cc2ac87e10fc63aa4009807d1c0a406c86890cf00e6465c98e80dd084a11841ee8e49129a45040ad8e2c80d71f8400a87e3001e3aa4009807d00d62cc40618811136e21f40ed40c386ca1f8400a87e3001e3aa4009807d0fca1e945dd823b10fa26dc70f88150762364470783dd232e0e5421281750cda030c2678e8484772cc40edcf75154d01ae2ac87e1002a1f8c0078ea9002601f40358811136e21f484781da80d715643f0804900261e940358b39274e026449781db94462a7a04cc6290fc200543f1800f1d52316c48c809880d70d942ac87e1002a1f8c0078ea9002601f484788c3125e0f741f18919040e2e940358cc1076204c473983930c1e074c144826f096e3a120c0c5590fc2005402487e3001e3aa4009807d15ca2b74314818115aa423c461892f10fa0f8c48c89b7040e181c2548d47040a12dc57087a5076a3a120c0c6290ab2125454b80f714461704497887d10c2253445d891912aa1ecc1f581d70c0e021448b906082bf342c597414f90fa35fc37b86f5041a03e407ec72d0b59008e3328df3185e331a007c0490fc6005400987e100fa09140078227004603f49d08a4b0e7a2cb40af8b2e81fb003c11381810fc601442f8854d13a63854412823b0a62107c3734023801e089c12287e1002a1f8c07e840d002601f43f28b3d1cee2b5c0ed82e3068238b4028923f119623c42d684791c29003e12281810fc6005407e80130fc201f40078e7716922b5c55e8857040e008c8e6400f848a06043f1801501fa103400987e5001e2d345608adb06d23c2c59784810e86053c0298aa527ca37dc0ec892f065a368a007c245030203f400a80130fc201f43f1800f1e162acc55f8acb202200c454a400f848a1f8400a87e301fa1034009807d001e2b645728ad513aa1a24317923701d321f4182400f848a060407e80130fc61f940078b57157e0da4074814f0fea16cc0298aa327ca03540ec85711846368a007c0130fc201f40078b3902bf18bc0188a9e801f1f8403e868900260b8c12280150fc603f420687e5090216dc91b815f21aa237449786f30dee0cb40078b7516f61e0c38b81d91b71003e2db8c1f18ea2464344862f008615c44e385e901ae003c143890d110e3382122c0fd0302327c12282b306ce49143f18015081a0cdc3f28fa7125e307c63a8937119a24640098cd708ea1cf41078b2f16722a7c31785710c0e03dc1a38577019a0cd421884e305da1a2a23ac0fd0302327c1228c8505660d9c92287e3002a103419b87e51f4e24bc60f8ac1159640442b885770192112c28f43678302) (q (ReplayFast.packedGroup 6 0x15d633a92a71d510c764cd89570b823bc43c8403f98f2170401f418795f2018418e857515fa061c45886ed21022bda2bacaf515e2003c57d806115e623b4494831d15322764314860715d612ec0788c251a262ad43338ace830f42fc829857519fd03c64c9891918b618a4717893f030d032e17480f101963eb2336cbfd01921afa333c98301f10a464aa89a9136e37ec36387fb0ffe0a44276854e8c5b1f642e7cc5b12321a8211bc8b3046d15d68588fe0850f38ac5a3400b867e427c3df40018016000414345198a3218cc31789e9031514664f88b3f0c82062a0e4c5d301aa0d441968c1f0af219042bd82fd123615d40e4845b0e8a079a229c971065a2cfc0078b6101aa1cfc5ae83510fb21f742aa85571a92392c18683a908a6307c0078b6106a22cfc2e7862d0fe1114e0ec89f10896114c38e819f00be1dc43c1821d121a2d7c0e3875b0ebe1464817462d93222eac196800f16c20d4459f80d50b9e1fdc4f8857b0afe1f742aa85571a92188c35b86410c860c341ce83a9200e077c0cf8ac1043a071419680d5001e2d841a8830d03b21cfc5ae849500a611cc16f8af3194608fc198862d07ba15142138491037636ca316c0431612003c5b0862d05be1f5c65881bd268230fc9848e27003519963ca862d8e7e2d72313ce5f1df21f32307cafb155a2c445a38b6115c60d0c69045f38a8a1f522f8d1490bed17be17183788bdb15342f5919f1292451c37382dd037644c22f4c46d0bd6153402a84b503ee014202ac5eb00a9171625d862d0c0d17064cd89571322305c83845ad86b2152c2a2909b171916662f08fa889230b7c24890348a63352c563452783ee3eea020c63d0081148648e87908a3f2b8406a8aaa8a0324c44e742c182fa1ba2111c22104460b041618e9e89d700b4014857c850f0a1c22d44e38cf2305c4768815123a2e44304818f0f21021e2258086897b03543f944b197fe0192255c3a70569129e33c8da71ae111d610e88a6802726dc00989ba829305241ca445d914207b4679421f83a2087a20fc79721bd0ff645281f086d3033c06b81cc86cf07b403543658a9212d20eac22503aa1ee43b4435b9b0628921a0c7d30a8a152c81e801a8027249443e8012866f02540488464864b0d1c5e143058c12246449742b7985e202a159c24f0496129a158d07901150a1e02f88f8850b18fc36541e183c2131212cc90702e1091633293ef1be508ee2f088fc8453022c2c64213874a194a102d1772619078648481f0829f11bc0a741db913a44820c0c73b1575057e237850882b707e41ad8f78829f1e5c38e411783d60e2207ed0231a6103e6399808c81eb0d843fd40e996fe34cc5b940c382962052058c3fd1045028605e88b0813341b4063406b8ef61de40b8406996d62d54889867700c22d82024ccd9094d00961fb86bc802b31cc0fc8cb122fe3d9c372401392ae33b2007c00f0fc200943f18049164e01a400a8ea9002601f404c8b1d00d62c7c31480b115a502660128a9c80d701a43f08013002a003c0128b1d05ea1f8c754807d00d618a458f406b963e156407b85c11392278407440698cce00963f180250fc201f400780151d52004c0348ad906ca01ac4da8d71102a081c1ee83b1248e0e52035c7e3004a01a456c836500922d5c3f0800f002a3034754806b0b6602642f7840d167a056c50981b4813301ac3f1802500d22b640078b2d0be60adc07a93ac80d71f8c01280691bb62b62034c0250fc62a8c0078b4f002a2d34034806b183e3b2c59e82b10bde0782035c7e100fa1f8c00a8025169a003c5a7804916ae004c22e82071d521f944da88151a9620441ee8b530f4a383c6c1822500d641f462082df09561f52035c0250fc61f8403e801500922d5c0078b4f1d5226d44088b4d0026117410387a5102a0f746a58b53176e0bd455f89a711aa1cdc5a840698fc60094596806920fa332a034c7e100fa1f8c00a8025169a003c5a7804916ae004c75489ed181a2a8c59680311a962d4c2f98259199500c62eb834305c626dc4da89bb1afe316c4ab80f31b3e1ffc25e83e91ca2084c67d402580921f8c007801300d602640128b6d155e00c494380532742359c0504031801e01245b6855900260b8c511892f183e3b2c5a482b11d1a2dd2012c09900d61f8400a87e3001e3aa4009807d0062045c01285650bde2a7c55389cd00d100963f080150132156403e814f1176004c03582e30fc6003c75488dd022e057c0128b9301f603e407e891d03de087437b80c3154d053e03587e10fc600540078ea900260b8c03e80990ab2045c01885b302be00945c980f901fa20443d2814f158a16f40c082b1153d060654a87371551053e0078aa681fb26dc4da88b318b6246470e86f70ff61ffc303821d07560ea4273819e804b01ac3f087e3002a003c754801305c601f404c85590592057c018814f068200945b48259158500962ac801305c61f8403e845d040e03f448d88ef116626d448789a9004903f62ac87e10fc600540078ea900fa03f449789b514de16b207ec5590fc200543f1800f1d52004c03e8c5b12321ffc304839d026208141ca89b707ba35fc43e80fc829f01ac3f087e3002a003c754801305c601f404c855902be0bd40c0845d040e076c62d832d1232246c72b8e2f0ffe367c8f386090c0e139c1ce81710262) (ReplayFast.packedGroup 6 0x109c352835b06da34643f387e900c211142918e5f0f0e1d8c7f683c51aba136c94485910042088402b8863254a13d2291c2d70f9d13d6007860f16fd0db63da87830ece01841b684f50a4636ac26d4741801e018400c8b550ab201a45bf8ea30c0d1c7e0078b248a8f151c25746c3801e287a35ec2e9039904b63b4812d0ecd1a6e1fb83b505be1a6c8cd83948d031ef400d467d801e28045888b79026e04cc0e6466d902e202a331c06100310ace3ad82b30eb10ff64db87a11a8d074e0e98bda84a70ff4129459d9632189458f435d8a0e0d72289c5591dfa169a27bc4f70b2112ee4d7871088b739740394207840e2c4203ec07d1701073626084bb0399103e71a876d0ed2103c297840285370b6c14d444d8316411a1e0c783194e0efe3b385130f990a3e6b0931e80f7303c175807b00120a3a1a5cea103e10abe622845885432f743b341c98f6a1e1440290b707822f7474241b785d2087200cc019163903fe4c9899118b6305c06c88108033003c5b0871f08b600645b1800f16c21cec560879505be20146528c2e8047008c87c40198e8a2b6c1df8b5b001e2d841a5801916120b9402183a31c36264c59f82af039216cc2ea87330c462cbc3368b5c8033003c5b0871f0032003c07f8b3f036e07244c88c1716c20a84361440d85561e42183c7670a261f42150cb65077e11b47248f6b16be3aa46a541c9801e0efc5ad8b61055e17545138733165e16645ae41b7801e0efc3a28adb16b62d84150862301fe2cfc0078b611326316c3fd87710e662d7465386c28033003c1df834b16c21d1456d8b5b13e21f9c5a68a270fe226444cd8bab191e11340db80190aba156c33e86810b3a012c6b54019969a15742ad8323064e2eac0078b61077e289c5ad89f1154a1d5c4d88d230032083c108804b0d2a438464541b78e8a2b6c22682e30646003c1df8b6106961f9c51387f113220c9c4c98b4d07ee26145af91e90cea28bc2d340ff860e003c5b083bf16b61d1456d834b150e264c60f863918b6198c2e5856513e21fec3ff83a90d7a10343f380ff036e07245794307801e2d841a583bf16b62a1c4c98c5b183e18e42e5874515b61fec3ff84f10afe0c1c0dbc00f16c20d2c1df8b5b150e172c3a281b715b51af660f891b0af21bdc37a83688cc70bfc3ff445581de113a1d6c3e914ed058e14188df122225e41d6805d02ce058c22a878083ff0ec418f831b06c607fa22ac57f08aa12e22edc77b074a23da2d7c3c71cdd0abe0078b6106961fc212cc2af04b10efe1df8b1c87ff1e647dd42298b5e08a21dfc3ff0bb61f140d58b630e82188c1df86bd0dc90efe1ff83bf16ca1ef44a443bf87fe176c0d58b630e82188c1a5800f16c21af41df41ab8f8a1f1c3cd8ca1185e198c0de84270dca0b140d5853500351d061a583ff0bb61f143e38771001e2d843fd89a918f21fc42d986bd0dd20d243738fed1eb6109c162801a8d7b176c0078b61037a1d0a2edc00f16c2176c59791490d79199616f8ca289ab22a407980ef0095114e171900487ff0ffc26a86650922114a39fc54d0f99096615382588ccb19945ae469b90464b1c5124665801e2d8439f8741165e323456044d589aa153422d45db801e1ce45b044d5873a19945b1834b001e2d843a28adb0f9a1dc47f684d516ba32c40de83b50dd22c242d9900a89ab19945b1834b001e2d8439b8ac1191a2a9459785db11ed04b613482630d36006c26584d5025909663ad875d0df2139428b825909850ffe0078b610e8a2b6c45a83dd0e8a2b6c35d800f16c20ffc5b2866516c61d7c2a2854d213617cc5978af31612376402188c7132626d436d90050fe2170c0b0475f8ebe1f52332c75f0faa003c5b0854d165e199483745f387e633221ffc75f08020ffc2f9801a8ebf0b7c2294757969a2bcc0078b61154a28bc72389a48e8b003c5b086bd001e2d844c1871e8e8732c438f472f85be0d8c211472d8efa062a395c0e721e5066e1ac909b084239040cd8091043e0cf228cc08f0cb616b480186e103761464209870504321fac086833c8e0b31a411446b7862e163228cc08f05be108c84d835d24610d2e229800f16c214641a58af28a33146435b8b5d163a07e4008920286970d2c5524641922e12e228dcdcb248114660078b61116a2b6a22dc00f0d862d82229c705158110ce0b3861085433e8455241c985fa0c1c2298641154a27c40078b611326316c61e819f054206a444d830705fa307c22d857b0866072222dc5650fd61032229c99318b630f41968c1f0aca27c43fd85790afe3f9c2aa84f1033e2a94150845308b506de4c9832d183e15940db87f9176a4c94186432f8dee08720dbc993065a15945da831081ff264c1968c5b05c61cac07f812987523e4c18440ff963a03fc10889f1001e2d845b28991182e2eac36d82e31326316c61e899b191e15943928721102622c41978541075e2ed45528129172206da07fc9f1001e2d845b2873b1582264460b8bab05c6401436d899318b630f44cc8969183e35ac07f8c911722146c399873916b630dc5ae8b2f16be0b7c3c1914281ff15940f681f1038205c428c887520ee1fec7b784f11b6e03fa395c00f16c2174c552471f8e662d72382c00f1e611b0e39c8b2e8d7b1cec56046b7801e1ccc5b046a196ba01845bb46678fe2264463f90770309))) (q (q (ReplayFast.packedGroup 6 0x1fd22e6c2510b991fd62cf86ed06d626dc45e83e320b626f43bb87750bee0f443fa83af02e21c2c7cc47f58dda09440ee85cd8422216a0efc6fd0eba17dc2f685f90dda1ddc2da807d0df21dc43f7800f00921fb41e881df20b6054c33e41df864617dc2fc86ed0eee01243ba87710aaa1fd40ef841b075e23440b8863b0e6e17ec0a98819136e249445e8f991e961c3c1aa85cd0afd1fd633e825102a620644da88d70fe9054e0a9865710051fd61c2839d100901262a986251166416c4a083e507ce012430347ef85ca0f443f6cbf30e3d1be637e86f90eb91f9605e905c834b18640d280188fc73b8c19b861a8fc31cd429145b58dfa1d742da86f988021b66631871e8b6b16d46e7467d8e6e17ea2dac6fd0bf2198c31285b50ab217b43ae87770dda165403487091aae337449088ed0c0e3ff433e80250e3d19f610382f10cf917a624184511d2d0a6e1ff86c084eb0b6c7c487cf04ea07dc14d4275857e09d21ffc5e907fe0152307c60f15a502ee48c8583130a0bbc0e680ba8b9f18bc2a985ce815f1bec37c8c1f123235446ab83691ffa02bc345460f87a241cc3f186d90fd21f841e8860f20ea1fc2307cadd07a2183c2e58ed115ad1f8e36083d08db3198c3f0806115c21f8c57287e715ba0f444ea8ad90db203c23f1c99b12ae26441938993183e1f8456e83d10cc6318c3f38ad71dca2b643128d511b762a5a3f0c3d10fc22acc02b86c08fc31cec1e840f18ab2264c078877921b502c63dd80b08d730bd41a887c500862aba356c5531ea6162a338c2e5229d02ee3ee80ba8a1f19fc287412d9aa604b2036c06d223117f62fe86b88cdf17f4337466b8bfa19c2334c5fd0cd5007e2fe801e8c3f17f433444db8bfa136a00cc61f0031186630c80188c37186c00c410b821600620a2c1450031194632880188cab195400c46598cb2006230ac615003105060a08018828f051c00c414d829a0062266c4cd0031195e32b80188d531ab400c469d8d3a006234cc69900311a5e34b80188c9f193c00c464d8c9a0062325c64b00311926324801889af135c00c44d98d520062264c4c90031134626c801888a7134400c428b8c7a0a2a1a2c34508a51f563168c3a8c574be431544ab874a12aa28cc3630a311e3e2e9907a811b0234139429985324f423a9d1ff0a6d171663e85f6854717ac15144e989d238ca1b4c5530b89077e014836881273454049405b80b61fba015c02b03bd00b601687528d1700b434542178122085a149cfed05250f7e1b183de859b0b342fb421b8f1e086a3d1cca10f450c4e18985f880cf019c38f47c7930e081a3e2d329040d1ef69aa85368f6b4cac1e847a1947e09ca29ec53d0bf5188666785f68c3b187400c434f869e2b4a117c621003105666b881591369003e007822e8be3003c2f84287801e0a1a034c00f00d103a600780e88143003c0504195801e065205ec00f01791e660078820816b003c05a4797801e35ca3c5c00f17c11dbe0078a8a8ec7003c431475f801e35123aec00f23ed1d5e00793908e8b003c9c94743801e49aa352c00f13291a6e0078f1e8c5b003c8bc4627801e461a090c00f0241183e0078a1a8c1b003c5214371801e0dc22fdc00f159117e60078b6a8bef003c50045f5801e17d22f6c00f16f10dbe007836e8b3f003c57d4537801e2dfa291c00f166d13d600785f889c3003c5aa44d3801e17da222c00f0bf510060078b4687a3003c57143cf801e2ab21b6c00f0fd909ce0078b728323003c13940bb8c0e18340c880ba85432b943148adc85171df486d8e3912a6138436341c99d6a156405b8fa311de243c304416f8ab2407a0b5c73315510416007810480c3003c1b681c902d61ed4030801908022c945bf8b730fd21f9c5aa85590dd605bc3b88e5f05161a6c5eb428b801e3a8c05e901e82df0a2c007836d039210045b98b250dd6018400c87e716aa15640b580690f6a1fa457d8b7f1d4605bc571876705c612dc477890f0c0d0a2e007836d039210045b986eb00c200643f38b550ab21ed43f4816b017a23bc4878741096e1d9a0e4c7b50f0a20140e482a1185d072668883cf03921ed40bf83d10516425a1e7c7850f6a201415083ce880310041bec4d306fa0db40b587e90fce0fdc0b791e90cea41cc0308019088a289c166873316ea2d4451d91930fe2264c4c8899b18f2316c48c90db064e255c6fd8d9f0c0e139c6858bf9089a1b1a269c36d02d62e820b7c7b51b220fdc74f836d188e07fc096816f1cbd0df61b6816b174210041b685370fce0db4030801906fa11162ac826486fb05ac3f3836d00c2470c1be87331e190df60b587e7144e1ed41b68061003218a41be89531f921b1c16f90e886fb24643048c5b0c5a304c1be891a88030db4a01416b801e05ac592836d02d6500a1adc00f21922c92110c00f15f62d542cf8b1084034a94133416b8402100440f8e1906b611140b590c50bd905ae100822107ee0f741b687e70fd220345e08fc902d511162a293410c4d05ae0078afb017a2d545648b73155a0d1c0b5435b84420db46424267801e4a82110c00f040238642a2881f0fce015c16f912f1cbe1e240de93410dce42442fb4201801e0db43da87e923d20d6c512906305ae3d9421382211d4a1dbc74284d304ce0f14100836f00ae4b32110c00f0f6a28948f4906305ae) (ReplayFast.packedGroup 6 0x26dc6a587eb00d100c63f58756801b054c13985ed0ee21c7c36c85370ef61de40068031040d097e67d8209868e0f3a018c5370bf2329c38a852308de0a142fb89830d5e0f440ab8043031626d44f18b9105c1003636c85370e3e054c13980e10bf217b43b8800f00620034270806927fa26dc6bf82091c0e097c1e785fb079a0a242cf43cd841e4e52104d3fd136a316c4db896710fa1de43bd85f707a2395c6e682c900d61bfc34a8935041217ec3a384810b7a30dc2d58203042203b498c859e841315749fe89bb12ae26dc4b389b50de617dc39e802b0412073c61b824d0b2e12142f383ce801b14dc3b88595001a0bb2177cca70a45003637983730aca17dc3b8898307a2248c0068de50156042c18289b7136a0bbc45943059022278c33a83dd0c360e5432890ba85df1bcc3bc877b18b625c472b806b037e228c2b1843d0872244a006c3d10ef21dec2b285f70ee2259462d89851cae0bbc0358009001a22b2177c969137220443428b9113c625944b886f306e60bbc129843d0ec10bbe37983730bee25944b48c5b12e226e440889e3172219d434282530ec2349c25b890d0c32017c12f8e5707a1094e1538252806314dc13985f90ee200c4176c5fb05b3329c0da40318c5212a44da8c5b0ffe0e7413985f713060f4472b86ff126a0b6401883ce85b3089c3a340319376255c31486790bee175c01886cb0b3e06bc14ec3f124810a1639e85fa839b196437c40e181c21c7a0dac73d0a4506ce17187e90b3d03863ee815304e617e43b883cf036a167c05e82e307a20ec407081b30c46097c14281cd0af90a163b8815304e606d405e859f05c60f4407081b3079a097c8bf866f0ee2054c13981b5017a167c17183d101c206cc12f862307620f3c3ee85f900e2140c8729265039b04c40e684e100d20c1212fc6510caa01cc0fd925304be45a4700808a836703840a98273036a02f42cf82e307a20ec417782ed079e17e42f685f70ee20a74659853705b2198c03e8285036618fc035820d085a187c1ca80190c3614b42f9461f828e042c0f98e8904be494a142c6750c36051c6fe41b38bda1de417182eb0bf217dc0078d4b1b3a26ec2a7895703660a1216cc1b50b3e0b8c1e880bd0ee232cc29b83cf0fba17e431482d90fce311c270806902620c161828a2285b317b40a98273036a167c05e82e307a20a743b88cb30a6e17e4314877905d60f3c3ee85f700fa19e4148887d1abe13840e6800f1b3a05742a740e1880217e40da859f05c60f4405e87710c3e32cc29b863902a609cc70385fb07620f3c3ee80e10eee0c7c2be8131039a1384034830500c907362fc87e700fa003c3ba40e1880217e417183d10ee232cc29b86390bda1de43bd810502a60bbc17682eb079e09cc2fb866300fa003c10780e1039a19d4342868313c6186c1f482d88eef10042fc85370c7204141e887dd0bee03240738579188e249403e876f8cf20a42323d3071f99187e0da859f02a609cc05e82e307a2381c2fd83b10ee2187c5f985368c3f188c082840102a60b8c1e882ef05da0bac1e782730bf217b42fb87f70ef61de430f866300fa003c10780e10d0a1a0c0e689e307ba0fa41ca82d98f32039c2168fcd021507363ee89b7136a24944b38c5b0af215dc61b87ff085e0b62070c7791a9636744dd854f12ae03820dac7dd0fb6054c13985ed0eee14dc0e683590c8e188c3b7861f08020414331807d036a1fac4da80691a951dbe1ac8e99083e076a323c5370ee21dbc14e83590fb617dc4c185fb00a20a2420080890fd61fe40ed90cf02ae377c81b8bd500d6081c06e892105e210b432347f98bea1cf429187ef8a923c22144c35905111dbe1ac85f90c721004144ce9903b611bc2c48ca70edd07363bb85370fb6054c13985f90bda0f4417282070fd20fc403e8289053a0734314863908021fb400c839b0c3612dc1238675001e41ac6a5429d8b6604147d4860c839b0a243bb83d105ca081c3f4807d07e214dc19183cf0fba054c13985f90bda073414e8d1708021fb4879861b073a19d40078d9c8fdb2f3c2c8858d08da1dbe3f584f4853b0b9410387db0bf217dc4908c1f124a305c5ef8953135241043ff80d9073a20441c98675048e1d8425b861885131ddc1e882e5040e1fa403e83f10a6e0f3c3ee815304e617e42f685f70ee2188c1448401020a3b5c4908c1f124a305c4a989a91de241043ff8c3d073a01ac879839303da05cc14e867303a61486281871c8513188c1e882e5040e0c8c1e785f90ee20a240e68ca70c190a261f886510caa42ec94b807307260a2412f8e010215073603e82e905ce0b9429b877b0fba17dc33c876f039a181c48c8953136a4104778852110291dbe29b87dd1caa0eac4d1876f11da43723bbc7711c62081c1728bf307a11dd63ee86791e56204237cc65700e50c6618c831b01ce15f61cc8d3103a5024e384857c812302440e9809282a71bf43ae81530ee2081c718871e8b6b17e433c8f3883bf00d440941538dfa1be42f685b50eba1ddc3ba87710fde077c3f683d10bf201f433c86830d0a17b43fc89b713c6054c03147f98bda1bb438f88bd11663d842ab87f9053a1cdc2fd82df1c791fe62fb81f10f32062c0ee8f988d531aa426c801a8feb20144018657185d077e3b885ed0dfa1d742da86f90fde01f400781df0fda)) (q (ReplayFast.packedGroup 6 0x14cc27e838784c206d21c2c54b0bf610040d781bb079e01441a380d3070a11ac39f87d70a8e0b5c299801a86d710042a9807105ba0dac0d783cf068e034c8a18385879e1004291875f10fd0dae9848e3c84170b7c0dd8ca3187d05761b0813301c200343b8871f05be45246518e3d217649241eb81bd0d5504ce006877102661e9439f85230e7a17ec81a871e82670384006802306c2167c2f6877102660b8c1e88c7302ba31cc1fb8ba50762405407381951f9a48ec6fa873e82bb17ec2cf82e307a21dc439e8523026b43442a68c4e82671bcc200862f0aa6167c14388b112ca248438f87e709c210040ae8983079e33941e840e1804610042cf800d0bda17dc3b88207017a1c7c09a875d0a6e0384331862f0aa61bcc14388b111de259445c890f026605744c1820b07a1057620086630aa617ec10787310e7a11e4291854d0e7e09848cf87bb0896006c66e81bb17ee18b2099c7a90f561d2c0ae8eb881c317b409a85370ef21dec05e8207004610042cf85f700fa0f8c1b5862f026626dc07083a7174635c4607806b0f5e1a3c0f6436b86d6081c2cf807d07c617b405e93f886d7003401184010aa2138434b87d9040e167c03e83e3026a14dc3ae80bd0bda17dc3b8800f070a186430d84b70262399c1b5815700d60ebc128838b12ee1d821b5c20707c60daa1c2c3e30c96193c1b5c0730d5e17ec1b58325079d0dae463804321a20f421a1c29517cd0a062238eac8417178c1e741358e3e00343b8880507923c52099c5531ec222cc37d87510e9e163c46d40e191b226dc1c38385026a04cc3a6824f02e2206434681ec80471c7c3b880e100461c520d1c4810e7a37dc2fd892f130642e41e8409b8de61204781404b8e7a19942fd402381c2008c291859f001a17dc3b8846f013614dc14085b30bbe13841e780f703460e7485d90cf040e02f41e880430686231c49791a9178a296c105807d07c2198c2ac88531886012a0d1c523079e177c27085810b3e068c15ec2df0509068e07b85b31c221f3c3eb8c6b0da61b7c213842b0e8a17cc162833f00fa081c00d91a90346232c30e88f113bd0a06070846f001a008c3b8828106d601f421c912f057a44cc00d443985ba0b5c8488073129206f4371436b86d6148a1ebc2df206a014c71e82c3047d0dae406846f050a0b7c81a86af1c7a0b147124281801a0384011859f050211bc04d8537219e0f4485d8207008626d42f686630c9201f42c6836b0cea1b842a28bcf18d61872140c59f05020f5c03e42cf8e7a0b3a1ebc46f013614dc86783d12176081c021892f0a460f3c3f384e10ab24082140c46f013614dc86783d12176081c02189b5118e148c2cf87711ae219d434484e1050203b42d88c2d0e7a14cc167d0350bf50a061e8859f1152054e1a183ce81c300343b880e0804700343b8802301c33d243ae402387fe00362fc800d00fa198c01184010c4a154c38f85ed02a60384379827305020b3c4c183d106cf23841e742cf8de617e433184010c4a154c08280510fce138403480c30bea14a46e242818e3e054c13987710a460a1416f87d71c223c02011c00d00fa008c3f380688047003403e8663004609b62ac8dce8463329c16f826d0e290576099813506cd008e006807d0e3e054c13980230a6e17b43bc877b01c21f9c33185f90a6e18a437985f709c222c447789a312a223c448787ff13f61d04304815d097e113436186c6838f181c76e86ca81d70c6c18f81f906e1030e7728cdc809b17e42fb84e100d2030a006c00d0e3d012671e87cf058a0afc1c9402b85b6069a006c77102a609cc070800d005601340758049076e202432c865700e607dc38b404982a609cc070800d005601342f68401009203ac70383d1044e003c2fc8537038e08b63f5859e838f1bcc2fb822d136a278c5c88e4f07d2075c0f681f1121a01ac61e83ab01ae26a44d588bd1ec222cc4ba830f0836071c693422d8c721de43bd85f7183e316c4c28c3d00d61bfc0c583af126a08b44f18b911c9e0fa40f8422d842217dc4db89bb12ce255c61b8747093e127424c857f0d8e1b4406a86850ca503ae38f820702a609cc070800d005601342f686f3001e10042fc80eb0a6e18e44c183d10c4e501c1d189ab0aae15546ce8cad12ea1a14341809f87ca027a075c7710fe9027e0eb8799121a0f5a026c5ed0b6a1002015c02b0e3d00c685a88050cae42da015c5ed001a100407080310055012627080691e0900ae02485fb0e7a148c13e859f01c208b41f483eb07ba083c00684010bda17e42fb877101d60f4414085370c7200ac02680d707562ff2026c7790ef601ac37f81a903da211c45b86831722013404f82c9136e0b3c44f8230850316d43fa402b81aa1bcc3bc863917fa23841d585570aaa01ac01581ed1b0a31545c840eb840e17b4379800d080203840a982730bee1dc417a83b101d63f3418f81fb202a0e546848df50a6e1f343bc854900e6055c0a3854f0d5909f62cf82090bf508b62fd859f041e003c12f40498bf617b4379800f001a100407085f90bee1dc4024827d0b3e0f8c107871f0fea14dc31c93f9195a2e8c67d83a7137a08b403585cd075d09f62f680e1001a00c420040498de617dc2a986790c4a22cc3ef905b009225041f383e5050209f47fe8607026e130425f811110b61e62018c6f30062) (ReplayFast.packedGroup 6 0x379405d43b390223564363421f8c5e0daa0b7c16f09c1054e10f907502a60f42181d04512ba316c48d84a30ffa4be472b855b00be0c0c47c84590e210e1e0a0861a86870b7c81a8e110d010cce22382bd89ae0ae634c861885630ecc1da8dfe807f264460b86790c5200fa13ec4530c3109d63118618843f41d42cf4203828e00620d6c6491421057e62d86b90ff62b920aec7e915f9055e2f98394826b120c106410987fe06d205dc10b0c3502c6639813480ab13843b18496807b19f4139402384ea0a12008c71f001b003408484010022424416e80230cba1d7432f8771068609f2008c109080200f400680230ee2015400883f92136104c20c85451e6a1f4c3ae852f02be0572008c00d00aa1dc400882b70666202a008c0230fd6004400680550376042420080bb040e008c27080b100361fa416b807d0846080c1ac83d081631384008800d0eba01540dd8109080200f405d820700460254058807d04060f441ac911f0e5e40dc10f81f305620cf2008c77100aa10743eb85ed001a1bcc01185450fd6004202ac109080200f400680230bda1dc437286e30a8a177c02a86e50a8a426c2a5842705ae0572084c03d001a008c3b885650572055c4058537057a1b9437185ad0a9615142d983d12136109c21282dd05ae0cfc039801b079e02ec3c58207021234840a081ac857b0ae43b8800d02ae202c3ae803d004602ec10381bd0aca0af41e885ad03b61fac70286a4857b17b437983cf037a06bc405853700860e8c43c83eb0bf61744291843909c215441e1415785720034011877102ae37c416e827d8fae384436e827c82af0ae400680230ee2055c29183870579111e325864f00e50e1e2a286dd2136490414242bd857a1f5a0abc565007a003401185ed0ee2153439f87d705ae10e4270862d02ae1fa43e14157879e1e943b891490a9a1bcc29b87790ef6188c2fb850b016214cc03e8261070e112c0ab864f1aae01ac0c586891242220460b832711da20644a381c91ffa0b8409c44398a9a1f5c16b914900a21cfc3f485e517110fae1af91490cca0f860298b8f00e5048e8a481228573008c3f582b8878703541a686708667152c9b042b9807a00343b882b90a8a0ccc3b8800d057205fc1c3c5451c221f3416f82dd0a6617ec0398503070d0ae62f680558de6004627080110aa20ae2008c00d08020f841e383c30eba0154008819487c310041f08207001a008c27087e900fa0f441f5865d04050fae1e8840107c2081c3b8800d004613843f4807d07d60adc10143eb9e923f421f0c00d2176196c05d4203804600342f6875d0a6e0ffc021852312ca120439e8c370bf6080c1af82df057f014c12142b980461fa4011800d0ee20ae41e883c70b5a433c15f875c86674d8437242bf99461f3416b87c2857313841ce800d0ee20ae410390bb076e1d7433285fb079e02ec06a834d0c46140c672892b10821f0438e42b989c20e7401e800d0ee20b94988892111720ae43ae8a67079d0ae62b2839d185e152c33086e10be20f3c68185fa84fb426c21341cb812e17f201ec0230ee2003401e81cb00360b5c3eb854d0dae148c8848284807b151401e41cb8d4e025c81a873f032905760ae909b0a8a1b9420c8e10838b151429793410a3905760ae801b0a8a4d0403982dd1c2105760dd92410dca17ec2a681b481771dc4960875d001a02ec85d8e050096148a070c2d7057e1f4a05dc0230ee24b043ae80bb07e20e4c07082df1f6103861f8842306be3ec205dc3f106b20ec4660842303f607cc16b826f2029008e006877101c202ec38f815d00460ec40e280c58c96193c06241c5879207142a6873f0fae0ae400d86990a5e18620e2ce070329008e38f800d01c202ec3b880230c96193c85d80c580e60b7470887d70be64962011c59f07a202ec331807d0e3e0034070815d19ea14dc00785ed0ef60dcc01184010bee1dc40e283dd06660f3c05188bf12d225d413e81bd0de631b42a884e10d2e186c30c81cb018a30dc23c85b10bca413213ec3c906d609f400d90bb05ae328a1e4c14d0d3a186a1b5c5450d321b92199c0bb0cc601f42cf81c507d60fa41ee83d10e3e0034070815d19ea14dc2f685f70ee20e741d5806b03da142c13ec27d0036082c0dd836f084909f633182d70091071600680e10e3e057405d8cf50a6e0f242cf83d105c6198c03e800f0bda1dec01184010bee09f41b583ab102633ec03589b71afe3d8419983cf1b4603bc0e2820c87930f440a9859e86d70b8c67a85370ef609f405183ce84fb198c03e83730bee22fc45c8975182e2eac40c83310cea19ec0e5c7d90aae155430c84b70ec2300c0e5847482bb1c7c05d80e1001a1dc43ae864d258102ee38f80e1017614dc3b88e308267492400d40bb804610042a980e106e6167c00685ed0bee1dc41b0877b0c5e04cc03e815d0bf61c7c1b5806b110209f40de820f0176259461b873d08f2148c2a687d704c20b7429d427d8bda008c07084010ef604cc0ae836b0bee01ac440871f001a1dc413e438587d207b213ec5ed0b3e0dcc2a9862f00fa17ec2fb83c9041e02ec85d8965249230dc39e852304fa1cfc3e183490b6617941e784e10d1236821b5c1330e3e00340ae85fb0046100431783610aa603842cf877102ae0dac03983850793152c2fd87d70f9a0b5c04b801b0a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x7362cf83d102a613841e780f705c6100431680d50aa2246c3ef903f063224bc420836507c6310c610830b04f6094a0d5c00505be1f9c13f81cd0f2a20747e281ab05a21e549be84ff200106ae002881d0f2a06ac81a427f8c0600120e6c00518c61f9c23d82010a060b443ce800505be32946178475039a201a051c2e301aa307c19680a3061a308413f870d075e4cb40b842d1800a0b7c6528c2f206a38f44058097058a0b4223ac2010a0611d41c8847b0fd63b0c839873316ce2aa423f850488eb0804281847b0fd611d2281c00505be32946178e6e89372794570447b800a0ade00b847b254a008a0d5c00505be06ac71e8fc5058a152c6179259056d008e011800488f7001400b847a891f06ec1fd842888f70014952864488eb0f4420087970b3e17e41e782e30a0904ae06a82e311de1f7c4708961191e210431b863b0af6368c0f1847b004e03bc095446596ce2bdc3838b0c88bb1fd43ce8ca1039a337a1dbc005076e10d62f98426823f047c054400180021a2a202cef10d8e1b2c22e805d052d0ef61a88fee80db11d426b806c86e32a841a88ad6865f1aa415642418aa6189412042ad8a06186c0a6801a82ff186430d848f231904de8098a98819b4a7429e40bf85d6154c09b80ef019a02fa0bbcad70aa22b6201bc5531cc5001600280370e3d001600282ad02ee1f9c77240378bae00146d4900102fe1e54156803702ee3fac6ee91430fce1bc218cd40f0eb50ab6156871e860303541e742ad8bae001401b860f0cc605dc1a780611b5240043ca839d0c460ab45758b1916460b8c2a986f319ba1f7c22588411c410ab63f48004839f084412b81ce852b3874197891a84070dc418c40378e3e00dc0bb8cf9020900de00287e9006d05ce91b8bef0d1500dea018173006e10d20b9d22d006e0014331866113262c8c2a98aeb14ae2c0201bc0050cc619842a9803728060ef45c58c33019203aa01bd4030c464002005d0c1077a0c04650917f02e615f2002c71f052a05dc082800b052a0d3c01b80050f0a05dc3f88993183e080c5a58b6f0aa618942bb844b0e2a1022101c17700160d3c3f88037000a1d242b18b1903c318940f0400b8e3e2ca401b80050e920a540bb8b19163e167431881e10fe21ccc0058b2083c319e42a989931322266c2e08c1f1232305c4ab80310aee181c48e8c270862078201bc005052a05dc2eb8037040610d4156806308090ab63f582030f0a37948e482ad0e2a381484181f708c21abc26b8659028a20242969087027a1192202c005006e080c58040378e3e05dc00285d7006e10d43c28295069e2c040318de523920ab438a8e0503ee118435781450a5a19d45948aeb0c6229fa01bc0050f0a101400287850932126c01b912d18ed00de85b839704c600dc404449b8f0a126485b838d0a59080e3c284990406101632b85cc8407126c85b839507321014131801b00e6135c32c82028a5b194c30d80378cb201ca002c0050e3d00c631b8036800b0a540bb8105165200c400285d7052a05dc58c85530ac619e431285970fe20d3c591852d136e0b2439d89251b7a172455c4563852a2c7a018c29502ee04145948005245a264460b82950ac5001614a8177020a2c8c59480310fd600122dec0632111001614a8005069e16f2002c5d7006200144bd403180622ca2337c73b156900c63d380310ba22a3a018c0310bad19860bb8b1888bf120c22f821d049e1eac4858d268cbb352c5b443298a820ca2329c65704f9193616689d48c4318844f646319632172c58f4301877a2012018d0b5006219646334295852a1c7a16ac95d183e246c1808710852b0b5414a940285ab500c7f5879519f21cec39c8ab9162e450c16d82d50a9a1cfc6f887c3101614d49748ddc8c3f2d449d28fb6852b1e146008803052a37c230ac7a50e7e4e9a14ac2950e0505ee60b914c800b45f49ec817b18ce0012304c62d0fe110362a888131a0e2f2c20645fd98f606322f8c49b0035179e34e801a8bc7051430d426b84d60522122d30701ce2fd20bbc5d7195205dc2eb90011b521e5412241b785ce06da2ebd4030e3d17466c589b68b9b114c00c84998932053477c417782ee3d743ca8f4882ef19742f5854d13e61ba40bb88068b7b2c7c58d8dd30fe116d63618aeb163e1fc46b28ff48b2f264460b85628b1f3edc4088679169d160600c8de70c35158e2968b1e8ab71b1c29dc6770cf22d62296c6791e0d14a662989cf169d098623c82608a3b1c1403943db899a022a1b2c1971a0908e603c8cb11f76149c039836504724982088c5f703de044447f87310e7a121a1c0c7dd07021822056c4010aa61d2400885f7115e22cc82d897512820f9c3ad82b30c6202b2025c59f0fca081a011c51d0a46012c6f883db0f3a1cd41398feb0045012e29182670f2a012c15b451d802e17ec67a873704e5140e26b8618858301cc18d84d3058112863258447219e0b743c484a1085513f6861808a8643420c0d28320897f114c3b6449f8c5e25b224ec12d174912660a384131d0e042a209c4d10ecd1046209916f0822202c86b90f0892f010c833447584c646442f9861524a1116626b85f2887313747f1821c8667135c0368332883b42ec0a443f98cea18620b1c1d712fa07b431c8d690506058c3c08f9d052e35821f5c7671b22114c03943c39246) (q (ReplayFast.packedGroup 6 0x408280050a6e17e431c83d104e61bac02e86630aa606cc1b3405d892a0f44139873700ba167c1e780050a6e0b8c1c1807d04e61bac2fc86390bee03540958bfd0aae15541d480a3118e254c4da80f31de2150419883e90f320e3c6118c2080bb09cc1e885f900fa1cdc2fd805d079e001429b85f90c7203545fe839d0746081c056c3f10a3643ca02ec0050a6e18e41e887dd05ca081c02e8ed7079d01761918921124a138c4d480f50ffe09fc3fd401d803a1ccc56f8351155100b631c82fb05ee20ec6de401d8722001400090730e6627e45ba8ee716ce386c54385cb161a264c4c8899b183e316c8508c1712ae2c843ff80f50ff60e741d4874906fa1dc440d84ed16ee13c46b080850b823bc42bf849901aa43cc14b83ad15ed0006000815300ba00b2000c00104e61f84016800104e61bac20083d1015a1cdc2fd871f229200743b885690e1a073200ec005000209cc39b85fb0a9a00b42d986eb08020f4429b914905be1dc431683cf01aa035c0ec87eb024e154c2b386970dc21b9c7f6844703760a340cb83a3040e0e4c20b85f307e608f4359801d0449065e1858b971001049e39b85fb0dd60b5206bc30d183a1c42056c001005a0f44171859f00bb1fac316402d800209cc3f0800104e610041e8802d0dd60c0400281b30cc6154c29b8fd90ae100b6000840107a209cc02e8153005a02b42a887eb09c102b60a9833f08020f4400286eb116222e429b87370bf60c047ed870d061e1c7c1ce83a305be108c1f88206805b001403e84950dd6100429b85f70fba0b9417382e905f20bec17b8737005a1dfc4938451036e0834473890b108a233c697804f0e3e001413b84470bf6081c191833f0a6e0fc48a48c8d05be0f241aa89f708523be427d81af0bda1e9419180ad10f6049c07693191b6614d430c40ad8efe25cc4db8be31c1640bc7aa824900fe0fb440c402d800a1cdc2fd86eb0a6e00b43b891490e3d00b605689a91002190c0168926815b257c4928711015a15e202ec005000209cc375840107a214dc02e80d70efe0ea40f18309117e22e445e8bc7116226a4388856d1001035e02e800104e61cdc2fd807d0dd610041e880d705aa154c38f80050d2e14dc8a48c8d25761dc43d283cf0c46111c06a87fb24fe1e2405389a9135617b445e89751b2e2f8c7058c21032e145c12942d5800a100429b871f056f45243b8849f203e1a5c31192ba81af001429b838300fa125437585f709c21d5c2a888bb136e246c4588879125e25944908d07013a062c01381f10f66247440982ab0e620f3c2d08fee80bb0014000827308020f4429b805d0752078c25189a9117a0c04188405d800a00041e8827308021cdc37585370bee017416a871e80bb0b9c3ee805d187a190c06b82b706c90b5600282e705d200b4171859f05ca081c3ee85fb092a452416f83f106be1dc44fb842905aa0f3c26f81af10f20354013812e87070eac32180d717f90ade1d58643056e15e21b2cc9b0b49087e311862f043d0b461d5864301ae10ea15bc92b124a21044d483110e1e2002000c001072109fe3b8839d093243ca000c0050002198c0308ec30e662dd41b0849f03731fa423f400180024a92087c1471cbe1262000c73312960004839873316ee3f240028b751552043c06a8993183e316c2b8821f0c4603d40dc8b20800341cc3998fc9092a00145a885b90aa22dd4554810f06a21e3c4c9899120ee307c62d832d064e36c413f86f50dee000213fc00516ea010c5868aa916a2307c6d885b906a2154406a8c330c5e188c83b8bcb12362bdc17382e90d1610b42178bef0b5219d407680bb04324c64590421f8d2e4aea000ca17000107a62f2854d25761ba483180068373452416f8c8d0ee2397c3d28ef9037214420e6c8b112b622e42b987108357188c10f419d8fe226441938c171a0e199a0bcc7f10c9a1fcc4c9414d876a10d2056c643005901de0028b26804b05341e48c39088d008e2f9801b03761092002c6b50009005e2f6800f0de602b2002c017000a3f2200bc0050079002e49c8940800b001403b8005056e002c00281ab002e09fc0118b59169e2bc456c866318c601841718b3d1eee14145514023802e008c00281790c1e318c012873316ce2d0c57b81e9155105e60d58025144e005c005802302f215645bb8b6f15fe2df4573853b05c61bb447788f1282500960058017004605e42ac81ab000a01f40348797004a318c772822082f300140d58c630b5e01845a58ae716de189429d87d48047002c33183830d41005e00587e90811002e0118005002e4a940054023901a0b44011800505be0f1c1b18cc30e5e3964736819d19420d942084023839a008c761800b0356289c168800502a61fc44c98c63006e246c399847e804700140058023000a318c3c285af05a2002c16f81ab144e07341e592c1254a3294708866902f20eda1e5c1530e6611921b2c00505be3294617866c85a300141af82df000a0b44617879b24c2200a168c3cb0009073622e80048047005c952400b800a1914139879705a20d940d584e10802154400286450bda00343d3802300d2012c00581cc86cb0b4420080050c8a1e5c139800506be06ac27085510c8a17b416f87a70e6a008c2918069194a30bc668842b07ba0fc484d905b040e38441728ca11cb20f42168cc630009) (ReplayFast.packedGroup 6 0x441e881b3203e09b43314027804e02cc38f405b89464be472b818a804f02cc07783d100021384034807d0bf209cc23f85f70aca1bac39a8027002217b400793fd1b2e26dc4da863d0c7e257c62d897101d2128c5f1817100be09fc47c9028804f016c10387370e6a1bac270806900fa17e423f85f70aca063c3bf877d0e16046c4db89b5137622f46bf8c5b1232255c72b81bf004e21ac03f859f05c6246c1868559262e4f1c079407f8bee05c4440820709c201a42fc847f08120f3c361862900fe032c09c8cba823720541ee811b01e6395c1d5863f0ab2268c0d8882e80b71384034807d0bf211fc2fb82e5008624bc4da8b91102a2474408862b0e460f3c36189a90b56237445e805b03ba2fc20c7c373031e268c60b881507ba03cc3148559203e06c617184e2831f1fec71786230251046e3be877f02e21dcc1b98b91123a07b40c480f30d0e063a077c0b304e603bc0004035806a41440f640d99c9e036440888130d060e12077c07d0bf20f4423f85650dd61cd407780110bda003c0d88ce906e6046c4d489ab1346257c4ba8c171c162f8c5c88d4b13c626bc342871103c60a3208dc3730b2a11fc2fb84a325f2395c0d4805f031622ac480811b136e26d44b389711c162f8c6018c370a2a10dc243411b9722352c4f186850fd607c41f4859e81df0f3c37583d108fe17dc3a4811b03620dcc1c38e2f19d2436c4d487b10f661c9446389b5117a1fac2cf82e3005e0cd40f781f101de10e445281dd10ba0c2413d825683630f4423f8207045a057e02188c7092e1c94054415988fe0564116411b8e921cdc2fd873508fe17dc385815f040e0e1c08d89a9134622f460b89ef031d046e33c847f0c5217dc0af82070efa1dfc3758e570ffe09641ce85a11afe063c4da89bb12ae046c04087eb0b3e0b8c0e788b2823717dc23f86290cf201fc22681f1010a1b340d7811b0bde0a742cf407f80fe06c422686cc831f096433c86290efa1dfc5c8891d089a063c0f88951037116864aa89b71722247422681f103730624366415f8efa1dfc02181b9136a09645c88e4d056a29dc0f84005800a057a2cec0050cd5165e00286b88b2700148e142a1800a0a82074c00501d115e600290fc8ae7001469a456d800a2e122b4c0052305159e0028d768ac700144fb453d800a1d4a29bc00526e914ce00287bc8a5b0014865451b800a3d6228bc005222d141600291408a07001490244ff800a1a6a26ec00523491316002914489830014539449f800a281224cc00516f5124e0028afc88ff001429b447b800a2b9223ac005155d11760028b4888b300145b64451800a2e0a21dc005167110d60028b56885b001433943d9800a0f6220bc00515950fb60028b12831f19e460b881511da1df43bf862900be096448681f11c9e063c1f684e2870f03cc08785f309b20e1a12cc77f0e5906e61d182e50c7e03445fe40b38e662c84002873316ea02cc03083611d8606e4331825916a2156445989a904ce3f2402b92a484cf00145ba8e2f16cd09663f380b38e662c84002873316ea2ddc56f89f904b2099c05993a51d862dc430f8367136902ce05980011f924a94208d149218a0bf2133c00504b202cc3998b7516ee2b7c4fc800104ce4e947618b711f924a948a48367136a278c6a583dd0cea1fac7e79147239e3fb4949436786c2316c4b88e5501ea011c3ac8633033e130430081b71235099e05980011f9207a4952425981661ccc5bb80010c920c445a88fc9254a0bf47e78aa916e219d441e8c191a9504a608780f308b20062059c733164200143998b6716ea2ddc56f89f9000202cc513911116a21fc473c899313223a743d38c5b1232010c60b8b0d102a0f7407985590b7d03ce1e5810f1ca502ce002873316ce2dd45bb8fc905be1e843f880b301b719e413340b3800a1ccc5bb8b7516ce00043d087f11322305c5c88adf1326010c5868bab15521cec2ca89f901b602cc20487d90fb61c8457b80f308aa0cd206dc00516ee2dd44c88c171722264c62d8e5712e227e49d28b7101ea0d8440888130082011c34282591b8102ce002873316ce2dd456f80010aca316c1968043161a0f2c087840921762bdc23f891b011a04a40028b751cae26444cd8c171756255c5c883ad005e07c40e08dc110ce225c7cd863d03ce1fec65b80b301b617646b0811306ce0e52204c3cb021e4a5a0e7c2e30dd6067c0d484dd115607740e743ed8abe18a4262860a879719443c385cc878f18a427143b78cea08ba1c7c10f072a34c42f986a9070f135c117437d8d5208ba1b3c3dd1a510576002815c86cb120c0db4355800a00042f5854d191a452425685930a663c7464384928623177c32486971f9e1fac0bf41e983d243148a442fd8bd632348dd8ef885f73be43e687cf0a8a017217cc0051326246c0aec2e302b90b563f8899300862c0214ad233162d0a360ee825284ff077438082fd0d2a246a133c99b12ae264460b899318b638bc3148771076509260a4801a839b4b1c00341978d3a0e1a095c3dd1c49049e0de814c814709a4197405d85ae006a00ec5530529000602e81530fd20074000807d00ba054c191840107a209cc08280a301af1fac0a940a3800a1bac29b85f90c7217dc03484e10aa2161c45d9407102a2474362879080bb017400e871e80bb0074133801d0802))) (q (q (ReplayFast.packedGroup 6 0x255c7ce87ff172238ec1ce83a50106070440d88ab110e13c46b081e90aee06bc3ee8557248204ec1ee909b0716091c75b403b804e1e0c3a4807905ca026422e85cb0fe2264c4c881e111ae305c5d58b911c9a38ec0e088870fd600ea004c227092a013c004403b892613744548ba313ae00ea004c2e50b2a089c191847520260ef46c2839f020200240f340998086264c042c1050fe101e60138b050a061f1c5438e491326112c60f89150afd00d603c871f00f2009c1e8803500c6081c2fd85f900fa11fc0428159001a003c6748099036905662fd80b98f060b62042c5fb004e3b440da40358e3e089c2fc807d0bee11fc37e808506e600d427080b30bda003400793fd0de626dc4da896718b625c472b8041008e046c3ad818b114625ac6018c3709021d1a059c1e306d900d604283730bf217dc23f85650b2a1fac2cf80b305c617b4006800f0de633a401a89b7136a35fc4598c5b12e2395c020804702361d6c3ac805f114610f4601889301720cd201acce90de60b8c5c88e4f13c600d41f481c1023626a44d588bd116625d47cd875b04a609e41d483088237395c020811a81b3264c4c88c5b182e395c06c408585be17e423f8207008626d404284e102534ff46a385ed0f4a0952042c20708fe02140078497045902163c18e491bca248c23781590d5e19d433c86550bc501e603c8f25010a01e40318027211208e451387f113223c4460b8129255508e604281cf804e06167689048827b19d4783412987821e943dc8811102619d433c83dd055a0f2c0879016810b01e40428f24813308541b6408580f2018c0428f11004e289c3f890891322305c04c8a270fe2264460b873b158e4ff455f40998f06026409483cb00da1954039408580f215ac03c8f2500f2018c042812d8e76105a042c0271da20c4c0138ed10fd604b44c989911d22021462d8c17059a1dc472b88f70ff62e4433783a90c7a393c1d68184810b009c8448ed10fd604f437e89931322266c62d8c1712ae3a445c8866f1c9e0eb40f68979039e38bc6cf8085095213b43c040d9808e010406c8170839f009c38a8717124611bc14689a7217601cc1cc8f89021504f60138ed1070e0c4c0138099136e31e4096ce910fe1026633c878318a6204470783dd0f4a364409681fd1d120ed41ca407980f22ca40e78099144e1fc44c88079004e0db460b92ab0f06392438b83bf1bca248c23781f71df201cc06f813c839f026451387f11322305c03c802708da392495540cb8a2e352c24c4099804e032c36080270196074401380cb22be009c03c80cb0fd6073c11c82570626032c2378467013209b43b88cb1051a19e486d89b51e0d09b6065846f08ce02649be82db00e60a3433c8f070c1a174204cc783077e1abc6f28ef90286037c04c42579c9218349168991182e2c7c78386750cf2095c65881470caa186a12bcde512461c740ec81f704d908e623b82d4819711b42f082390b3101e601382df00f22b9c56e80cb15b239e43d2905704ab1e0c6538306819701e406586c083d32b3c23d8ad120a646041f180a911521d244cf803b04220952065ced1004d01e6013807908a2032c28b8a270fe2264460b8d4b09321e0c65381d0819701e401380cb08da074639c843a81971ce40f485e1087501e60e88027019602cc12b915f0c1a1fc4237807905be0a74658827f051b051c146429d85be4df2146c6550b01095e0e8915f03a2009c065807901660b7c12b427f81b60c4a136c10b04da1954328807284db18342c883c301921aa415d8c3484af18343f88991182e264c1968c5b004e1c5438c877103b21fec311859101922f3c65b8af515f2036c3d3830483a3009c0658ed106d901e616f80792702073e02189930fe20c4c2ea8b3b0373057c576411b808e05c203ccdd908da392403c8a27059a1fc44c98c7900862c2c58a8ae9161e0ff458340798bc2166403c811b19620e8c2938b0b162a2a6c03985d91f42036c32840cb85be009c0dc80cb07e21fac0f181d1144e11b464487f10e32266c0fb8c8f0aea454c0e78b6f16fa2d640788215994e38146588147252d07460f187eb07e20d7c16f805309ea090c6c9847303a2074c0f4846f08ce42ec3578143072d07a65198cb10e29078e3c18e491bca248c23786af02864a5a0e7c991182e0c8c40a891d0cba0c7406d86230fda1f8a065c0cb03730b941d1804313261fc42d9860d02371afc7d480c90c462ff2065cb0b162a1ce4581846d1c924ad473c8ed1160d02ce3c18230804f02cc38f80b304e61cdc2fd80b30196009c13980570fc103ce6d980f2819702cc38f80b308fe0f4403e81b90b3e057c10382e3004e000413987350a461cdc2fd86eb0bee32348a487a5019617b408d8367136a20444f1867507ba4a548a340cba2921dc423f80cb03d20bf4311816e8373009c00080b304e61cd429185eb0e6e17ec03e83d10372081c38f81bfa2920b7c1af83f10552158a0dcc54d08fe010c4da871f191a45241af87a51022204c33a83dd05261b820d8cd9108b504e632483c9021e0af42f84095812a1edc1a0411b8236000432482151f9e45241aa81bd0d3211a403985f32529046e188800081e70b7c1af909b047a0cf4211848f021a4292077c3f10725032e324812880ff1a3c40a40278166009c03087970cc617e423f862900c2) (ReplayFast.packedGroup 6 0x11fc31c85fb020a002c2f6800d001e1bcc6b4927f135226ac4d1892512ce25d460b8f8d1c162e449fe8d4b054e1a143c8811105c63d82005c5f908fe18e410385f70dfa002c4db89b51376249462d90a112ae35a43ff839d0752032a005c2070f0617e423f86390dfa2e4403c859f05c6393c1c1800b0076138402680cf1a8d002e2a98679102224743d28767096e071c303800b052d00ee087803b076a42ec1f584530f720df201dc03b010101e65c883230236154c33c84e3102a24744a8904b0f2100ee01d82d70d51013e0278b2900123c4401a8009009e3d34031812d0b9601e4580404f80123c940048f11001204b401a800900c63d342e587f1004e16142de856b1326316c31c87ff073a0a0c2e58c1f18ca266c4ab86fd1cae032c4c98c1f18b618e43ff82ff1cae0a0c2e58991182e266c4ab8ef10b821bf404f80831c56013a04fc99318b618e43ff839d0b96307c07789a714c615fc00ec0d51a49002601a800900fa1c7c20085f908fe18e41e88027020a00741b9809f0bda003400786f31ad249fc67489a91356268c4ba8c170eb61d645c88d4b054e12dc33a86850f2207c4117861905c624240a3851b1ec201cc26f84c2813f0b7c2fc847f0c7217dc37e87830062167c17180a5013e1384034804d02962044067c3dd0f4a028a052c0a5136e26d44928ecb0fe5029633c863910220ecc3d285cf12a5027e3c18081073a42ec41785cd03b21482040c10f007638fc26c86a903aa17cc3dc82c680631e0c16f85f908fe18e42fb86fd0fd61384034855100d626dc4dd814b124a21f44ab82e705d20294018817280d70c8c1b980d907660f1c4a8401d8bf211fc31c83d1004e081c31382e50746010c50189a913562ff44da81d912ea033c7268b9111aa17b400786f30952278c7b0809e801300d401386fd00122d2c2288b6f1412159c573840b1c362a1c7b78b15132626444cd8b29183e316c4b890a11756255c2b987ff05060e7417f80cb16fa1bcc03586ff130a239448383af003a15540568aff04220cc46b5819307de02043d5824d1a4d032e3a4881b09da13c436385770cea154c01d400980122c7c01a80090196041458c807700f31fc401386fd0b0a2b4c4c98c5b0c721ffc1418991182e266c4ab8ef10b82307c632897106e6428417f81571646453437987a7095201e20abc993183e1d2440d84f11e7615fa065cb1f020a1fc44c98c5b15a602643098076813311740218b04801300d4013800906e6215c04c8ee50fe2264c4cc8991183e316c4b48c17064e18840658add08b22d3c5e88c3d20ee371c06d810115ea046c5dd8b690de6011c4c2840d033e45440db411b8f060362080c7f113220c9c60b8d071326316c61e832d075a2f2c50b866681b7307c3178ce50fe503661f880d8819700d404c8ee50fe2264460b800910ae0dcc16f80270dfa040408d80cb0a1e036c0418ad882373b943f88993183e18844cd895713220c9c60b8c5b0e921e0c0f0811b086a145c26084931932247419582d2823718e43ff83b3073a19d401d4101806a002442b80991dca1fc44c98c1f0c42266c4ab8991182e316c01383f10202032c31c85850a1e1ffc1418ad916a60e741d580412482017c39c81af0c8104061f88991182e1d243c181e101b3028c08787a5252e204422983b6813300d404c89b718f2021204cc009006a215c04c80d916d22eec4fa845915ba197440981050fe2264c4cc8c5b12d230f4022804702e21fac57a82e3075a26141e980ff875e084461b40d990ae02644fa845915ba009c3c181050fe2264460b8bab0fd62bd417183ad0db60364317855302f2309c7b7844e81b31654087816107ba028c3dc86a9065e036401d40a3821e48743b4876707d6104c13484d7076a092204cc59505be009c37e85cb0fe2264c4cc899112d2305c5d58099093e11ec5c880a309321bcc6a589e30d0a1fac24982e3200a0ca448d81d7186e15544808739090d028e4cd89571322305c2e587490f06078408780a30cea00ec30d80d9845e13e485d40a390220ecc3d2862301461da204cc99b12ae264460b899912d2264c62d8c1f0b9616541b982df01b635a431c8c650ee217043ff8ef107660e741418675007602b40418ae1159e1bcc4f18041075a0ca430881d7186e059c48087390f2615fa041c99318b635a431c87ff0506172c4c88c171336255c77885c1183e31944b890a105fe013c37987a713c601e64c280d902361e442aa8907054e349a027c5cb18ca18e440d8af909e235841d6857f01aa0a5a01dc10f045e135c0ab4009806a00ec0048ee50fe2013c03c8ad708f6143c56c40799dca1fc44c88327182e0b9404c84350a2e117477488110e524072027cb0507da143c583403b95ba116404c8b0a801300d401386fd007600244ea8ad708f62b445708a870c72172c2c28993132231e414885db0ef2316c60b86831f3a0ad44f14009809e026424c845d0b961fc44c9899113360cb460b8c8f1722393471d89e3010607040f784dd0e72226c43a8847001210ea027cb050a060fb43e389dd161e2a1c2e086f3132626644c880ff183e316c4b48c170d06046c3ff89e311f607b417f87390556166c48d403b85be009c01a86fd0e921e0c01d89d515ae11ec56887b5150e18e42c280db132626444cd85c1183e316c46b8c171756)) (q (ReplayFast.packedGroup 6 0x3cbc06487eb20a62ec41858bfd1172305c6048e450bfe498a053c06d0d8201b48af806d03a2002403681110bbe3cbc2c4886f019230b400d82d72702010c05389b50ee21f3c3d282c51022357433a8fe90b61028e00d878323a501b6051806d0012009c1ff814c814701b4004802707fe003401a807915ce2b6482c9107152d01e6316807908a22c545588d21169501e6316803700f20b9406d849f086a11d422e850509321a2406a86f321aa19c4459905b090a0e841cf894106d20ad203cca9b160e4ad4883406d8012009c0248ad3004e0024024802707fe2c0403b80431326013e4c787f0809317942a68e5b0dc206f40038cb105ae450a01dc64f076a0dac099400d80761c7c027803b00fa0f4403c8009004e01b400780490bf606d420085fb010613842a8806d0bda1bcc00686fd092a15341e7862d00a203540518879118e24bc4b2811b0b3e04bc25784790b4619d4090412f88d6118485d929701de051c90f810a82430fc43168731045604bc0d78e050f1642ec73d80c482370b8c1e640a38aa21bcc60f8971130a36c4672875905ce0ba427784310d15020e04081b4807701e4004802700762ca403680491e4900ee03c8009004e00ec569806d009215aa01dc07906e6013c01d8083014601dc58c89e11636019c591855120ee063437987a71176264c4cc8991203a316c4b48c17064e0b9c1748c3d008e10340b88135186d028e01d80a300ed03fe86984748147013c01d8b190146434c54e40a3809e00ec0418b190fd6264460b8f071326316c61e8bab133225a44f08aeb164645341718345008a011c4c283d301fe05c2041c009004e01e401d8083009e028c58c4101831a3afa051c62d0fe2264c60f8b1b153a282c6d840838f06043c34b861b0c46192c327844707d6098c3d2840f07360e741ee8cad0d5e13fa01dc027001201e4036804901b201e4013800900da01240968027001201e40368049009e00ec316849506e63d3437e8139183e25c400e873b0fe2264460b8f4d0c4214c49148abf1faa2b1c3498691102604042bd86f30f222fac153876080db1e0c19985f301463be41e4864b00da111a01dc0790012009c040803b01b2012633280492176193c65880c480771a5c3c1810f00764a5c325861a80f3013c004802700f22b9c58a8b29169601f4228873916760e8c040809917822df43798edb0ce101e60278009004e01e423f85f707a2100410382e5008624bc4b289b50e3e020c291811b09c215442db8481053e0b4409085ed001a003c3798c37063222c4152824b12421dac4e3818a82af0b7c0ab4121804e1e0c1e884010106148c23f8043136a048440987a5059d04861f181210b3e17ec16f835f02af123c01a411b8b2a0f44103847f0d7608b402189b5118e0b941f18497005e39440b0408388fe0e8c040809909c217b42a886f3060219c203cc04f00f2046c0e886c10de2020a08dc079009e002408d814d80ee04f65698b01008604e208dc6bb004e046c24f847b08ba15a41f682e50132141424c86f3262222bc49088b912ea3d2c39d841722921dc43ad8759049614dc2728616813315343c18035228606ec34e82dd0131046e013854d0272307c62d811b13aa2b5c5688ad902ee06342dc92c31322305c1938d071c76199c13b85db088e2b8401a81bb0d3a1b9208dc043023504e64c98608823744744ee8b07160a06342dc810113222ba460b811b256a0384409866505be45241af83dd0ac5046e2a68783006a1c5c0dd869d07f64e7404cc4470dc901e603c807701321b04027807900ee0264088d3810086264c088409980f22b4c03c804f0132046c3f5815f15d5046e58280cfa1a62a6a04cc0091326316c04c821f241901e6004802701021b0401380090102074401380090102033c34b804f00f20384088c75f0fe103864c98043211101e6004802705be03843b88cb10c9e06f437185b300f21fc2070c2df206a38f4161875f00a61fc4121823f13260d7c0ec832d0132010c8298d851535020634b92bb0102193c65840cf809e009c00487830102033a06dc0431861033e3c191a081031a5c95d914305ba111a027c04f0e3e002401383ff22be013c004802701020ffc06780d98e761ce455d40cf8c920ffc03187630fe2264460b80cf01b232c40a3813d0c35036632483c9078619d434c881100361e9411a40cf87fe018c09c836c8103013c00480cf004e0ffc3b187f115a6020403b40cf8012009c1ff80638fd6018a065ccb102ea1b8a031c6490bbe1a5c0bf404f8012009c1ff83110196018c103847f07a201f429184e10086231c142804f0b3e46a41e74063804e00241ff81d100120c4401383ff00c6032c36083ff01020292065c31106da032c32483c900360b5c09383f11962033c2a5846f01c249bc2c840cfa17601cc12d8402819719242a286992682186465884c9038902963f8833b0b86060204fc763010702043f8406380120c44324802707fe013c03180830fe2264c024809f162a010c573409f9322305c040918115a1012616f86652176012465881bd06d60532041c3ff0ec502064c98043270101e680592b50a21018e3328649006a065c357404f85be199432483ff06be01340de83e0809b0dac84d8428806b1e0c17d400b81b6264a004c027006a0024031804f07a201f438f84010bf2) (ReplayFast.packedGroup 6 0x289c02a87f113262644070818705c626142ac8ebe81c332241fb80610cc6264c4c88c5b030e0b8c4c28559169e18a471787ff0ee20e741a189230291036e5138b6913fa2d4c31486770ab21fc44c98c7918b6246486d8dfb1b3e181c273881a819f2d1455585d3161e2d1428f8440814f1f9c004407987fe036202ac7e90011014e51387f113260cb40218c0716162c3c583801d8cee03c2006c03709c210d456c8aa3167a18bc6be400b91823edc5d18b068013007438f801d00fa0f4423f800b001a0024013805309c21a2403c84010c5e0154291830109e5015623f84010c5e01f4270868907a20f3c31680d519ca01544908783006a23b48a481bb1ffa04c41fa8783243a15bc38e846b08c2107204bc931102101e600e80530016002401383ff0a4601e41ff8523012e0a12029c009003a01f41e8800b001a009c019852300a610041e7875f01aa015401a807984160a1202ac47f0ae224845ef85530bee17b4008800f0de634bc458875907520eac17386bc80a7009c004800d001600cc03c8052803b015400e904880db1ce454f405580aa007456940558012009c00e800d00aa01da033c42f186d015602a862f0aa635f454e405587fe2c6200ec00b001a0024013801d15ce0154033820b1e49019e8af8b590ab211441ff803516962df431786f31ba2248439d88b1159a0b8c33282df15fe42ec1f88cf080ab0074005800d0012009c019915e803b002c0068009004e007423d873900aa2b5200ec00b0012019c00e80270416036200ec00d00ce002c036801d03a101b6033806d0016002401380d9012f199405982df014e197c0de9309012d029e3328cb100e607dc1eb409785be199400d86af0a8a389c9a0406d80ce002c006800900da01e40e8875f004e082c3f889931336323c8a98f4d183e12f42b840798d4606ec2ef80590dc6436461f406d80ce0744033800b001a01b400ec75f00f21fc44c98c1f18e200742b8407990ae18bc2a9875f0fe230cc4c98029097901b6004802700a7177c158805310de16342f98e9280cf0024005800d004e019c0908027006610d4344812d0cca452416f90bb196206f4215842706be0f742624033814600ca033c009004e002c006805580aa002405183f5004e082c0dd80670202264c62d858b20860e743b884270e7e0b7404b8e23029207f4230871c80cf0ffc7a64055806600d41ff849518e218bc02a81011326264462d8c1720861dc430a8fb71d7d0156332914905be323485d877119621e94095927e806700cc02880490bca0ffc2a684b3210a12342ce801b05ae049a019c0490bca0ffc33282df191a16740de8349024d002e005871f0016081c23f83d1008624bc03e806d001a002401380330a46015423f8043118e0b9408886a3037601f42ef87eb00b21b8c2cf865f1ab61abc2fd4033840e11fc1e883a305ca009c1ff80a3080213843178033079d002e0058b2900ce002c03b406780162b4c03c800b00da060c006800901b6019c07f87eb0529019e06d920b0d76009c24a83ff01c2029c2ca8066814f010c4da80db05ca38ec61381c112761774317858b17fa26a44d68029019d01e6580800b80da00340048027001611445738b1502060e8c8af845107fe028c5a58b590c5e4ef2005c06d001a002400589d508f62b4403c8ad7013e2b6436080a383761534051409f8aa618bc2dc9077031a17f445d89930956315a03cc29b004d002e0368009001a009c005809f014e074404f80a703761534051807902431e0c8a4812c814f036c3af81bb0a9a028c316409f87fe07441ff80db0b661d8c0dd86a30dc6188c0538a02801706ec1f689dd013e4e04582854d01462c1c2dc800b0319028e35185e50dcd027e01383ff270101b603682070e3e009c004800d07a211fc1d182e500fa028c200862f013d0446200847f079e1d7c69040a3804e002400683d10222148c23f8043125e01f402a8009004e00341e8811100fa014c2ef847f07460b9479785891f3e21bc064846f09b60c2c05188bf117222f42f68011001e25d44d486f326221d643008800822311fc1d182e500fa0ffc200862f0e3e027e01a85ed0022003c00b86f30c0901b604f806d03a1014e84882dd0cbe32c401a87d70f9e384471e86dd1b660b1402987eb08524e7411f836e80db027c03686c0814f0764053406d813e01b40048623004e4e0406d8a0303b2029c3af40ff8e7206e2053c65f17cd027e0068009004e0ffc04f80a708f601e401a8076814f0034004802707fe027c01b849500da188c37e80a715ce2b4456c8ad70d1241dc2fe85b9189627141f283e71176120c1a540a7813e002401383ff001a04f41ff803500f1027e004802707fe01b4311800d013e11445738b1502062d2c1d18a030d5a076437988d516f9027e0048027001a027c23d83ed00ee0ffc22e855305ca00d424c8985132603fa04fc00900da188c006809f15a6009c1ff8ad70aa600d457086f30e762acc33282df22920adc2ce8fed20a606f4673409f814e027a067c043136a38ec06781ee81c3174c58c40cf923e21cc1d182e51ea217747e186ad0dee10e2053c02707fe0e8c172815f0fd604dc577409f804e2c041ff8b05019e264c0708c5b1b7e4522036c06d014e1b0404f81d0814f01b4360806d22be01b40e880a700da0444905800d0012)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce459980cd0bd614647e440cd805a2d4434489f916ce289c31487f118f20a42002c00106b23a6439980051f9202de95280b38bd61462002c02d13f2011c5a88b0d16ee2d9c51391111cf21fc43d287b10f663a744c88c791cbe305c6fd8291000a18f46e0827700e6114c3b3407f8c863e5a02ac00106c61a5c95d91490532111a023c5930fd6011c2ca807f0d761ccc5bb8b0d13f22bdc5a180b31326264460b8bab00aa00ba059c94b0fe100be1f182eb182e2eac6b89005181e00ba053c02d0b1610cc2b8407f805a1fac02381050fe2264c4c8899b183e316c60b8bab12ae1ccc5bb8b67161a27e457b91cf16863b9c71d8e4f17220bac05488a90f4e1ffc0b1854108a900be01785ba80f300042d68359091e01b63b8847d06c1011e0238fc880d700040fa81eb2122147202dc00105be0d8c2ef92fd0e5e31242a5865b06ba1adc0dd886f0fa636cc11e40478002011c2ef8daf254a0a8c038808f280501560098733184e2bdc8e782eb07c602a403d8e1d09a9011e7e487eb2806011c3998b770f421192023c001254a023c021c651024901060168b7716ce1e84018c6290edd00b617a8000804f0f7493f401387ce01fa006ce2f0ff618bc5a0400987920af400d40058d260f9c40a40018012054c3f4800902a60cfc009800507a20f3c1a685fb0e3e0b7c00081570cca048c6588563037a426c083842a8003004c002805500fa09cc37587e100020f4400483cf0e3e0d342fd82df09c217dc23f8153067e104464691490bd606fc2f687c505ca0e8c00680750c46192414985590d120f7411b400d80120cfc0a982df091e03ca002c0130012054c19f800d15ce03341a782df005a055c332849b004e00144f183dd0852108c2b181bd07b24524856400580120cfc0a9834f019a0b7c332802708f626d439c8ad507fe45241b887711962158c00281bd0356426a016d073001b004c0048351156200241a88e29069e0b7c0a9833f001a055c332849b004e165c4da873913c62a7c1ee85632291009e1f88168802701540048153002611fc1e8807d0bf2138403483cf0d860d342fd871f004e00b420080d50c7235445df8921040e305c01893fd0bd900b616f807d08fe00b462d89710086081c05985ed0022003c3fe8e0b073a49ca016c4e10bf201f44da8128804f0f440048153000209cc39a82730dd6159438f85f708fe00b410380270bda00449fe89b518b60c0c17b80e8805b1bac1728043074623744a989b5102a3244170862b11ea26a4157895f117a22cc2ae827103ba1c4418780d104b1009e37583230812063c3148559078e1df43bf89a31cae016c3ff85a105ee22ca009c0270d8200240a98055004e2b9c3998adf069e2a5c56c8add1d8211ec4ea8a27002611b4724849b20b24ff44db89bb10fa255c016804113920852020c009069e054c56e811911d60a8410a402d801203342368e4909364ff44da8971136e259c3e2802d0ab2010432a86511962149c03940418de6002419f815305be01e47d48a5f008211e42528e090e6101062368ca70ee232c43ac90ef01bd00b69fe89bb12ae26d44b889b710fa1bcc45d82c90b4e168c82780b705e2046422f862911d5004e56c8add1d8211ec4ea8a2702ee17d41b886390522004c43e8d6d1a8d009e02a8a2700120d3c1a8800d15462a9c558806d0cfe00240a98351139a11d4013849b27fa26dc4da887d18b6165c72b80470082067c0168559042a15441b8402d85920d942d14027892a19fc0048351139a11d471486fd05be054c3c18ca706e2154401686390296247403580270f8901e610c8ffe80ab035c0044027808626d44a98a4703121012006c00906a205aa004c00d0e3e029c00480550c1e018401380cf00f21ce421d83ff0a661fc2067c0a70012183c0308663019e00dc31687e901c21fc457791231eae2642067c0550012198c307800d014e009c1ff80610fd239d43b187f113262c6c57586f30ab24ae202ac00d0012198c02a87e90b6901e633184350932156437982f880ab003403b800d0012183c33180790fd2015203cc00d039d015658c86310aa60382029ccb11cd601ca006c0090c1e009c02a80a7001a13842cf80530cc6156403085ed0366261446383cf0346046c29180570bf5014e331847f0bf218a403080110bda06cc379816e801b029c02a80090c1e003402984350926198c2ac815d00c212644c288c70e7210ec02b8417023611d2029c0a700aa002430780610cc601e40298037080e1bcc75f866f05c61cec69288ef157a03544b0862f201d014e03c800d014e0154004860f00c2198c013805701b6014c067407981e2003403c802681e3003401383ff014e015400480610cc639d402980db8cca0fdc10590bb06861bbc2484053a0a6014c2ac837680a71d8c4c288c7125e1ce45968aed02da2a7a006c0a700aa0024307866300a6003421a845d0926116431286771e8e11d2006c0270dfa002433180610c1e029c06d8053006e289c02a800d0c9a1fc4070801d168103863178d7d02f1014e0538a270012198c029843508b219dc004860f00aa124c1718663014e10d42ac806109321bcc4c28dc5118e1c9c29e4053804e002433180a700a603641188771144e1fc44c98c5b1c5e0c4a029c0090cc6018430780a700a6009c37e80090cc6018430780a701b6) (ReplayFast.packedGroup 6 0x1fac74a80010fd6026600189831a8101be2a187b70fa1013e31a804e80c7104c0a091b7028901763238000806f000430d861901ce050422983de803b0b5c709400b8fe23b445134003800601dc001800100ba164a002c0990101000e00e9049000a007403187e700160ffc24a86fd00c21fa4331862d0fe2264c60f806f006e18b45808b230ada2bac58d8a9d00062c62031c01d2092001400e80af0162002c031897a816300142da866280c73b4408287f11326307c62d8f290ee2018a057c01d001625ec046c9db0001018e000866317d2112c4138b18808f427c000401d8002002c00280610cc6260c02380d9003a1fa41ff854d0fce18b40318d24800703dc17589931322160c48d80bf1e5a2eac057821d06f2000a031c0370e762b1c55a8abd157e1bcc175862f19ba03dc22582611e05007639d80010016260c00280610cc62b0c4e88ac7152a17643f8801d0fce2afa005c00b2805013e1d3880080173f2400287e900c20d8433192a50e66015c1338c5d01190016002800b00ed00160058b290016018c5d8804f000a02c40008b0115d62c6417585530e764fe455c8c4d164502c60058063000a2c045758a9d019e061458d4063800200144ed800b12f5013e0058b2901620db400580b11762018c063817b1322002c02740c78002031c00580b11762018c0028783189a03444db8d7f18f2035c3f880d58e76174c54a40d18d2e165435d8a8f1c8a303c3d287b308261da43b385bb08a6135c0c1801b217a097422385e300e502c60058739162e1cec3f580c700c6002c0028ab9000202c40fc93d922fa14b438e862d073a039c68f86230b0102c600087830161031e00580630e762ae40058005020a1fc44c98c5b1e521dc4052cc730001018e00280a5035a457c000800b014a00140d680630ec61fc44c88c1701b2276c6268bb1151e278c3aa92b515f2033c55540a580162ca40058005014a2ec40638ed108da289c72487f102f62642063c00b20910296000800513b6002c0528a270fe2264460b91b50f4a1e9c1e08b22814b001476880d880170014005800100bb260c096400b8002002c00289831e4900fe06380d4805f00042688320802737f4000400b800200fc06880050dfa260c01780e100ba00dc07280ed014a1bc44c98991183e316c60b8bab00de004c00580d70c5e01fc821858b0aee0e94278881b0f5a037a076c001000a034401f802f01c2017407289830c5a1fc44c9899118b6305c5d5800b01ae1e9482187710e7d039600080e11306014406c406f8c4227a2028c0010b5a0d644c1805101ca01bc1e28e8b171a118484d8489095d0396000898300a216b465881db0e7e450c23582d7095e3924221405d800a0db400083590b5a3a6465881db08de196c87285910a12022c263871b21360c5c212842303760172070c0011306289c3f88993132231e460f8c17064e14a42c783e3101e0384072809901b103960008983010200dc07291df18ca00c2070caf513b200c204cc00106b23a641bd402f800200144c1803f01a2036407886bb07fe026409c8c5b009218b43f889911336305c5d5802f191e035c83b915300fe371c07680e08093036c02440f1800200144c180d9144e1fc44c88c17175603c404085c70e761c940548ab481e300044c180d9008a11b42e38e4901db1cec91440e190262e8c15a85db15f1036e000835900de06f43278b8d06d6426a024c0011306014402485ad1962076c8a1873f0c9611ac16b85470a1214ac3e140c7800216b41ac8e990c9232c40ed846f21ca14241ed8590810b000407081da810317d402887ef000201441ac90cf03b644847458461096a149406d8714809300041ac901b04363924702807308c2433c6f4404580020d6474c8cb103b611bc3288ca70e8500fe000804501a200144c180d91da2014401f85e50092153401a9085096a03c42ce871302fa456201fc03f0109011600080d1000a1bf44c180d901021fac76881050fe2264c4c8899b183e316c60b8bab191e255c06b915300fe03cc07680c71e2239342c286390ffe3bc406f804509e20a3c55581130afd037e1d28171103612ac0ef40c780021e0c7248e050e2e118406f81f301ba051406340f38e764fb2078c5e50a9a450c39f84b305ae110a06bc15526c901ee000803500e607ec7a78471205a456201ac0a3006900fe00089831336323c4c88bab1326316c60f8c790b2a03c4082803f1cc2035a01fc991182e004c01f807b15e903c600089831e9a162c1ce9037019204142b840e9800207cc7e6917f01ce186a010c78d01d20084222842d02fd03a6000878d01d211ac87280e081d3000410d807281c301c43c68453211501ee4c88bab182e264c1f1807b17450086000807108a6474c84586a900424394677861881bf0004868807281b71f2c0cd40d780622bd484e80a8806300b401840d580020d6474c8cb103b6194414440d1800a011e000873b13062ada002d4030b26011c002873316ee2c345a88af71552033e41e8bad235100be0178af0813f00042f58228800b000402383590e662ddc5868b5113f200145a1818d0a1e027c2dc8551132626445b38c5b182e01fc71d819d04ee0e942ed84470ffa2dc42d68771019e2e34039909b0d324d02067c44708a61d9c77c80cd8d3a06ec3c540058002011c3998b77000a)) (q (ReplayFast.packedGroup 6 0x38a00fc0c9013e4ffc2bf401b801a000c07280d9015e058409482230f0638140888e0d00e604d40778143003604ac20a806e800b00140068003014a25ea009c0db1962004a002c00d0006039406c83ff1da23c44513800502c63a54005899b1a4a323c7308164801b500c9528fc90006003402b8046801b3f2416f8003015e164c00f8391254a00341b0804104ca05ac01c8e1302921e941ee85f30a6a14bca00850104ea49fa020c00d1f92021400180af254a1fac01c80a3029217cc3599095017d00e62c9801f01ae03d462e80f8801b164c00f83911f92000c1b9802301ae0414006826502d603e44c98c1f18b6355c3ff87fb09e200e2006c593003e000c7e48023020a0e4406b80af004e02b42a980f9132631e460f8c5b09d63e1400687090081007ea018fc9020e000c952808501da049408b82a3008e023c2a48145011608ec0af80f91322305c09880af24ca02446e5801f18c2053ca0083dd196905be057842724920b740e980c701b63a220b6c00301ca05ac74a414f8ca2133430c40a5812e02940a78cb101b604020b5c003027b02bc395813c82d3043c01390f306d903f627880fc82cb26441938c79006214ec5ac88c515fd058e01f836c82b7056c2c84009801202dc0b1402382c202bc042802282c7043c1c68008820f0184083815f06d900961fa8024825b3644096814501b6397a097cd3100da186a096cd9102aa354c2f9814501b606c2077c0af025a0fd41354095815e03bc6b7812e8047038416f8023037a397c04a416187e609a40a0415f8006021409880af07e243cc0d08a0d0466108a083c08f0f0e041a0aecdcb18c1041e0018107015e021416f8117011e05140a987eb1ff2118c2678449044a122c15f415b8ca21954080809900e50006101800082b30b040004157894200020aac49d0001054e27e800081d703ac000414d9c8200020a5cc4d000105263978000828b07fc000402d805a0a4208bc1170001005600a800082834054000413da06e000209ccfcd000104de0ad8000807300b401c41359d160002099c983000104c61c48000825f447c000412d82ca0002095cba5000104a610d8000824f311c00040dd81ba0002045c08b0001023e0478000824b1ac4000412387be0002090c2990001046e8be800082274f5c00041119ebe0002086c02d0c21041e96f8000820748ec0004101a2d2000207fd0cf00010226044800081fb00b42a740f399720002078cddf000103b674c800081cb381c00040e399820002070ccc30001037e1ac800081b7038c00040d1805a0d5a067c02d03c9031e18f8000817f0c6c00040b787720002059c3bb000102be1d88000813f0c54000409983f6000204bc1f9000102161b180008013111c000810f0032002422980fc8103009c1b6404780020b7c1d88c4707ee466a013c00107620e3a001c003004e1efc1ad808d008d01c63f3862c804f000c03880270fd23a52038c0011306011e03887e9004f009c02387bf0005011e0138003067e011ca0140278002000c013847506a6105c4c18592809b0004047865b0a321fac16f848f009a1b540408b990036132430c4081821a068483c80c109ee1872022c0b30001009e01380031d2a009c06c8027008a01447e44075800219242f5809f0b121634234912880db1a642f340278002000c4c180271a8101ae16f854d191a17ac208805524c201d40e586e080ab000486792fd198645bc1628cfc804f00044c18055008a009ca00800113060b7c03c806b254a384c3d28733168636645a8406b8002260c05b40278002011401389832801009e0008003067e260c16f8079254a32348a487a500d6188c013829280d7000464687a52292016c27d806b0e5e0ae484d406b873a1ff44d18c1707f2204202dc0db0101015600180550fd63a5202ac001008a000c19f89830fd6015444480591cfa4a9431782df0a9a3234051914900da1e9404b927f0cea0f7414992ba80b3000416f85df1b5e01ac02d823d22de2a0c0dd8059011d015602280550002260c95240818002433c9c18072808b01140408e95000502060008045013101c66a08002808b02bc0228fc9000a0362022c00113065004000802d015e01144c18a2700062e8429d862900e21714148826502d6249443e89df022a15c41c840718002023c001833f1d3202bc02289830a7618a413292a50ab215240388ec306c203d480f8ce921b6268c95a89b511da0e042944071800218a416f8e5f00de426c3e887a50b1e36744dd839d12ae253c0d788ea808b01c405780bf008a020406c402f80021e0c04283c527ae0c6c01780dc817f3f24038c00113062e840008983280200044c192a5000202bc4c18003067e02fc2fa80c704ca033c2298070819f19fc06f89a9134626b4492887d182e255c6a393a30c7233b2038c07105be1e1c25f90830f3d031e00080af1306000c19f80bf0bea0b7c51390cf01a2037c4d68957019e0a041ea84ad0a72150c84d80c70841037e07a80d78e663b9a068c001219e034426b909b0e5d034600090cf01a2069481b40d18af20002067c001219e0c6c2bc81a4818f06bc36786d10cfe476a05fc001011e194405884f50e8616347c781a481630004047865105be11a42c880bf062e08f410c80b1011502fe000808f0ca211a42c884fd016313340d240af8006) (ReplayFast.packedGroup 6 0x148c03c848f191a18b43d28ef90bd217b400b850d05e60bc449089a3043a0274400804f074a067a00cc003000210042a9862f04e601f43f580bd001a19d400c8c8d22924aec28380548033000420085230ebe4f8a006c0010aa609cc375804b0f4a32343f0400b83220004003807d001613843448559001209cc375800d044201ac3b1400d800201143f0400b80020024139867d0fd6021402c400980060014000800704e601f42fc86290cf2002c0048373015e00342008553048224844d18d6925f2162c3bf810d02ce024a006c00104e619f40578117025a3be41fa812b03323182004c001000e17e403e8679040e00342008553016a0004001807d0bf210042a9867904e6041414587eb001100564928030801b000401e8003000a00041038273000e17e4314807d0cf2089c006859f017a02d41f18d710ac2157c4db89b51afe316c86d92f91f3a4bcc12c817111a208341088ea70672034408c811d094d003600082070fd6023c26f800880170004001807d0bda003c6cb40098002000c002807d0bf219e431482730dd613843618559006222ec43e88b31c86072484782f109060834138891105c214fc64c8c970ab5001e0008273000e002c006867d000200240578273010a0b7c0708149249606f42f9806d0e6a148c8a4896f048a18643258122801b0004139867d000201f4103800d0b3e0f8c05e800b080209cc3758227002a17b4008800f003213843ab855112e626dc050831920b61d644ad824b04a2093c348876b112e2424067902f0e210066000800d000e09cc3f08697191a4aec3258054802b0004042800d017a167c0058401000e09cc3758157002a13842a883cf0c5a033407b8ef91e0632342408522802b02140ab86970c3609f401b912701fe02fa006c001000e09cc33e800104e61fac39a85232292003402d84fb002a2e640d08018802b01b430c400da292037c09084468017001c188836d000209cc06f804d00ea335a003c0050002000c139807d0bf2001c00584010c7200344da858718b6138401380f4801b0004057800d021e009c0958cbf09c1003600080030bda004400780f513c626ac1ee897502a20e4a005c00104e619f400080070016167c2b280af04e61bac03e80850262023c05f81d90796054c2f68011001e02440a6814f18c219d41ee85f3102a070c28584d9136e13844af843f0975002e05783f121e6057404a4007800201f410380070b3e02f400582010002000c00285f9080218e413986eb092a0f3c0828015136e26d44dd89251afe22cc62d895700fe35a497c92f3001a017c38483af122e15fc108811f0971005600080030c720f8c1398e4d1722204c3d9872503ae07b448b800d135226b44928d7f12ae02a48328115023215fc22b84b8801b0004001827325f20004001800504e601fc979817080170004139867d000600140008007017a167c10385f904e601f4113800b09c21b0c0348c9d11ba02d44db89b50aba35fc62d92f925e63e740b881a9041a234c10880a920ca03dc068400b800209cc3f08043011d001e0008007040e000400280030bf2100431c82730dd601f408283cf0fd6138403485510b0e00b445988151af60dd46ca4007800209cc33e800104e61f8406f80b0800b00042fb400388fe0006001800d000a198c000873b0e72105c21d80a5012e117401c80c70056039c3128d3108b225242a680148003000c0028663003601843f4803b00163d3400380010c5e48b41ce8da48017006c01d80050fd23a5406c8663001a004c1ff80eb1e22002c1ce8c588077001403080d900060034057812707ee1f9c0a0803b01ce031c09c810303a637d416b93731c260cda01dc00307fe00a66e5816e8037001433180290c5e154c006800301ca1fa41ad80a500e2006c61989a9019200ea015c0050cc6154c006800301ca1fa41ad80a500e2025c01c9387018d00a6001800d014a039458c4005801a000c002873b082e039403b401b924a31e42b8922d0192046a002c01b000a25ea003c0d51e99001600d8005001a00ac003875f1c2e154c317802906b648b461989930192316c01dcd4d01d500a6046800c800f00ac006809700360014001813700720d6c06380c9000e00a42a9898f186500a600d80051631001e0068003012e00e406381370052006c1ad802b02960014311862f15422d2c9d19107167a179401d8de5042e001c065403b801a025c01c871908c2153400180c7029603740608cb100a61acc16d82050f86069a015c00d012e0014001808d005200ac01d864b02023ed438c403b812e000c01d80c701ce04ba01dc003012e02cc5f3402b801a001404680290006052c04b801b0a9a00e4063871901ce34c41ca85810596111c3e1802a8073000c05b80b300a500a60028105001a025c00d922d1326307c62d8b1900521ffc1ce80c7010e1c62014c01b000a256200dc005001a000c07280d9003600e4019862d1e9a18bc2a9816d06e61fc461989931a4a00a40698c1f18b63e143ff80fd0ff500e600180af004a007c658805d1c1a0314085812e803f06f401d401b801a00140b5801b000603947a680d902da0dcc78881050fe218e44c9899b1a4a307c62d8c8f1cc21ffc3fd82830ee2383400f8f8509e2029a00fc003015e007c09c80c702160264932401f800602bc073801f0afa))) (q (q (ReplayFast.packedGroup 5 0x381470681290b3e02f407f807307c604d419f83cf0c5a3432006c001001a01f2009c00100060014004800b0802154c103807d002617b4008800f0de61fac05e80a1009622cc4d1868f12e6013c15940138002001c09985fb0012002c200820700fa004c3f580350b3e02f42918001000a000c10783e30aa60f3c1a383251a7a231c37b8c1f18b6235c4cf87648027000403e80070012002c006c001000600142fc84010c5e39242258105002a3e12005c0010e3e000c00080190012001c03e8133001617ec0088ce9021217e2005c00d000d0026000871f00020024009800b000e01f409985fb0042008c2f6801100021bcc057801b0bf206d4000813d0b3e02bc20084e1079e009431680f7003e32bc658805d0cea383406280ba8047002c057816880430004005800700fa1e9400780810f0603c41f540138002002c00380a50bf606d4236801302b5002e000800b0e3d0036000800c8033000403e8007001e00363c1814b05d9002e000800909c200642008551001617b403e800f0022081c00685f90042167c05e8f7a8043000400381330bf601240da4019800201f4005800f000e04cc2fd8207007e167c05e83e3041e33ec00082088017002c003800906da037c044802e8017001c0b1800980021c7c0008009000e04cc2fd807d001602bc01385ed0022003c37980190037000400184010c7235a493f89ab07ba25d482f8392801700040048007026617ec03e8207001617b4008800f001a006604185f8801b000400280030de6100431c8d6924fe26ac4d18975182e1d6c5c8825106fe0b8420d901e801700041038007026617ec03e87eb0b3e02f410783e304be00040038783001204cc2fd807d0f4a1ec43d987690ece104c12384d708a6002c34b807b0c9e018c30d400b8002001400180ff040e1fac2cf83e3017a10042fc8639079e041419288c7119635fc62d88d712ae00b47ce838b208219d40e08021110e03a4055813a8013000418885f9079e00040018007007e04cc2fd807d001202042f68011001e1bcc005927f0ff60f744d5814112ea417a005c003000a1bcc1b9863f0c7a002c4da8c5b12e21ff43ad827b0219002e0008305028e1cf465882ee8013000400381330bf6167c1a3820f00fa081c05e83e319f602e4007400780021c7c0008273000e0024005867d000202bc03e802301c2052400781bd079e0f741f885f30b3e0034200801b0032138434484b11031006e00087e080331a7c04291490d664aec3d180f2801b000409282a30fc1002e00082730cfa00040028003000e002c20085530c5e081c00482730dd601f404282df003213843448997001a) (ReplayFast.packedGroup 4 0x250407d804f10021b241b48212802b1fa400340138002001c004800b026617ec03085ed0fd2167c00980bd024e0fdc01481408027198c00084e10ab22614007c8c7079a0f3a006c33726e5002e00082730cfa000400484e1000e002c3f4859f079e03dc331855900c217b402b85230ec6026c05e80af07ee0522005c00104e619f4000800900d2001c33184e10ab201842f686f3008e1fa4361822080131f9c003c0010e3e000400381330bf606d40018001001201f400984e10d120034008800f19d217e42f686f3000e04cc2fd800b080218bc2a986fd092a01442cf820f079e18b4032892f1266307c48c858311c625a42bb836900ce1a2a009c001000601f4004800d0022003c67485f9000e04cc2fd8013006606d2006c013015e002c00480070f06003400a80171df203bc0dd87c91cca383426986e6802f05843c180af0ece36440aa83410e7e17cc20c84150a8a132c0ac4015800e0024009800b001a1e0c05781cd002a3be41fa81bb0f9204ac372813f083e167200ac16102aa0d042f98419082a15140d881130dc9004e000871f0006000400582070012001c03e81330bf6004c2708689002a0044007801719d202f42fc8051036900560008007026617ec0da8001000e00240058013001a1e0c03e84e10d1210042a9820700a2)) (q (ReplayFast.packedGroup 2 0x17ec00180070fd2167c00484e10cc6001403085ed050e003a002c0010211000e000800b0dfa001c03080110bda198c004800d0026005400180af024e0fdc0a080e703a6031a001c001000600142cf8ee5080213842ac80690bf218a43798207017a02848f18d2d23c2030c459851311ba268c4a8848509d2) (ReplayFast.packedGroup 1 0x438f8001000e018400581330bf6000c3f48005001202f4057812707ee05040ca80e70272040c6fa801d04dd0026000800b0266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  intro h32 h51 h52 h58 h59 h61 h64 h76 h115 h120 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3183 u58 58) u61 61),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z896,Z3933,Z896,Z896⟩,Z1570,Z2281⟩,⟨⟨(R u7 Z297 7),Z3441,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1076 6),Z4001,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u51 Z1754 51),Z2389⟩,⟨⟨Z500,Z3651,Z500,Z500⟩,⟨Z1277,(R Z4077 u32 32),Z1277,Z1277⟩,(R u70 Z1947 70),(R u52 Z2545 52)⟩,⟨⟨Z682,Z3830,Z682,Z682⟩,⟨Z1440,Z4166,Z1440,Z1440⟩,Z2154,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3257,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z948 u115 115),Z3949,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1634,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3512,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),(R Z4021 u76 76),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1812,Z2414⟩,⟨⟨Z540,Z3707,Z540,Z540⟩,⟨(R Z1321 u122 122),(R Z4095 u32 32),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1979,(R u52 (R u51 Z2598 51) 52)⟩,⟨⟨(R u71 Z723 71),Z3868,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,Z2188,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3339,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1001 u116 116),Z3965,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1661,Z2346⟩,⟨⟨(R u65 Z396 65),Z3569,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1153 71),Z4039,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1869,Z2439⟩,⟨⟨Z610,Z3737,Z610,Z610⟩,⟨Z1377,Z4115,Z1377,Z1377⟩,Z2042,(R u52 Z2662 52)⟩,⟨⟨(R Z787 u76 76),Z3896,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1517,Z2230,Z2847⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3403,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1037,Z3985,Z1037,Z1037⟩,Z1722,Z2369⟩,⟨⟨Z457,Z3599,Z457,Z457⟩,⟨Z1210,Z4058,Z1210,Z1210⟩,(R u6 Z1909 6),(R Z2482 u128 128)⟩,⟨⟨(R u6 Z644 6),Z3780,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1408,Z4137,Z1408,Z1408⟩,(R u57 Z2083 57),(R Z2726 u61 61)⟩,⟨⟨Z860,(R Z3913 u32 32),Z860,Z860⟩,Z1546,Z2251,(R u123 (R u121 Z3026 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3209 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u51 Z902 51),Z3937,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1576,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z303 71),Z3469,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1089 70),Z4009,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1773,Z2394⟩,⟨⟨Z519,Z3663,Z519,Z519⟩,⟨(R Z1291 u58 58),Z4081,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1952,(R u52 Z2553 52)⟩,⟨⟨(R u7 Z694 7),Z3839,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),(R (R Z2164 u105 105) u122 122),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3319,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u52 Z955 52),(R Z3953 u32 32),(R u52 Z955 52),(R u52 Z955 52)⟩,(R Z1638 u128 128),Z2332⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3522,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1126 7),(R Z4025 u76 76),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1838,Z2419⟩,⟨⟨Z550,Z3713,Z550,Z550⟩,⟨Z1333,(R Z4101 u32 32),Z1333,Z1333⟩,(R u71 Z1994 71),(R u51 Z2606 51)⟩,⟨⟨(R u71 Z730 71),Z3876,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1499,(R Z2194 u59 59),(R u51 Z2818 51)⟩⟩,⟨⟨⟨Z141,Z3372,Z141,Z141⟩,⟨Z1008,Z3973,Z1008,Z1008⟩,(R (R Z1687 u105 105) u113 113),Z2356⟩,⟨⟨Z421,Z3575,Z421,Z421⟩,⟨Z1163,Z4045,Z1163,Z1163⟩,Z1880,Z2457⟩,⟨⟨Z618,Z3746,Z618,Z618⟩,⟨Z1384,Z4121,Z1384,Z1384⟩,(R u120 Z2049 120),Z2700⟩,⟨⟨(R u1 Z802 1),Z3901,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1522,Z2234,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3415,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1045,(R Z3989 u32 32),Z1045,Z1045⟩,Z1730,Z2376⟩,⟨⟨(R Z471 u76 76),Z3610,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u57 Z1226 57),Z4063,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1918 6),(R Z2487 u128 128)⟩,⟨⟨(R u6 Z651 6),Z3789,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1419,Z4142,Z1419,Z1419⟩,Z2119,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z872,Z3917,Z872,Z872⟩,Z1552,Z2257,(R u123 (R u121 Z3038 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u51 Z913 51),Z3941,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1586,Z2304⟩,⟨⟨(R u71 Z311 71),Z3481,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),Z4013,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1796 u115 115),Z2399⟩,⟨⟨(R Z525 u76 76),Z3689,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R Z1295 u58 58),Z4087,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1967 7),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3858,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,(R (R Z2168 u105 105) u122 122),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3323,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,Z3957,Z972,Z972⟩,(R u1 Z1647 1),Z2336⟩,⟨⟨(R u1 Z376 1),Z3536,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1132,(R Z4031 u76 76),Z1132,Z1132⟩,(R Z1849 u116 116),Z2424⟩,⟨⟨Z580,Z3719,Z580,Z580⟩,⟨(R Z1344 u59 59),Z4105,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2002 71),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z746,Z3880,Z746,Z746⟩,Z1508,(R Z2218 u105 105),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3378,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1022,Z3977,Z1022,Z1022⟩,Z1701,Z2360⟩,⟨⟨Z433,Z3582,Z433,Z433⟩,⟨(R u120 Z1193 120),Z4049,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1886,(R Z2461 u64 64)⟩,⟨⟨(R Z627 u69 69),Z3758,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1391,Z4125,Z1391,Z1391⟩,(R u57 Z2067 57),Z2707⟩,⟨⟨(R u65 Z821 65),Z3905,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,Z2238,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3424,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1054 u69 69),Z3993,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1741,Z2380⟩,⟨⟨Z478,Z3629,Z478,Z478⟩,⟨(R u57 Z1234 57),Z4067,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1924 6),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),Z3803,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1426 u76 76),Z4148,(R Z1426 u76 76),(R Z1426 u76 76)⟩,Z2130,Z2753⟩,⟨⟨Z878,Z3921,Z878,Z878⟩,Z1561,Z2266,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3237 u59 59) u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z3945,Z926,Z926⟩,Z1621,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z315,Z3491,Z315,Z315⟩,⟨(R u70 Z1103 70),(R Z4017 u76 76),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u52 Z1802 52),Z2410⟩,⟨⟨Z533,Z3697,Z533,Z533⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4091 u32 32),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1974 7),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3862,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1479 u89 89) u125 125),Z2177,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3331,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,Z3961,Z989,Z989⟩,(R u1 Z1655 1),Z2341⟩,⟨⟨(R u1 Z383 1),Z3563,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1146 71),(R Z4035 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1858,Z2434⟩,⟨⟨(R Z601 u5 5),Z3727,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1348 u59 59),Z4111,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2011,(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨Z768,Z3884,Z768,Z768⟩,Z1512,Z2226,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3385,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1031,Z3981,Z1031,Z1031⟩,Z1715,Z2365⟩,⟨⟨Z442,Z3593,Z442,Z442⟩,⟨Z1200,Z4053,Z1200,Z1200⟩,Z1895,Z2472⟩,⟨⟨(R u6 Z635 6),Z3763,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1402,Z4131,Z1402,Z1402⟩,(R u57 Z2076 57),(R Z2721 u61 61)⟩,⟨⟨Z845,Z3909,Z845,Z845⟩,Z1532,Z2242,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3433,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z3997,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2385⟩,⟨⟨Z490,Z3641,Z490,Z490⟩,⟨Z1271,Z4072,Z1271,Z1271⟩,(R u70 Z1940 70),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z674 70),Z3810,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1431,Z4159,Z1431,Z1431⟩,(R Z2140 u58 58),Z2761⟩,⟨⟨Z886,Z3925,Z886,Z886⟩,Z1565,(R Z2274 u76 76),Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z3934,Z898,Z898⟩,Z1571,Z2283⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1077 6),Z4002,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u51 Z1760 51),Z2390⟩,⟨⟨Z512,Z3654,Z512,Z512⟩,⟨Z1280,Z4078,Z1280,Z1280⟩,(R u70 Z1949 70),Z2547⟩,⟨⟨Z686,Z3833,Z686,Z686⟩,⟨Z1442,Z4167,Z1442,Z1442⟩,Z2156,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3261 u125 125) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z949 u115 115),Z3950,(R Z949 u115 115),(R Z949 u115 115)⟩,(R Z1635 u128 128),Z2329⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3517,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1120 7),(R Z4022 u76 76),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1821,Z2415⟩,⟨⟨Z543,Z3708,Z543,Z543⟩,⟨Z1322,(R Z4097 u32 32),Z1322,Z1322⟩,(R u71 Z1988 71),(R u52 (R u51 Z2600 51) 52)⟩,⟨⟨(R u71 Z726 71),Z3873,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,(R Z2191 u59 59),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1002 u116 116),Z3966,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1670 65),Z2348⟩,⟨⟨(R u65 Z399 65),Z3570,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1155 71),Z4040,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1874 u5 5),Z2448⟩,⟨⟨Z612,Z3739,Z612,Z612⟩,⟨Z1378,Z4116,Z1378,Z1378⟩,(R u120 Z2043 120),(R u52 Z2663 52)⟩,⟨⟨(R Z791 u76 76),Z3897,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1518,Z2231,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3408,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1039,Z3986,Z1039,Z1039⟩,Z1724,Z2371⟩,⟨⟨Z466,Z3602,Z466,Z466⟩,⟨(R u57 Z1220 57),Z4060,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1912 6),(R Z2484 u128 128)⟩,⟨⟨(R u6 Z647 6),Z3784,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1412,Z4138,Z1412,Z1412⟩,Z2086,Z2736⟩,⟨⟨Z863,(R Z3914 u32 32),Z863,Z863⟩,Z1547,Z2252,(R u123 (R u121 Z3028 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3210 u122 122) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,Z3938,Z903,Z903⟩,Z1578,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3470,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1091 70),Z4010,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1774,Z2395⟩,⟨⟨(R Z521 u76 76),Z3665,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1292 u58 58),Z4082,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1958,(R u52 Z2554 52)⟩,⟨⟨(R u7 Z695 7),Z3840,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1454 u61 61),(R Z2165 u105 105),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3320,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u52 Z961 52),(R Z3954 u32 32),(R u52 Z961 52),(R u52 Z961 52)⟩,(R Z1639 u128 128),Z2333⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u7 Z1127 7),(R Z4027 u76 76),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1843,Z2420⟩,⟨⟨Z551,Z3715,Z551,Z551⟩,⟨Z1334,Z4102,Z1334,Z1334⟩,(R u71 Z1997 71),(R u51 Z2607 51)⟩,⟨⟨(R u71 Z732 71),Z3877,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1500,(R Z2195 u59 59),(R u51 Z2819 51)⟩⟩,⟨⟨⟨Z161,Z3373,Z161,Z161⟩,⟨Z1013,Z3974,Z1013,Z1013⟩,Z1693,Z2357⟩,⟨⟨Z424,Z3578,Z424,Z424⟩,⟨Z1164,Z4046,Z1164,Z1164⟩,Z1881,(R Z2458 u64 64)⟩,⟨⟨Z619,Z3749,Z619,Z619⟩,⟨Z1385,Z4122,Z1385,Z1385⟩,(R u120 Z2051 120),Z2703⟩,⟨⟨(R u1 Z804 1),Z3902,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1523,Z2235,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3417,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1048,(R Z3990 u32 32),Z1048,Z1048⟩,Z1731,Z2377⟩,⟨⟨(R Z473 u76 76),Z3613,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u57 Z1229 57),(R Z4064 u32 32),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1920 6),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u6 Z653 6),Z3794,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1422 u76 76),Z4144,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2121,(R Z2750 u125 125)⟩,⟨⟨Z873,Z3918,Z873,Z873⟩,Z1553,Z2260,(R u123 (R u121 Z3041 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 Z916 51),Z3942,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1616,Z2306⟩,⟨⟨(R u71 Z312 71),Z3486,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z4014,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1798 u115 115),Z2401⟩,⟨⟨Z528,Z3690,Z528,Z528⟩,⟨Z1307,Z4088,Z1307,Z1307⟩,(R u7 Z1968 7),Z2586⟩,⟨⟨(R u7 Z703 7),Z3859,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1476 u89 89) u125 125),(R Z2169 u122 122),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3325,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z3958,Z978,Z978⟩,(R u1 Z1649 1),Z2337⟩,⟨⟨(R u1 Z377 1),Z3539,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1139 71),Z4032,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1850 u116 116),Z2430⟩,⟨⟨Z590,Z3721,Z590,Z590⟩,⟨(R Z1345 u59 59),Z4106,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2003 71),(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨Z752,Z3881,Z752,Z752⟩,Z1509,Z2223,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3380,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1025 u5 5),Z3978,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1704,Z2361⟩,⟨⟨Z434,Z3586,Z434,Z434⟩,⟨Z1194,(R Z4050 u32 32),Z1194,Z1194⟩,Z1889,Z2466⟩,⟨⟨(R Z628 u69 69),Z3759,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1395,Z4127,Z1395,Z1395⟩,(R u57 Z2070 57),Z2710⟩,⟨⟨(R u65 Z824 65),Z3906,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1529,Z2239,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3425,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1055 u69 69),Z3994,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1742,Z2381⟩,⟨⟨Z480,Z3632,Z480,Z480⟩,⟨(R u57 Z1235 57),Z4068,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1925 6),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u70 Z668 70),Z3805,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1428,Z4150,Z1428,Z1428⟩,Z2132,Z2758⟩,⟨⟨Z880,Z3922,Z880,Z880⟩,Z1562,(R Z2271 u76 76),(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 Z3254 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z3946,Z929,Z929⟩,Z1624,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3495,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1105,(R Z4018 u76 76),Z1105,Z1105⟩,Z1803,Z2411⟩,⟨⟨Z534,Z3701,Z534,Z534⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4092 u32 32),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1976 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3863,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1480 u89 89) u125 125),Z2181,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3333,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z994,Z3962,Z994,Z994⟩,(R u1 Z1656 1),Z2342⟩,⟨⟨(R u1 Z385 1),Z3564,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1148 71),Z4036,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1860,Z2435⟩,⟨⟨(R Z602 u5 5),Z3729,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u123 Z1355 123),Z4112,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z2016,(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨Z775,Z3885,Z775,Z775⟩,Z1513,Z2227,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3386,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1032,Z3982,Z1032,Z1032⟩,Z1716,Z2366⟩,⟨⟨Z443,Z3595,Z443,Z443⟩,⟨(R u120 Z1202 120),Z4054,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1900 u69 69),Z2474⟩,⟨⟨(R u6 Z638 6),Z3775,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1403,Z4132,Z1403,Z1403⟩,(R u57 Z2078 57),(R Z2722 u61 61)⟩,⟨⟨Z847,Z3910,Z847,Z847⟩,Z1533,Z2243,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3434,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1065 6),Z3998,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1747,Z2386⟩,⟨⟨Z493,Z3642,Z493,Z493⟩,⟨Z1272,Z4074,Z1272,Z1272⟩,(R u70 Z1941 70),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z676 70),Z3816,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1433,Z4160,Z1433,Z1433⟩,(R Z2141 u58 58),Z2762⟩,⟨⟨Z889,Z3926,Z889,Z889⟩,Z1566,(R Z2275 u76 76),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z899,Z3935,Z899,Z899⟩,Z1572,Z2287⟩,⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1079,Z4005,Z1079,Z1079⟩,(R u51 Z1763 51),Z2392⟩,⟨⟨Z513,Z3656,Z513,Z513⟩,⟨Z1281,Z4079,Z1281,Z1281⟩,(R u70 Z1950 70),Z2548⟩,⟨⟨(R u7 Z688 7),Z3835,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),Z2158,(R u120 Z2781 120)⟩⟩,⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨(R Z950 u115 115),Z3951,(R Z950 u115 115),(R Z950 u115 115)⟩,(R Z1636 u128 128),Z2330⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3519,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1122 7),(R Z4023 u76 76),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1834,Z2416⟩,⟨⟨Z548,Z3710,Z548,Z548⟩,⟨Z1328,(R Z4099 u32 32),Z1328,Z1328⟩,(R u71 Z1991 71),(R u52 (R u51 Z2601 51) 52)⟩,⟨⟨(R u71 Z727 71),Z3874,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,Z2192,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1003 u116 116),Z3969,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u65 Z1673 65),Z2351⟩,⟨⟨(R u65 Z405 65),Z3572,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4041,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1875 u5 5),Z2450⟩,⟨⟨Z613,Z3742,Z613,Z613⟩,⟨Z1379,Z4118,Z1379,Z1379⟩,(R u120 Z2045 120),(R u52 Z2667 52)⟩,⟨⟨(R u1 Z795 1),Z3899,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1519,Z2232,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3412,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1041,Z3987,Z1041,Z1041⟩,Z1725,Z2372⟩,⟨⟨(R Z468 u76 76),Z3606,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1223 57),Z4061,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1914 6),(R Z2485 u128 128)⟩,⟨⟨(R u6 Z648 6),Z3786,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1414,Z4139,Z1414,Z1414⟩,Z2117,Z2742⟩,⟨⟨Z866,Z3915,Z866,Z866⟩,Z1549,Z2254,(R u123 (R u121 Z3029 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3211,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u51 Z905 51),Z3939,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1581,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3472,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1093 70),Z4011,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1777,Z2396⟩,⟨⟨(R Z522 u76 76),Z3670,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R Z1293 u58 58),Z4083,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1962 7),(R u52 Z2557 52)⟩,⟨⟨(R u7 Z697 7),Z3841,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,(R (R Z2166 u105 105) u122 122),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3321,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z966 52),Z3955,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1640,Z2334⟩,⟨⟨(R u1 Z370 1),Z3531,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1129 7),(R Z4029 u76 76),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1846 u116 116),Z2421⟩,⟨⟨Z552,Z3716,Z552,Z552⟩,⟨Z1336,Z4103,Z1336,Z1336⟩,(R u71 Z1999 71),(R u51 Z2610 51)⟩,⟨⟨Z735,Z3878,Z735,Z735⟩,(R Z1502 u32 32),(R Z2196 u59 59),Z2820⟩⟩,⟨⟨⟨Z163,Z3375,Z163,Z163⟩,⟨Z1017,Z3975,Z1017,Z1017⟩,Z1695,Z2358⟩,⟨⟨Z425,Z3579,Z425,Z425⟩,⟨(R (R Z1187 u32 32) u56 56),Z4047,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1883,(R Z2459 u64 64)⟩,⟨⟨Z622,Z3756,Z622,Z622⟩,⟨Z1389,Z4123,Z1389,Z1389⟩,(R u120 Z2054 120),Z2704⟩,⟨⟨(R u1 Z811 1),(R Z3903 u76 76),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,Z2236,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3420,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1051 u69 69),Z3991,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,Z2378⟩,⟨⟨Z474,Z3620,Z474,Z474⟩,⟨(R u57 Z1231 57),Z4065,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1921 6),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z661 70),Z3795,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1424 u76 76),Z4145,(R Z1424 u76 76),(R Z1424 u76 76)⟩,Z2122,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z875,Z3919,Z875,Z875⟩,(R Z1555 u32 32),Z2261,(R u123 (R Z3050 u115 115) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,(R Z3943 u76 76),Z919,Z919⟩,Z1618,Z2311⟩,⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),(R Z4015 u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1799,Z2404⟩,⟨⟨Z530,Z3692,Z530,Z530⟩,⟨Z1309,Z4089,Z1309,Z1309⟩,(R u7 Z1971 7),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3860,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1477 u89 89) u125 125),Z2170,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3327,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z985,Z3959,Z985,Z985⟩,(R u1 Z1650 1),Z2339⟩,⟨⟨(R u1 Z379 1),Z3545,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1142 71),Z4033,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1851 u116 116),Z2432⟩,⟨⟨Z596,Z3722,Z596,Z596⟩,⟨(R Z1346 u59 59),Z4108,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2004 71),(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨(R Z760 u32 32),Z3882,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1510,Z2224,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3382,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1027 u5 5),(R Z3979 u76 76),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,Z2362⟩,⟨⟨Z437,Z3589,Z437,Z437⟩,⟨(R u120 Z1196 120),Z4051,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1890,Z2468⟩,⟨⟨(R Z630 u69 69),Z3760,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1400 u32 32),Z4129,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u57 Z2072 57),Z2712⟩,⟨⟨(R u65 Z830 65),Z3907,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1530,Z2240,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3427,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1056 u69 69),Z3995,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1744,Z2382⟩,⟨⟨Z481,Z3633,Z481,Z481⟩,⟨Z1269,Z4069,Z1269,Z1269⟩,(R u70 Z1935 70),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u70 Z670 70),Z3806,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1429,Z4151,Z1429,Z1429⟩,Z2135,Z2759⟩,⟨⟨Z882,Z3923,Z882,Z882⟩,Z1563,(R Z2272 u76 76),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 Z3255 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3947,Z935,Z935⟩,Z1627,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1110,(R (R Z4019 u32 32) u76 76),Z1110,Z1110⟩,(R u52 Z1805 52),Z2412⟩,⟨⟨Z537,Z3703,Z537,Z537⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4093 u32 32),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1977 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3864,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2183,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3335,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z999 u116 116),Z3963,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1658 1),Z2343⟩,⟨⟨(R u1 Z386 1),Z3566,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1150 71),Z4037,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1864,Z2436⟩,⟨⟨Z607,Z3733,Z607,Z607⟩,⟨(R Z1369 u89 89),Z4113,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2022,(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨Z781,Z3886,Z781,Z781⟩,Z1514,Z2228,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3388,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1034,Z3983,Z1034,Z1034⟩,Z1718,Z2367⟩,⟨⟨Z453,Z3596,Z453,Z453⟩,⟨(R u120 Z1204 120),Z4055,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R Z1901 u69 69),Z2476⟩,⟨⟨(R u6 Z641 6),Z3776,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1405,Z4133,Z1405,Z1405⟩,(R u57 Z2080 57),(R Z2724 u61 61)⟩,⟨⟨Z854,Z3911,Z854,Z854⟩,Z1534,Z2245,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3437,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1067 6),Z3999,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1748,Z2387⟩,⟨⟨Z495,Z3644,Z495,Z495⟩,⟨Z1274,Z4075,Z1274,Z1274⟩,(R u70 Z1944 70),Z2541⟩,⟨⟨(R u70 Z677 70),Z3817,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1434,Z4161,Z1434,Z1434⟩,(R Z2142 u58 58),Z2770⟩,⟨⟨Z892,Z3929,Z892,Z892⟩,Z1567,Z2276,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z900,Z3936,Z900,Z900⟩,Z1575,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1086 70),Z4006,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1768,Z2393⟩,⟨⟨Z516,Z3661,Z516,Z516⟩,⟨Z1286,Z4080,Z1286,Z1286⟩,(R u70 Z1951 70),Z2551⟩,⟨⟨(R u7 Z691 7),Z3837,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),Z2161,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3318,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z3952,Z951,Z951⟩,(R Z1637 u128 128),Z2331⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3521,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1124 7),(R Z4024 u76 76),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1836,Z2418⟩,⟨⟨Z549,Z3712,Z549,Z549⟩,⟨Z1330,(R Z4100 u32 32),Z1330,Z1330⟩,(R u71 Z1993 71),(R u52 (R u51 Z2604 51) 52)⟩,⟨⟨(R u71 Z729 71),Z3875,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,(R Z2193 u59 59),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3353,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,Z3970,Z1004,Z1004⟩,(R u65 Z1679 65),Z2353⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3574,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1158,Z4043,Z1158,Z1158⟩,Z1879,(R Z2456 u64 64)⟩,⟨⟨Z616,Z3743,Z616,Z616⟩,⟨Z1383,Z4120,Z1383,Z1383⟩,Z2048,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u1 Z798 1),Z3900,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1520,Z2233,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3413,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1043,Z3988,Z1043,Z1043⟩,Z1727,Z2374⟩,⟨⟨(R Z469 u76 76),Z3609,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1225 57),Z4062,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1915 6),(R Z2486 u128 128)⟩,⟨⟨(R u6 Z650 6),Z3787,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1416,Z4140,Z1416,Z1416⟩,Z2118,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z868,Z3916,Z868,Z868⟩,Z1550,Z2255,(R u123 (R u121 Z3037 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3231,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u51 Z907 51),Z3940,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1585,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3479,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z4012,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1795 u115 115),Z2398⟩,⟨⟨(R Z524 u76 76),Z3684,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R Z1294 u58 58),Z4085,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1965 7),Z2560⟩,⟨⟨(R u7 Z700 7),Z3854,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R (R Z2167 u105 105) u122 122),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3322,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u52 Z967 52),Z3956,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u1 Z1644 1),Z2335⟩,⟨⟨(R u1 Z373 1),Z3534,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1130 7),(R Z4030 u76 76),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1848 u116 116),Z2422⟩,⟨⟨Z553,Z3718,Z553,Z553⟩,⟨Z1339,Z4104,Z1339,Z1339⟩,(R u71 Z2000 71),(R u51 Z2613 51)⟩,⟨⟨Z739,Z3879,Z739,Z739⟩,(R Z1505 u32 32),(R u123 Z2215 123),Z2821⟩⟩,⟨⟨⟨Z164,Z3376,Z164,Z164⟩,⟨Z1019,Z3976,Z1019,Z1019⟩,Z1698,Z2359⟩,⟨⟨Z431,Z3581,Z431,Z431⟩,⟨Z1191,Z4048,Z1191,Z1191⟩,Z1884,(R Z2460 u64 64)⟩,⟨⟨Z625,Z3757,Z625,Z625⟩,⟨Z1390,Z4124,Z1390,Z1390⟩,Z2059,Z2706⟩,⟨⟨Z814,(R Z3904 u76 76),Z814,Z814⟩,Z1526,Z2237,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3422,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1053 u69 69),Z3992,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,Z2379⟩,⟨⟨Z477,Z3625,Z477,Z477⟩,⟨(R u57 Z1232 57),Z4066,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1923 6),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),Z3801,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1425 u76 76),Z4146,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2124,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z876,Z3920,Z876,Z876⟩,(R Z1558 u32 32),Z2263,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3236 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,(R Z3944 u76 76),Z925,Z925⟩,Z1619,Z2317⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3489,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1102 70),(R Z4016 u76 76),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1800,Z2409⟩,⟨⟨Z531,Z3696,Z531,Z531⟩,⟨Z1312,(R Z4090 u32 32),Z1312,Z1312⟩,(R u7 Z1973 7),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3861,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1478 u125 125),Z2172,(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨Z988,Z3960,Z988,Z988⟩,(R u1 Z1653 1),Z2340⟩,⟨⟨(R u1 Z382 1),Z3550,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1144 71),Z4034,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2433⟩,⟨⟨Z599,Z3724,Z599,Z599⟩,⟨(R Z1347 u59 59),Z4110,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2005,(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨(R Z763 u32 32),Z3883,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1511,Z2225,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3384,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1028 u5 5),(R Z3980 u76 76),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1710,Z2363⟩,⟨⟨Z440,Z3591,Z440,Z440⟩,⟨(R u120 Z1198 120),Z4052,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1892,Z2470⟩,⟨⟨Z633,Z3762,Z633,Z633⟩,⟨(R Z1401 u32 32),Z4130,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u57 Z2074 57),Z2713⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3908,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1531,Z2241,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3432,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z3996,Z1057,Z1057⟩,Z1745,Z2383⟩,⟨⟨Z484,Z3635,Z484,Z484⟩,⟨Z1270,Z4070,Z1270,Z1270⟩,(R u70 Z1938 70),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u70 Z673 70),Z3809,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1430,Z4152,Z1430,Z1430⟩,(R Z2138 u58 58),Z2760⟩,⟨⟨Z884,Z3924,Z884,Z884⟩,Z1564,(R Z2273 u76 76),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 Z3256 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z947 u115 115),Z3948,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1630,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3510,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),(R Z4020 u76 76),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u52 Z1807 52),Z2413⟩,⟨⟨Z539,Z3706,Z539,Z539⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4094 u32 32),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1978 7),(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨(R u71 Z721 71),Z3866,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2185,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3337,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1000 u116 116),Z3964,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u1 Z1659 1),Z2345⟩,⟨⟨Z391,Z3568,Z391,Z391⟩,⟨(R u71 Z1152 71),Z4038,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1866,Z2437⟩,⟨⟨Z609,Z3735,Z609,Z609⟩,⟨Z1375,Z4114,Z1375,Z1375⟩,(R Z2034 u56 56),(R u52 Z2661 52)⟩,⟨⟨(R Z786 u76 76),Z3895,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1516,Z2229,Z2846⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3390,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1035,Z3984,Z1035,Z1035⟩,Z1721,Z2368⟩,⟨⟨Z454,Z3598,Z454,Z454⟩,⟨(R u120 Z1207 120),Z4056,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1905,Z2479⟩,⟨⟨(R u6 Z642 6),Z3778,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1406,Z4135,Z1406,Z1406⟩,(R u57 Z2081 57),(R Z2725 u61 61)⟩,⟨⟨Z856,Z3912,Z856,Z856⟩,Z1545,Z2250,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3439,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),Z4000,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,Z2388⟩,⟨⟨Z496,Z3645,Z496,Z496⟩,⟨Z1275,Z4076,Z1275,Z1275⟩,(R u70 Z1946 70),(R u52 Z2544 52)⟩,⟨⟨(R u70 Z679 70),Z3823,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1439,Z4165,Z1439,Z1439⟩,(R Z2143 u58 58),Z2771⟩,⟨⟨Z894,Z3930,Z894,Z894⟩,Z1569,Z2280,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
