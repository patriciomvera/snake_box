import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372026984762366017742) (lf 155653) (lf 155653)) (node (lf 55528357404707) (lf 17046683653) (lf 55528357404707) (lf 55528357404707)) (lf 12819325087) (lf 119311441666201)) (node (node (lf 647175) (lf 68727664902204) (lf 647175) (lf 647175)) (node (lf 102815948431523) (lf 105563317338136) (lf 102815948431523) (lf 102815948431523)) (lf 5167980613) (lf 14967038159)) (node (node (lf 7895918115861830975622) (lf 3178765) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 131956025983066) (lf 106114751783085) (lf 106114751783085)) (lf 7969930299079227113608) (lf 130307766132901)) (node (node (lf 10805813397) (lf 3162443) (lf 10805813397) (lf 10805813397)) (lf 33539064487963) (lf 62127843434569) (lf 1071986469458690218))) (node (node (node (lf 73733) (lf 132507192107241) (lf 73733) (lf 73733)) (node (lf 25841275035683) (lf 14362001415) (lf 25841275035683) (lf 25841275035683)) (lf 292768064666468384) (lf 122610379350227)) (node (node (lf 139273) (lf 69826438225983) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 125355600674856) (lf 3288703013) (lf 3288703013)) (lf 56629748359235) (lf 17248805081)) (node (node (lf 88520954929289) (lf 3211543) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685090981) (lf 16644915320) (lf 12685090981) (lf 12685090981)) (lf 129206509461699) (lf 128108608643239)) (node (node (lf 6375596055) (lf 3318163) (lf 6375596055) (lf 6375596055)) (lf 104466155389082) (lf 712787) (lf 139104396091627))) (node (node (node (lf 1630343) (lf 9445818463007429755056) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 17046683655) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115288670369) (lf 1810525)) (node (node (lf 3025491222364862709779) (lf 141304359002353) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 8707709976289488486564) (lf 138550948364346) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 1153043565163184288)) (node (node (lf 50031738707987) (lf 3211559) (lf 50031738707987) (lf 50031738707987)) (lf 12349390998) (lf 14027432139) (lf 132506789404873)) (node (node (lf 35736342732825) (lf 1089543) (lf 35736342732825) (lf 35736342732825)) (lf 12685107357) (lf 6241804309) (lf 9298240007368016167084))) (node (node (node (lf 630829) (lf 140754200232120) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 15301640209) (lf 128105521160359) (lf 128105521160359)) (lf 3615931174303144902723) (lf 1135028616763637916)) (node (node (lf 702645114753925252) (lf 17249018049) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226795) (lf 15705112648) (lf 12819226795) (lf 12819226795)) (lf 43985364615176) (lf 15772442819)) (node (node (lf 981871590655615122) (lf 3309881) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416524441) (lf 7449731147) (lf 9150666052579048063144)) (node (node (lf 2885984291) (lf 14362001413) (lf 2885984291) (lf 2885984291)) (lf 69823350956079) (lf 119311441748119) (lf 132507192090855)))) (node (node (node (node (lf 9518817198302440767492) (lf 9372026984762097385646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 1105937) (lf 95119098552483) (lf 95119098552483)) (lf 17114325167) (lf 16711884953)) (node (node (lf 9961593105864873607174) (lf 141304224653533) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 125354526933016) (lf 129204361715875) (lf 129204361715875)) (lf 97926681079912863791333380) (lf 17114587295)) (node (node (lf 31337759301653) (lf 3293453) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751766697) (lf 126459138850916) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443753096) (lf 1062977070778040484)) (node (node (lf 14832345237) (lf 3211601) (lf 14832345237) (lf 14832345237)) (lf 4501284810151336230938) (lf 114912858317001) (lf 1941613))) (node (node (node (lf 1122437) (lf 141303419347177) (lf 1122437) (lf 1122437)) (node (lf 10846892702916925472774) (lf 15301640199) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 106115691421873) (lf 121510733439131)) (node (node (lf 1187977) (lf 69826371108926) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 136350717116456) (lf 7315234853) (lf 7315234853)) (lf 56630151012419) (lf 17248805025)) (node (node (lf 119309428007061) (lf 3195163) (lf 119309428007061) (lf 119309428007061)) (node (lf 12617973924) (lf 138554572243056) (lf 12617973924) (lf 12617973924)) (lf 1053955576194228418) (lf 131407143526599)) (node (node (lf 10805829783) (lf 3309933) (lf 10805829783) (lf 10805829783)) (lf 68723839311931) (lf 6107619411) (lf 130307900350669))) (node (node (node (lf 79791760605864921497911300) (lf 811091) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 11274616849) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933595545776) (lf 68725718605901)) (node (node (lf 10403111059) (lf 17249067257) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 119859653066816) (lf 4228259887) (lf 4228259887)) (lf 7896134315035445444742) (lf 6913040483)) (node (node (lf 10404369013426366930962) (lf 3195179) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35737953443865) (lf 14027432133) (lf 128108608430249)) (node (node (lf 106113677910173) (lf 1089553) (lf 106113677910173) (lf 106113677910173)) (lf 12953559213) (lf 5503483924) (lf 9298240007367613317292))) (node (node (node (lf 1679505) (lf 8523849851) (lf 1679505) (lf 1679505)) (node (lf 101716705222793) (lf 1916945) (lf 101716705222793) (lf 101716705222793)) (lf 15235326147) (lf 52232909938719)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040583343) (lf 139651399532616) (lf 16040583343) (lf 16040583343)) (lf 110514274869385) (lf 59930162520133)) (node (node (lf 6241361947) (lf 3211583) (lf 6241361947) (lf 6241361947)) (lf 12953526425) (lf 14027448523) (lf 9150666052578913616040)) (node (node (lf 3422904355) (lf 15301640197) (lf 3422904355) (lf 3422904355)) (lf 11732417495893935505438) (lf 118211661586583) (lf 140203907735783)))) (node (node (node (node (lf 1204359) (lf 62129856946225) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 11274616839) (lf 125905692565667) (lf 125905692565667)) (lf 35738356260921) (lf 52233044189267)) (node (node (lf 1302663) (lf 140754468831452) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 136349643374616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 140202699612367)) (node (node (lf 252219172996694036) (lf 3244303) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 7084346957107568115856) (lf 138553766936676) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1486237360290627659) (lf 1892455)) (node (node (lf 2214846491) (lf 3178845) (lf 2214846491) (lf 2214846491)) (lf 105016045559979) (lf 132505178595529) (lf 68727060930637))) (node (node (node (lf 1105927) (lf 141303419314385) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 1916935) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744825) (lf 122610245001371)) (node (node (lf 1204243) (lf 141304358756543) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 109963645616186) (lf 12684992683) (lf 12684992683)) (lf 98531217785703672605851654) (lf 14832771233)) (node (node (lf 7969822190145161576596) (lf 3244321) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366442385556) (lf 139654889193596) (lf 103366442385556) (lf 103366442385556)) (lf 6241755211) (lf 1044962122311188646)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (lf 68723839311901) (lf 6107586579) (lf 139104396091621))) (node (node (node (lf 7379454313395251101828) (lf 1859795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 252227970163589156) (lf 12885426193) (lf 252227970163589156) (lf 252227970163589156)) (lf 9445602263833815416992) (lf 12839492372788972978204)) (node (node (lf 1220629) (lf 17249067201) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 131954281152576) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 6913024035)) (node (node (lf 102814874558611) (lf 3309873) (lf 102814874558611) (lf 102814874558611)) (lf 1405158271937216536) (lf 15906611405) (lf 136904835899593)) (node (node (lf 12953329823) (lf 11274616837) (lf 12953329823) (lf 12953329823)) (lf 139101174472861) (lf 52232641372183) (lf 62129856897071))) (node (node (node (lf 1417373) (lf 8523833403) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 16643981329) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161633475) (lf 69825364418591)) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 15705227350) (lf 62125695688745) (lf 62125695688745)) (lf 128107668906183) (lf 59380406698052)) (node (node (lf 4093878293) (lf 3178821) (lf 4093878293) (lf 4093878293)) (lf 16711622809) (lf 13893198023) (lf 130307900334283)) (node (node (lf 11476967587) (lf 1916933) (lf 11476967587) (lf 11476967587)) (lf 106115691405471) (lf 999917878962176150) (lf 140203907735727)))) (node (node (node (node (lf 1597587) (lf 62129789829168) (lf 1597587) (lf 1597587)) (node (lf 15369314469) (lf 12885426183) (lf 15369314469) (lf 15369314469)) (lf 35738222010417) (lf 4501428942933745877018)) (node (node (lf 1695903) (lf 1153060608667254972) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (lf 1026932878448541828) (lf 9371950412022486253726)) (node (node (lf 88520954929301) (lf 3195157) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827363070096) (lf 136354877866086) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 120410282221763) (lf 60480052543526)) (node (node (lf 2080595991) (lf 3162463) (lf 2080595991) (lf 2080595991)) (lf 104466222637226) (lf 16174948557) (lf 13429734148748914294828))) (node (node (node (lf 581639) (lf 9445818464107210014896) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 16643981319) (lf 11745419427) (lf 11745419427)) (lf 141300197728441) (lf 999920078253867162)) (node (node (lf 1812127763) (lf 140754602934462) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 126456320278586) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 17248690337)) (node (node (lf 1269787) (lf 3195173) (lf 1269787) (lf 1269787)) (lf 12819161239) (lf 7315529805) (lf 136904835916005)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 14698569923) (lf 139104396091565))) (node (node (node (lf 237573) (lf 141303956185273) (lf 237573) (lf 237573)) (node (lf 97318121824421) (lf 14362001425) (lf 97318121824421) (lf 97318121824421)) (lf 6644342851) (lf 139103053766861)) (node (node (lf 10182728842672787832836) (lf 141304224686273) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702695) (lf 117661166649416) (lf 11879702695) (lf 11879702695)) (lf 43985364631620) (lf 15369789603)) (node (node (lf 120407194820755) (lf 3277107) (lf 120407194820755) (lf 120407194820755)) (lf 2039993) (lf 6376005711) (lf 136905372803241)) (node (node (lf 12953329817) (lf 12885426181) (lf 12953329817) (lf 12953329817)) (lf 1564735) (lf 51682885550102) (lf 69826438291503))) (node (node (node (lf 253969) (lf 68727732019261) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 17046683665) (lf 1400875) (lf 1400875)) (lf 4899512387) (lf 14967070935)) (node (node (lf 14429659287) (lf 3178761) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446957) (lf 139652339056726) (lf 62126769446957) (lf 62126769446957)) (lf 119310502109321) (lf 130307766132963)) (node (node (lf 10805813403) (lf 3162439) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 16040714439) (lf 131407411962027)) (node (node (lf 15235113123) (lf 16643981317) (lf 15235113123) (lf 15235113123)) (lf 17114341567) (lf 14564384969) (lf 140203773485263))))) (node (node (node (node (node (lf 286739) (lf 9372026984762366017710) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 17046741118) (lf 55528357437477) (lf 55528357437477)) (lf 17114325179) (lf 136903762043033)) (node (node (lf 385055) (lf 68727664771132) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 109961363914776) (lf 129204227498147) (lf 129204227498147)) (lf 55530505183301) (lf 17114587351)) (node (node (lf 1253401) (lf 3195149) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 136354072559706) (lf 106114751783081) (lf 106114751783081)) (lf 8560226109437932765320) (lf 128108474179749)) (node (node (lf 12684894365) (lf 3195211) (lf 12684894365) (lf 12684894365)) (lf 34638576115739) (lf 62127843418185) (lf 1071986469458493610))) (node (node (node (lf 172037) (lf 141303419363561) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 14362402902) (lf 56627600613411) (lf 56627600613411)) (lf 292768064398032928) (lf 122610379350219)) (node (node (lf 270353) (lf 69827176546398) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 126455112319016) (lf 4094042157) (lf 4094042157)) (lf 47834058006599) (lf 14967054497)) (node (node (lf 101715631349911) (lf 3227927) (lf 101715631349911) (lf 101715631349911)) (node (lf 12685090965) (lf 16913350780) (lf 12685090965) (lf 12685090965)) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 6375858207) (lf 3342687) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 745555) (lf 132507057873101))) (node (node (node (lf 40134926082057) (lf 1007715) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 17046757502) (lf 1384489) (lf 1384489)) (lf 141300197695649) (lf 6241869901)) (node (node (lf 10134659219) (lf 17249067261) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 1153043564894748832)) (node (node (lf 10404224882845128286226) (lf 3227943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954029718) (lf 13758980293) (lf 132506789404841)) (node (node (lf 10625473221738958618640) (lf 1106053) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16980091067) (lf 6241689621) (lf 8855504637150434525356))) (node (node (node (lf 9887797121271134814212) (lf 136904768684216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402121) (lf 15302008932) (lf 128104447402121) (lf 128104447402121)) (lf 13356277955) (lf 1826911)) (node (node (lf 1237015) (lf 17248952513) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 131954818023496) (lf 16040452267) (lf 16040452267)) (lf 114912455614661) (lf 15772442787)) (node (node (lf 1286173) (lf 3195197) (lf 1286173) (lf 1286173)) (lf 16711622825) (lf 6375989319) (lf 8855486620552901755048)) (node (node (lf 3422855203) (lf 14362386518) (lf 3422855203) (lf 3422855203)) (lf 69823350956063) (lf 122610110881943) (lf 140203907735787)))) (node (node (node (node (lf 1204357) (lf 9372022478413690945710) (lf 1204357) (lf 1204357)) (node (lf 11342749859) (lf 1187975) (lf 11342749859) (lf 11342749859)) (lf 17114325151) (lf 136903761928345)) (node (node (lf 1302673) (lf 141304224653501) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 126454038577176) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 18143619768329) (lf 3326221) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 15705342052) (lf 132503030833321) (lf 132503030833321)) (lf 1663051) (lf 1044961022799544484)) (node (node (lf 14832607389) (lf 3244369) (lf 14832607389) (lf 14832607389)) (lf 4501284810151336165402) (lf 14027448525) (lf 68727060930661))) (node (node (node (lf 1220741) (lf 132507057856721) (lf 1220741) (lf 1220741)) (node (lf 10847144907794593103878) (lf 15301927012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115691421857) (lf 121510733373595)) (node (node (lf 1319057) (lf 572024230268092478) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 138549740404776) (lf 7315365933) (lf 7315365933)) (lf 56630687883331) (lf 17248788697)) (node (node (lf 119309428072601) (lf 3277083) (lf 119309428072601) (lf 119309428072601)) (node (lf 12617973908) (lf 139654083887216) (lf 12617973908) (lf 12617973908)) (lf 1679437) (lf 131407143297191)) (node (node (lf 12819112095) (lf 3342701) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 5839151171) (lf 130307900350637))) (node (node (node (lf 110512261243017) (lf 811059) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174537) (lf 11275477032) (lf 31338833174537) (lf 31338833174537)) (lf 9445602264933595545760) (lf 68725718605853)) (node (node (lf 14161207443) (lf 141304358969537) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 125357211287616) (lf 7449485359) (lf 7449485359)) (lf 8486430125394151096454) (lf 6778806339)) (node (node (lf 87421711769747) (lf 3309867) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023593) (lf 15906513101) (lf 136905372803301)) (node (node (lf 10805829789) (lf 1187973) (lf 10805829789) (lf 10805829789)) (lf 12953559197) (lf 50583038361620) (lf 1957999))) (node (node (node (lf 1286277) (lf 8389615707) (lf 1286277) (lf 1286277)) (node (lf 128105521225897) (lf 1917073) (lf 128105521225897) (lf 128105521225897)) (lf 13624729795) (lf 69825364451407)) (node (node (lf 10256524826167014998022) (lf 3195139) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959783715651750) (lf 119861129461846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013063) (lf 59930162520101)) (node (node (lf 2214830101) (lf 3277119) (lf 2214830101) (lf 2214830101)) (lf 16711688377) (lf 14027448519) (lf 131407546245347)) (node (node (lf 6644129827) (lf 15301910628) (lf 6644129827) (lf 6644129827)) (lf 11732696719070832476190) (lf 122609976533143) (lf 132507192058063)))) (node (node (node (node (lf 1335431) (lf 62129856716849) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 11275395112) (lf 15369281699) (lf 15369281699)) (lf 35738356260913) (lf 52233044189211)) (node (node (lf 1433735) (lf 140754468831420) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 138548666662936) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 918844288368394372) (lf 140202699612319)) (node (node (lf 252215324504653832) (lf 3260687) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 8855234388183685070992) (lf 139653278580836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 113813212455107) (lf 61029808365639)) (node (node (lf 2214846487) (lf 3195229) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 16174948559) (lf 68727060930605))) (node (node (node (lf 73735) (lf 141303419314353) (lf 73735) (lf 73735)) (node (lf 11745435815) (lf 1917063) (lf 11745435815) (lf 11745435815)) (lf 106115691323553) (lf 120410684874907)) (node (node (lf 1543675923) (lf 140203773386943) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 117660227125306) (lf 15906218155) (lf 15906218155)) (lf 98531217821735768159698950) (lf 17248788641)) (node (node (lf 7969822186296669536392) (lf 3277089) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819308711) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 14966579355) (lf 3309935) (lf 14966579355) (lf 14966579355)) (lf 11658630518499585654812) (lf 14698602707) (lf 132507057823949))) (node (node (node (lf 237585) (lf 1851602) (lf 237585) (lf 237585)) (node (lf 252224121671548936) (lf 12886089792) (lf 252224121671548936) (lf 252224121671548936)) (lf 1597507) (lf 14832853197)) (node (node (lf 1677893651) (lf 17249050873) (lf 1677893651) (lf 1677893651)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 15504023779)) (node (node (lf 120407060603027) (lf 3162419) (lf 120407060603027) (lf 120407060603027)) (lf 1581241) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 106113677893785) (lf 11275378728) (lf 106113677893785) (lf 106113677893785)) (lf 16980091053) (lf 51682885648454) (lf 69826572574799))) (node (node (node (lf 1679517) (lf 8255135803) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 16644186232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235375299) (lf 12913148743045081579550)) (node (node (lf 118207768879251) (lf 3260675) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446959) (lf 131955757547606) (lf 62126769446959) (lf 62126769446959)) (lf 128107132035269) (lf 59380406698020)) (node (node (lf 6241361941) (lf 3195205) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 14966972619) (lf 130307900334251)) (node (node (lf 15235063971) (lf 1917061) (lf 15235063971) (lf 15235063971)) (lf 140200686117051) (lf 972895731106496662) (lf 140203773485287)))) (node (node (node (node (lf 1597603) (lf 508967238280806448) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 12886007872) (lf 15369347237) (lf 15369347237)) (lf 35738221944865) (lf 4501428942933745811482)) (node (node (lf 1695919) (lf 2089087) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 109962437656616) (lf 3288703019) (lf 3288703019)) (lf 1026932878649892996) (lf 14967087321)) (node (node (lf 84122774184073) (lf 3227925) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840803) (lf 138553901154406) (lf 3959840803) (lf 3959840803)) (lf 129206375243971) (lf 56631426072614)) (node (node (lf 4228112411) (lf 3211615) (lf 4228112411) (lf 4228112411)) (lf 104466222637210) (lf 16174948553) (lf 13429788193594314162220))) (node (node (node (lf 1122439) (lf 8892402629997261095088) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 16644104312) (lf 127005338427555) (lf 127005338427555)) (lf 106115557105825) (lf 999920078253801626)) (node (node (lf 3422740499) (lf 1153061708313116862) (lf 3422740499) (lf 3422740499)) (node (lf 12684992677) (lf 15704997946) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 1153043565163249872)) (node (node (lf 50031738724379) (lf 3227941) (lf 50031738724379) (lf 50031738724379)) (lf 104465954029718) (lf 6241755205) (lf 128108608659657)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 14698569875) (lf 139104127590605))) (node (node (node (lf 368645) (lf 136904835801273) (lf 368645) (lf 368645)) (node (lf 101716168335525) (lf 14362484822) (lf 101716168335525) (lf 101716168335525)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 10268876947) (lf 17249050817) (lf 10268876947) (lf 10268876947)) (node (lf 12819243183) (lf 119860189937736) (lf 12819243183) (lf 12819243183)) (lf 360328107062231048) (lf 15772475619)) (node (node (lf 120409073901723) (lf 3309875) (lf 120409073901723) (lf 120409073901723)) (lf 12953526441) (lf 7449747535) (lf 132506789159081)) (node (node (lf 7084274890716363292816) (lf 12885991488) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244527) (lf 423386199232135190) (lf 13503521126143398363182))) (node (node (node (lf 385041) (lf 68727731888189) (lf 385041) (lf 385041)) (node (lf 1342097980676988962) (lf 17046839422) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 55530236715075) (lf 14967070927)) (node (node (lf 10671546515) (lf 3211529) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446953) (lf 125358956118106) (lf 62126769446953) (lf 62126769446953)) (lf 128106595131529) (lf 128108474425541)) (node (node (lf 10537361557) (lf 3211591) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 16040845519) (lf 131407411765419)) (node (node (lf 1017906985415508131) (lf 16644087928) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 140200686117039) (lf 16711885015) (lf 140203773485231))))) (node (node (node (node (node (lf 548883) (lf 8855513644349823500462) (lf 548883) (lf 548883)) (node (lf 10773096719422698307588) (lf 139271) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140200551866543) (lf 16711885001)) (node (node (lf 647199) (lf 563017030879117372) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 117657945423896) (lf 129205167038635) (lf 129205167038635)) (lf 6778593349) (lf 14967038111)) (node (node (lf 18143619768341) (lf 3244301) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 138553095848026) (lf 132503030849705) (lf 132503030849705)) (lf 8560262138234951729288) (lf 130307497435301)) (node (node (lf 14832378013) (lf 3342667) (lf 14832378013) (lf 14832378013)) (lf 2287666513556575436826) (lf 12396576851988690042896) (lf 1062978719843958954))) (node (node (node (lf 303109) (lf 132507192074449) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 14630469639) (lf 56628003282983) (lf 56628003282983)) (lf 292766964886405152) (lf 122610379350171)) (node (node (lf 401425) (lf 69827176546366) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 15704850472) (lf 7315267629) (lf 7315267629)) (lf 56630151028807) (lf 17248805073)) (node (node (lf 119309428007063) (lf 3277079) (lf 119309428007063) (lf 119309428007063)) (node (lf 12684927125) (lf 17047568510) (lf 12684927125) (lf 12684927125)) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 3468267126628559306774) (lf 3178861) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 35738222026797) (lf 680003) (lf 132507057873069))) (node (node (node (lf 79790579942186610048679940) (lf 1007699) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 10200743953) (lf 26940786663461) (lf 26940786663461)) (lf 141300197630113) (lf 8389369947)) (node (node (lf 10403094675) (lf 141304359002305) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 109964048269376) (lf 3288719403) (lf 3288719403)) (lf 127008023044291) (lf 1153042465383121056)) (node (node (lf 10404368998033204142098) (lf 3309863) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12752044182) (lf 14832738507) (lf 136904835915977)) (node (node (lf 10625612834976808796176) (lf 139269) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139100906021037) (lf 6174687300) (lf 9298240007368015970476))) (node (node (node (lf 1286289) (lf 1153058409375531192) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 15435874321) (lf 128104984289445) (lf 128104984289445)) (lf 13624713411) (lf 52232909938767)) (node (node (lf 47830433718291) (lf 9482770506747171700928) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 136352864600136) (lf 12819226791) (lf 12819226791)) (lf 119310502125765) (lf 8634112179769926238370)) (node (node (lf 1946378261) (lf 3277117) (lf 1946378261) (lf 1946378261)) (lf 16711622809) (lf 7449731143) (lf 9150634525732254580904)) (node (node (lf 3422871587) (lf 14630469637) (lf 3422871587) (lf 3422871587)) (lf 69823216705583) (lf 122609976631495) (lf 132507192090831)))) (node (node (node (node (lf 1335429) (lf 1974385) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 10200743943) (lf 125905424130211) (lf 125905424130211)) (lf 9371810785588751483038) (lf 1117012018962432152)) (node (node (lf 1433745) (lf 141304224522429) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 15704719384) (lf 129205167022243) (lf 129205167022243)) (lf 125907571876035) (lf 140202699612375)) (node (node (lf 18143619751945) (lf 3162383) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607917) (lf 131956697071716) (lf 132504104607917) (lf 132504104607917)) (lf 50033081278531) (lf 1062975421309026468)) (node (node (lf 8117414157133615939732) (lf 3260753) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4501275802401721630746) (lf 132505178595533) (lf 62129722662989))) (node (node (node (lf 1351813) (lf 132507057856689) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 15435874311) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744829) (lf 122610245066955)) (node (node (lf 1450129) (lf 141304358887647) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 139649252048936) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 14832836769)) (node (node (lf 6789122479188201341064) (lf 3178785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12349374612) (lf 138555109113976) (lf 12349374612) (lf 12349374612)) (lf 5436448843) (lf 1071984270166999238)) (node (node (lf 14966595743) (lf 3162479) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 5839151123) (lf 139104127639757))) (node (node (node (lf 6198790635083801870468) (lf 679987) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061861) (lf 12482723857) (lf 31339370061861) (lf 31339370061861)) (lf 9445602264933595480224) (lf 8389369933)) (node (node (lf 14161240211) (lf 17249067249) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 126456722931776) (lf 4228243499) (lf 4228243499)) (lf 8486466154191170060422) (lf 6778806307)) (node (node (lf 102815008792731) (lf 3178801) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023577) (lf 14832738501) (lf 132506789388489)) (node (node (lf 106113677910169) (lf 10200743941) (lf 106113677910169) (lf 106113677910169)) (lf 16980123837) (lf 6174572564) (lf 69826572574823))) (node (node (node (lf 1417349) (lf 8389615675) (lf 1417349) (lf 1417349)) (node (lf 128104984289417) (lf 16107044881) (lf 128104984289417) (lf 128104984289417)) (lf 14161600707) (lf 69825364451359)) (node (node (lf 10256777031044682629126) (lf 3219847) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1450033) (lf 125358687682646) (lf 1450033) (lf 1450033)) (lf 128107132035271) (lf 55531981545509)) (node (node (lf 4093911069) (lf 3309887) (lf 4093911069) (lf 4093911069)) (lf 12416524441) (lf 14966989007) (lf 131407546245323)) (node (node (lf 3615787041520735256611) (lf 15435874309) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12953575611) (lf 999917878962176198) (lf 132507192058031)))) (node (node (node (node (lf 1597575) (lf 62129722499121) (lf 1597575) (lf 1597575)) (node (lf 11611218085) (lf 12482723847) (lf 11611218085) (lf 11611218085)) (lf 35738356228145) (lf 4501428942933745877066)) (node (node (lf 1695879) (lf 140754468700348) (lf 1695879) (lf 1695879)) (node (lf 1053944578930204834) (lf 139648178307096) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412634141899923931268) (lf 140202699579599)) (node (node (lf 252219172996694024) (lf 3293455) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 8855301943827497320592) (lf 15705358438) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416455883) (lf 61029808136231)) (node (node (lf 4228128799) (lf 3277149) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 14027432137) (lf 68726792429645))) (node (node (node (lf 188423) (lf 132506789224625) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 16107044871) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744801) (lf 999920078253867210)) (node (node (lf 1812111379) (lf 140754603065566) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 119859250413626) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 17248755921)) (node (node (lf 7969822190145161576584) (lf 3326241) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819308695) (lf 5436448837) (lf 1071983720075411622)) (node (node (lf 12819095703) (lf 3342703) (lf 12819095703) (lf 12819095703)) (lf 11658900734477227884572) (lf 14430134467) (lf 132507057823917))) (node (node (node (lf 368657) (lf 2039929) (lf 368657) (lf 368657)) (node (lf 252227970163589128) (lf 13422362641) (lf 252227970163589128) (lf 252227970163589128)) (lf 4765294659) (lf 16980353243)) (node (node (lf 1946329107) (lf 141304224751809) (lf 1946329107) (lf 1946329107)) (node (lf 7449600047) (lf 138551351017536) (lf 7449600047) (lf 7449600047)) (lf 44535120453641) (lf 15772459235)) (node (node (lf 120409073885339) (lf 3195187) (lf 120409073885339) (lf 120409073885339)) (lf 1515689) (lf 1695823) (lf 128108474212521)) (node (node (lf 10805813401) (lf 12482723845) (lf 10805813401) (lf 10805813401)) (lf 16980091037) (lf 51682885648406) (lf 69826572574767))) (node (node (node (lf 1679533) (lf 2072701) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 16912449553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8338874188302428700867) (lf 12913288357382577569822)) (node (node (lf 10671562903) (lf 3326211) (lf 10671562903) (lf 10671562903)) (node (lf 35737416605737) (lf 136353804124246) (lf 35737416605737) (lf 35737416605737)) (lf 114912455598217) (lf 55531914428452)) (node (node (lf 6241624093) (lf 3227973) (lf 6241624093) (lf 6241624093)) (lf 136902151184553) (lf 16040714443) (lf 130307900137643)) (node (node (lf 11476983971) (lf 16107044869) (lf 11476983971) (lf 11476983971)) (lf 12953575599) (lf 999917878962077846) (lf 131407411994831)))) (node (node (node (node (lf 873787397950718084) (lf 62129789599792) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 13422362631) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 292768064666533936) (lf 4501419935184131276826)) (node (node (lf 927837191354318982) (lf 69827243663455) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 117659019165736) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 17248805085)) (node (node (lf 101715094462613) (lf 3277077) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 139653412798566) (lf 3959840787) (lf 3959840787)) (lf 129207314784459) (lf 60480052314150)) (node (node (lf 6375596059) (lf 3244383) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 8855378520966094717072) (lf 13429788191944442740780))) (node (node (node (lf 1237127) (lf 9445818464107209818288) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 16912449543) (lf 15503515811) (lf 15503515811)) (lf 141300197728433) (lf 990912328639266970)) (node (node (lf 5570224147) (lf 140203706269886) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 131953878499386) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 999920078052524192)) (node (node (lf 32437673615379) (lf 3309861) (lf 32437673615379) (lf 32437673615379)) (lf 12752191654) (lf 7315497029) (lf 128108608659625)) (node (node (lf 1318945) (lf 57349) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 981902380672499858) (lf 139104127590573))) (node (node (node (lf 368669) (lf 140754200363224) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 14630469649) (lf 128104447402149) (lf 128104447402149)) (lf 6644359235) (lf 16980353229)) (node (node (lf 10537312403) (lf 17249018097) (lf 10537312403) (lf 10537312403)) (node (lf 16040468655) (lf 125357748158536) (lf 16040468655) (lf 16040468655)) (lf 40136872591368) (lf 15504007363)) (node (node (lf 120409073868947) (lf 3178809) (lf 120409073868947) (lf 120409073868947)) (lf 12953526425) (lf 5302214727) (lf 136904835670185)) (node (node (lf 1335331) (lf 13422362629) (lf 1335331) (lf 1335331)) (lf 35738356244511) (lf 122610110882003) (lf 13503584177088541343790))) (node (node (node (lf 647185) (lf 68726792364093) (lf 647185) (lf 647185)) (node (lf 1342104577880981547) (lf 92369177608216) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 5167947843) (lf 17114587355)) (node (node (lf 14429642899) (lf 3227913) (lf 14429642899) (lf 14429642899)) (node (lf 91882494582086001678942224) (lf 126458467762266) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668971721) (lf 128108474425509)) (node (node (lf 12684861595) (lf 3227975) (lf 12684861595) (lf 12684861595)) (lf 34638710399027) (lf 8781650092566125297862) (lf 129207851638955)) (node (node (lf 1351717) (lf 16912449541) (lf 1351717) (lf 1351717)) (lf 140200686117023) (lf 14564384921) (lf 140203773452495))))) (node (node (node (node (node (lf 548899) (lf 9372026984762365821102) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 1187847) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 140200551866527) (lf 14564270233)) (node (node (lf 647215) (lf 68726725247036) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 119856968712216) (lf 102816082649251) (lf 102816082649251)) (lf 6778626117) (lf 17114587343)) (node (node (lf 13745439023113) (lf 3260685) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 139652607492186) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443769480) (lf 1062977070778040516)) (node (node (lf 12684861589) (lf 3178833) (lf 12684861589) (lf 12684861589)) (lf 4501284810151336230954) (lf 12396716465226540220432) (lf 1071985919098699946))) (node (node (node (lf 565253) (lf 132507192074417) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 14630838362) (lf 56628003266595) (lf 56628003266595)) (lf 106115691421881) (lf 121510733439179)) (node (node (lf 663569) (lf 69827176415294) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 131952670539816) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 14966988961)) (node (node (lf 119307817394325) (lf 3162395) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366442385556) (lf 136355548954736) (lf 103366442385556) (lf 103366442385556)) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 10805829787) (lf 3195245) (lf 10805829787) (lf 10805829787)) (lf 35738222026781) (lf 679955) (lf 139104127639781))) (node (node (node (lf 79791760533807327459983364) (lf 1007667) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 10201735192) (lf 22542605918217) (lf 22542605918217)) (lf 7121298999747529801888) (lf 6241869853)) (node (node (lf 14161191059) (lf 141304358969585) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 117660629778496) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 1859683)) (node (node (lf 10404369013426501156891) (lf 3162411) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1515577) (lf 15906480331) (lf 136904835915945)) (node (node (lf 88521357631641) (lf 1187845) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021021) (lf 6174687252) (lf 9298226494919463764140))) (node (node (node (lf 1417361) (lf 1153058409375531192) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 15436226662) (lf 128105521160357) (lf 128105521160357)) (lf 14161584323) (lf 69825364451415)) (node (node (lf 47830836387863) (lf 3162371) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 138551887888456) (lf 16040452263) (lf 16040452263)) (lf 128106595147973) (lf 1876069)) (node (node (lf 4093878299) (lf 3162431) (lf 4093878299) (lf 4093878299)) (lf 12953526441) (lf 7449862223) (lf 9150666052579047833768)) (node (node (lf 6644097059) (lf 14630821978) (lf 6644097059) (lf 6644097059)) (lf 69823216705567) (lf 122609976631447) (lf 132507192090799)))) (node (node (node (node (lf 1597573) (lf 62129856946257) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 10201653272) (lf 11611185315) (lf 11611185315)) (lf 1581121) (lf 1794139)) (node (node (lf 1695889) (lf 139104127525053) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 131951596797976) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 31338296188949) (lf 3211535) (lf 31338296188949) (lf 31338296188949)) (node (lf 132504104607913) (lf 136354743648356) (lf 132504104607913) (lf 132504104607913)) (lf 1486230763086635074) (lf 1062977070777794724)) (node (node (lf 1302559) (lf 3342673) (lf 1302559) (lf 1302559)) (lf 4501284809600976371738) (lf 14027448521) (lf 62129722662957))) (node (node (node (lf 1613957) (lf 141303419347121) (lf 1613957) (lf 1613957)) (node (lf 11342766243) (lf 15436144742) (lf 11342766243) (lf 11342766243)) (lf 106115691389089) (lf 122610245066907)) (node (node (lf 1712273) (lf 141304358887615) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 105565599039546) (lf 11611234469) (lf 11611234469)) (lf 98530627489893313900199942) (lf 17248788689)) (node (node (lf 7969714099905612644488) (lf 3211553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12617810068) (lf 139654620758136) (lf 12617810068) (lf 12617810068)) (lf 5167996997) (lf 1071984270166999206)) (node (node (lf 10671579287) (lf 3211631) (lf 10671579287) (lf 10671579287)) (lf 68723839311917) (lf 6107586627) (lf 139104127639725))) (node (node (node (lf 7379382255801213173892) (lf 67076786634802) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 12483436602) (lf 26940786647049) (lf 26940786647049)) (lf 9445602264933327044768) (lf 8389369885)) (node (node (lf 945840594210685075) (lf 141304358904001) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 7449468971) (lf 15705047104) (lf 7449468971) (lf 7449468971)) (lf 8486466157489704943750) (lf 6913024067)) (node (node (lf 120407194837147) (lf 3211569) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 15906480325) (lf 132506789388457)) (node (node (lf 10805829785) (lf 10201636888) (lf 10805829785) (lf 10805829785)) (lf 139101174472877) (lf 1761367) (lf 62129856897103))) (node (node (node (lf 1679493) (lf 8523833435) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 16107315312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235342531) (lf 69825364418639)) (node (node (lf 87421443301523) (lf 3227907) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416622121) (lf 126458199326806) (lf 35737416622121) (lf 35737416622121)) (lf 114912455614601) (lf 59930162274341)) (node (node (lf 6241394717) (lf 3350935) (lf 6241394717) (lf 6241394717)) (lf 16711622825) (lf 16040730831) (lf 131407546245291)) (node (node (lf 11208532131) (lf 15436128358) (lf 11208532131) (lf 11208532131)) (lf 106115691405487) (lf 8191327264458147414166) (lf 140203907735759)))) (node (node (node (node (lf 1335443) (lf 62129789829200) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 12483354682) (lf 125905692598437) (lf 125905692598437)) (lf 35738356162593) (lf 3468402267056396386330)) (node (node (lf 1433759) (lf 139104060407996) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 102265856147496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1026930679425286276) (lf 140202699579551)) (node (node (lf 252219172996677640) (lf 3326223) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 8855301943827497287824) (lf 131956831289446) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129206509478091) (lf 60480052543558)) (node (node (lf 6375612447) (lf 3342685) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 132505178579145) (lf 68726792429613))) (node (node (node (lf 319495) (lf 9445818464107210014928) (lf 319495) (lf 319495)) (node (lf 15503532199) (lf 16107233392) (lf 15503532199) (lf 15503532199)) (lf 106115557171361) (lf 8191345281055680184474)) (node (node (lf 3422724115) (lf 140754603065534) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 125356808634426) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 17248755873)) (node (node (lf 7969822190145161560200) (lf 3178789) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416508055) (lf 6241787981) (lf 132506789404901)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (lf 12953559227) (lf 14430134419) (lf 139104396091597))) (node (node (node (lf 630801) (lf 141303956185305) (lf 630801) (lf 630801)) (node (lf 252227970163572744) (lf 13422960712) (lf 252227970163572744) (lf 252227970163572744)) (lf 5033730115) (lf 14832853149)) (node (node (lf 1946361877) (lf 17249050865) (lf 1946361877) (lf 1946361877)) (node (lf 11879702699) (lf 139650862661696) (lf 11879702699) (lf 11879702699)) (lf 44535120437257) (lf 15369789635)) (node (node (lf 102815008776339) (lf 3227955) (lf 102815008776339) (lf 102815008776339)) (lf 1515673) (lf 5436465223) (lf 136905372803273)) (node (node (lf 12953329821) (lf 12483338298) (lf 12953329821) (lf 12953329821)) (lf 9298023808194401632412) (lf 47834259308566) (lf 69826438291535))) (node (node (node (lf 918828892453732484) (lf 68727732019293) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 16912621692) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 12913288357382309134366)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695672361) (lf 138552827412566) (lf 62125695672361) (lf 62125695672361)) (lf 128107668906181) (lf 59380406452260)) (node (node (lf 3394471143134332141588) (lf 3342661) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 136902151184537) (lf 14966972615) (lf 131407411962059)) (node (node (lf 15235080355) (lf 16107217008) (lf 15235080355) (lf 15235080355)) (lf 12953575583) (lf 999917328870719638) (lf 131407411994799)))) (node (node (node (node (lf 1089541) (lf 62129655382064) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 13422878792) (lf 1368103) (lf 1368103)) (lf 292768064666533920) (lf 4501428942383386017818)) (node (node (lf 1187857) (lf 69827243663423) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 119858042454056) (lf 7315234859) (lf 7315234859)) (lf 47833655337027) (lf 14967054545)) (node (node (lf 119307280507029) (lf 3162391) (lf 119307280507029) (lf 119307280507029)) (node (lf 1378133375235407890) (lf 16108044400) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 120410416439491) (lf 128108608643271)) (node (node (lf 4228112407) (lf 3277151) (lf 4228112407) (lf 4228112407)) (lf 103366643761306) (lf 1728595) (lf 132507057873125))) (node (node (node (lf 1368199) (lf 9445818464106941382832) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 16912539772) (lf 15503581351) (lf 15503581351)) (lf 141300197728417) (lf 999919527894007962)) (node (node (lf 3422773267) (lf 141304359002361) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 136351925076026) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 1153043565163249824)) (node (node (lf 50031738740763) (lf 3162407) (lf 50031738740763) (lf 50031738740763)) (lf 12752191638) (lf 7315628109) (lf 136905372803303)) (node (node (lf 35736342749209) (lf 1105925) (lf 35736342749209) (lf 35736342749209)) (lf 12685107373) (lf 6241804357) (lf 9298240007368016167116))) (node (node (node (lf 630813) (lf 140754200363192) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 14630920282) (lf 128104984289447) (lf 128104984289447)) (lf 5570650179) (lf 16980353181)) (node (node (lf 10537345173) (lf 141303956250817) (lf 10537345173) (lf 10537345173)) (node (lf 11745452199) (lf 126457259802696) (lf 11745452199) (lf 11745452199)) (lf 43985364631560) (lf 15504007331)) (node (node (lf 837756402579759250) (lf 3211577) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711688377) (lf 6375989323) (lf 9150666052579048063176)) (node (node (lf 2617548835) (lf 13422862408) (lf 2617548835) (lf 2617548835)) (lf 69823350956091) (lf 119311441748167) (lf 13503584176538181550126))) (node (node (node (lf 253959) (lf 68727664902236) (lf 253959) (lf 253959)) (node (lf 129204361732267) (lf 102264782405656) (lf 129204361732267) (lf 129204361732267)) (lf 6778560579) (lf 14967070879)) (node (node (lf 14429708439) (lf 3293449) (lf 14429708439) (lf 14429708439)) (node (lf 91882494649641645491191824) (lf 15705260122) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443769540) (lf 130307766132933)) (node (node (lf 14832345243) (lf 3342663) (lf 14832345243) (lf 14832345243)) (lf 34638710399003) (lf 1712209) (lf 1071986469458690250)) (node (node (lf 55528088969251) (lf 16912523388) (lf 55528088969251) (lf 55528088969251)) (lf 12819325103) (lf 136903762043081) (lf 140203773452463))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33862d085c699bf02b40548347193d337611e873499b708f43984cd98caa225266bc5290c7d335605780ad07be22943e588d71079334e460889099a31b944294ccf86b20ca2666c35308a1332e24186f0999311ec24f84dc998f235c4484cc58b5a330e18e884e99831e2444b4cbf8b4a32ea65ec0d1065932ee50389c7013e034c06b8b4e99730e8c1944cb787b20d12475c9bb11d52d565aa8088996b0a9c15084249967087c38c4cb183fa32be3c48b9691d3240403148e791d2239a656c3d907461132655c4a70ba532a61fc844e994f121437849b381121f6c48a89a1136532462fb85f10bf2132a313c85308e232443138890994b26e44c04ca388ca150c24c4c418b323102650c35b193f08dc13a4bc387a22f0a64ec54b0a921c1a64dc5b30cc132663f6823b0e5d325e1ad833c9927324c64ac65d0f762242649cbeb1122224c32f8bc299232dfc2934c69898e31a2647c55100ee197c3e34c8d8a9a124a645c54d093132163f6883e9907320c3dd87bd19093226369870a990f320c3dc87b7190b2d7c03b83d11129320e4488893079e2d7a640c043022d13ae2f884eb0bed2d7e32d8b5e98ff0fe445c4c7d86e6076409a4c7b8c0e1b0a63cc3cd065531de25e872c98eb1a0435d4c738e821cba638c30f089131be42082dd106d31b6117834098d71a0425d85f498d31fac3964c678f121c1a632c23d0681318e1b8886098c30dc442f4c5f8db61cb262ec21f0681314e3018862982f0d945c94c1581120fa45e8c913136225aa5e4c2190e9e1c225e2c58b0aa5258e4dd896291e3129c38b400197e6000226dc6d510a50006000884517a1000662989f909b627640718bd907f228041a9834107b200041a789d1046e27b44528c430f9a27a44fa89f100b308643a786d50f3e1c22000c4db13b2038c5ec83f914020f6402c89c50046008400089bd114e045c0d080ed038a247c4dc892c89b723c462989f9069a278407180270046008408b81bd0b9a30542e48ba50c8217e42cf89e513ba19e426d48f193c2038c4788a010d06009c0118021182a17242fc859f13ba30442fb48f198a627e41a689e101c6009c0118021000226f408b819301da248c4788911178a27b460a85c90d42167c5e485f697af156460b4bc5978a0f641a2833f043e2f5a5fcc36717f12f3e1b38bce933326e44cc44db8bee1b0424e857f09b52ce659c88529793009c010849d097e2f2262dc3b70651245e4d188f7811223dc48b4c5397e6314a62cc15d0c7d304e2d98c1298af27b462189e898ab0fb42254c5393c217ec4f080e3182931461ac8862982b009c0118c14989f0f0c44b4c4d82ba0e82625c7b300ed31261e68894988f1e7c41d4c458fae228a621c027004a2ee2620c7b31081303e3db8c0e987f0fe45ec4c3d894e30ee3e68c398d921c5a61bc4a7186b1b2438d4c338d921f3438c4c3187da0cfa617c2370e5d30b617d8256985715e441f4c298d2a309e3fe88b4984b12fc3964c23846e2f02610c5fb10c1307e172809c983b17ec60c4c1b893a1c5a60cc35910c1305e2ad88a2982b17245d2859f13ca304e33c85f09823127426e4c0f8f7201da606c7cd1149302e3ab885c981312fc2fa49279372249a603c75d177d30164538567114924a64dd892898071e2c5cb4c0187b2229a5ffc5d30aca228a5fec7d311452fee1e6835308952fe6187844e97af0d545eb4bf787860e6a5fac7d511492fce01380230b4217225f8c359067d2fbe1d4888297db0ef41cd4beb8f7a01da5f4c74717cf0dd442f4be58cc6228a5f1c7e9116d2f8626285f697bf17ec470885c974b009c0118ba497bb198c4534bdb87e62d225ecc353067d2f5e4e880250042094a5eac68f0bed2f164e289bd114e22942b38bc497a708641944bd1804e008c2e44bcf861e11425e6c7cb0e5d2f2e292863e979313744ee4bc78cbe01da19dc35506752f163ec8088973f17ec5cf4bc3879e01da5e0c35506812efe1b78862977b1a342fb4bbb894a1c5a5dcc6c90de9250e4db8942976f0d7c42f4bb586be21825d9c7a711252ec625685d30ace1c5a5d7c36b11be217a5d6c4bf0e6125f64db897c975716a43328ba9895a174a5d3c35317452e962d185c897470f342284ba186b20d025cfc8dd10b92e761e688929737153403b4b99890a1bd25cbc6c90de52e564648b938c1221825bfc54516fd2e4638587090a9e1ed403b4b8f8e161c242a78492970f15e45c34b8d8ffe15e404e4b8b851a1e1a5c4c0d103fa0cba5c3c2e901392e1636f801c97071494146801c9703151c31e4b7f8a8e22425bec6d910a52dee3f788c111692de606885c696ef101c34b88bc96eb0e6c0dc863896e7057431c4b7187e20e6a5b7c40307352db64228b6b890a17125b4c5510efd2d9e20188bc96cb1b6c4294b63843e0d125b0c5bb0b7200725afc65900ed2d761e38b4c96b71e043c382bf0a8e01da5acc40307312d5e17281fa9207018c0e18903137624ba5aac90f11db018c476890291cf239c0044b538dc214943c24b518dc21b8c00e4b4f8012018c47389b912012d363d787ad00ed2d2e29186910c692d261db839a968f12fc2f64b45896a2d0e28f84749683002404488eb1376243a59fc90f01112cf623484650efd2cee1b08134967316d42db801c966f08c43984b3581f217ca599c2370e61) (ReplayFast.packedGroup 6 0x1954213455d9a1a214a213c621015e02ac03280690c82297c21386610d86235c2ae88db111a22245378a7b14a621bc66a8a5b19f6229404780690f9a3474533852708e2343a6b2c0af015a1e246b2883a9a3b1f2c68e4d7591ba34fc5374d738f9a1c5a6b8c42d065135be3e588a49adb1ce43974b85970a35ae5298d519a92293a696c6fd10a5347e2d48caa99ab199c2d48cd499f70f6467d4d0f898a17b267dc08b00ca0f7c527839b02c233ec06485f099ab21bc68f8619114e04e41ec83831a592e8e05780ab0d85189e469885c8abb230c361442794be019403486410d56109c52d85f90cc2295c2d18b6b14c615745d18d0f0d5619042fc8a570b462dac5318ba31202189a662c6d304321cf43854627811a023c2e284770c4e356c36a88049747168c046808f14f621bc5d188070f4e1b543138c9188ee17125d1c7b111260f341e18a5319aa293a59cc3df1149157631089cb1416023c2ae88510da61b5c36c8c9101fa00722aec08f0aba29aa313c9cb14161c341098b388abb1e9c313877e884f297c32085a9084e29cc3028a570aba2dac5314911894e30e2480c7a714d515762138a7300d2019433086090d56157446285cf011a022c320835910be33840688cfd065a0f0c37e8853081a33e45f848c5815a02ac1b58ba28abb1aac0348065084e29cc3308621117215742018a4e911f005c00d85bc8abb19041bd8ce10c4222d40468067011e03441ac832b065a217c44782130e961ce437e8627051e1e14402442794be16a4355862100ca01a432084270cce19943348a7b0cc222d445c88c507b2100c5298a4f10e624041a3855d0696291c525860714ae33842e280d1090a35441964901949e294c3e58a07013e271c67085c508ee356c533890114c61b24242848708fe213c662871914ae0c6c3038009148e23bc65d89b7074a244420e82c701112406529808d011e350453788050f4e1b54449870d0746107410c89009ad31d344204d078e7a1c1a5d3c9110111243e25385d6884f297c2d48a07013e19042138a7b10de185445188a70ba6175416a8565033e116c044890f1376260c2e2852f0a1d260639b87068abb0d345d38a52884f297c2d4806500d2109c3308347015602a43208d3514a60d345238ce10baa0344071812c884f297c2d486ab0c4202ac05486410ba61754071855d19c2171406884771302181c0968a57090a129c2698a6314ce1b4c45a88b90f963504537881d102e1e244498707084e1cf44808a52930303442ea85d3093a21542e780af0152291c3068d07020a140c52988b511720f6420f84230746224c1978cfd1042099c537890185f6292a2aeca5f0b52174c04f89c70c8229dc435887f1106185430c853302ce0aac2ae845b00c624044dc89810a1d359e0448913136224940754d658fc229aa6b1c74f1495358622d850e9abf1f2c41e4d5d86a6111a69dc9cb141634ea6adc7f314d5337e1a78cdf149523164628c7e970b100c5c24d598032057466b4d538a02295a6a7c77910a52e163108b8514d61f8c45e4b859aa61884046808b00ce019445e839907362e140b08cfb002e353c4294b858c5205745c288529aa722344668621011e01a403288bd0cc2354c03480650cc2282c4e58b610c520e841468a6a9aaf21ac4414d558f161bc26a9c853170a00640ae863f07421dec2944b85811e023450589cb170a2d444024d518432298a6a7c779052135363208d489a9721142ea4d4990da2fba6a3c403116d35163c48d411079350e3a0874d14ce1b245314d418fc629aa69fc78b10fd34f61d48a4e9a7703f46864d39815602a407c8d3786ca04d269ac0ad015623146544b8b8dc62e2a675c49d19d534ce4608d0e97f7345442946218c421a0c5fd4d318ef20e82697c60318c534b61cd8a4e9a571f2c4514d298f121bc2693ca671a4b1f344514d23890a1bda690c0f906ba04d268fc86f0c2a213c451850b0d8e1f2c3bf8a6a9a3b1f345338a6b1a331b6c3bf4bfb8c4219e452f869d1a32190453d866317f5346e06885ca97f7168c4378619114e04e41ec8bfa974f02b40558ba697f702ac5fd8a53114e0f7c5fb8a4e9a33188403480650cf2198268bc6d514d5345600b80190dc9344e2d08caa9a2302bc054808f141601a44e584cf0932140a687ccf314d534365a88a6a970b282c4e586dd170918863108a5b0b42198c32080af01521a6c2e985c5093a11dc2808a57094e12145338a631a171b4c4294d09826a291a683c0ad01560d4c227845107da0e8c1e68a4f14ee21b44414d058746220a67fc2fb04a933d62d086630ba9188652d86630c82023c045806900ca1884330869911861a6c67a8cff1a07038c680c5a10ba933fe05580a919fe291c67b812e99ff33fc1a385a10cc63384068832f03fa34042ea8107068a0d5410f8253149534064498663116621442d080af015201a44e585d3093a0ccc39a8a67094e295c28085070dfe119c24c4cff99c233f6068832a99eb188403480650cc2022c0478699118633d4428888f011e189c046806707860a3c3c28a6a99f7022c03280cd02c133e60458a0b0196040267bc0d119c133d600d80170c421a0c2de4cf3815e02b43f187a1107933c617d881899df19f43604ced8b421712675c7cb0e2d33a62dd815e99cf1f2c45a4ce586c60d02671c36f10bd)) (q (ReplayFast.packedGroup 6 0x222483c9130111018e4858062920b241403148f5920e018a004c8f5001123ce479800891df23bc0044d598082371266bc5bb19ad321e2dd8d5891b323646434e1d8daa38726e1c0411b852f9e3a98be69b730d746dc4c998dbe32625c6c04117190bfe05282fe85fb029417e41c5814607120e1c0a30385081e0128206840b009410240ed806a03b2075c03501d508a601b8228845700dc11544af807212ba259c039096512c601c84b08913009c2444585814e1612023c021008d011601080448b0f029c2c340498042012206cc02301b1392e43488a49c8b0dac62d48d5815a3912462c8d5118934e63018d38970b1cdc5c24cf3918233ca646c02f1919322e0178c8a899f010426744c980821322266c0410999132e02084ca892f00bc24b4051807601422cec0af0b39038601580e0862702b41894311815a0c4218bc0ad062d0c66056831883b702ac0ed404d80760132027c03b009d2e1e0208b86820300f40804493805e124a18ac0ad0629090601f8240893300bc24c4495805e125224dc02f09350876016821c9b27150c6c94ca3805e328a724c75310c5391e10582150521391615683149c87012c09a4e418a4618d271fc5230f0938f62c485009c77131c39a4e398d821aec0ec860c9c6f148c3bf4e35907215bc4204e338a461b6c3fa877e9c63012c2834e2f8a4615f2716c4bf0bf213fa715c6630d7938a62fc85ec9c4f012c09b4e25843e12743984e238ede1c22710c48d08e9387e248870e9c3b1ea43bf85430e0d386e0d9839a9c331e8c3d280769c2f2d344494e15850a0e62486c90d0111384e28b877e9c230acc1484de5894e3792707c6871175383634188b89213018c4d089089c17199c704c5a90ba5381e42486f09c0b21a44404bd197a20222475c8eb0011380e320863492eb26dc4ba4e01931225ce4dd89729bff190444b4dfd83ea0e626fdc7f3117937e63e588bc9bef1aa42234df5982617c42db81609be707f413b4df1851a0e626f7c5b310a537966f287169bdb1d4c42f4deb874622026f4c78b1031379e29084749bcb21242eb4de3861e1d6c6f0c8e30b3620fa6a5cd4b1145377e1ad83b717a5377624887069bb7087c6ecc0e30685375e1d0839902fa2d6a625c3b7088d1f063c4881e8f6b1ed462547bf8f7e01d43e04dd5819a2fea4bcc9b912f1374e11b833c9ba308f41a24dcf80e601c43e14dcd8c6a0afc0be8b7f00ed372e25385d89b9319c44534cdb8dbe336a6e3c84711493716264856b0af220ea6e1c401170d2f1e32e8bc69b83155c2e94dbf887210b419e4dbd837210326ddc32d0652061c0704db987ee03d419f4db795760ea45674b8f971e00bc3854db58d92329a6d9c5a3109d36c62428ada9b5f08343844c1f807e307a6d6c403068936ae3f88405116d36a63ac8ce29b4f0c143f8883e9b4b1fc46d1c409116d368620588b89b3f16cc31c4d9d88161a5c45c4d9b836a17da6ccc6390c7611c42944d978d922c52486c9b91219364e23285289b23299c6c98a7b111a29dc531855d0c4219042d08d9110da293c5358d958fe62d9a6c9ca67111a29dc531855d0c8221a42d08d918b8a121452b887f0f1629bc6b2c7411ac926b64dc89ac9b1f21c45274d8d917e22d25b0c4270caa2d826c5c7891b0f0bec40f4d53815e02a424e84a71aa5311e3648d5496c329dc2ae8b6114ce188405780ab0c82168462386c30c1218145238a57094e361c5378d8b0e2e210c36786d10b8a171c43f84810f2632ea6c5c7cb0f9a22d453d4d878b422dac53180af015a1d2c4208d858f3e29aa623c55d16c2173c05780a91416023c32086ab1192237453d8a6f10d2311c52b8d851a7e298a6c2c7510a12141c24684ce988f2d845338a7b14de1f34434855d0b42129c2eb871d114a038c10f8cb6970b02bc05687e1188d2d866c28a6b0db6109c31080af0152272c03486410caa29dc6c38a7b10d22e1452b86050a0e142425c8b6109312e162ae862114d6109c6c38a7b0caa29dc43485a11b0a1b6c2e78a0b011e19042688d8b0fc229bc69f8b8514c52d864e58a0b10fe1e245b08708970b272c50585c508ee2e126c5c6db0e5a13246c4c5b910a5361e4648d769b0b157432087390e8a298c52b85a116d5353e421887e997f174426f4b858e162d861098b6110a52e0e3bb863e96a30bec211455d94b6223453b8d4f170a29ec434864110fe220c15587890aba29bc21385b30c42272c50586ab11c617c42f68a5301fa03e46a48a47149e2d4426284bf1a16007452b8a6303ba12143ca85c5197e17325a8c5b31396282c6c28a6b16a21dfc5c187809b0b02344e58a0b011e202c5a888529a9f2e1453d8a7710d2157453784270b6602bc05680ab011a023c320887f11061e246a083a3107a202c3e588a507b211345298d49149e353c1cc4d41815e02b43c48a6b0fc220f2699c6c70e2d2e162ae8a6f1a6615745378d411709335e00c80c919ad2e16310855d14de29dc32088b5119e2e126c1c2190e1936063be839e9aff1df41d04d7d8f9a35e65338d738db629aa2aec4270caa157421385b314ee17e452b8d731af2299a6bdc86910fd35e65b28a6a9aef1fcc45a4d73884e16cc5358d0f09b6298a687c6c90f16329a2aec4270b6618844e58a0b0be203f42ae4d0d890a173267dc373088d33566b98a66911b) (ReplayFast.packedGroup 6 0x3e6e2c28f9980c6263a7cbc907167e267c33985a311da3e5624086430b8934862fe8d209f2724cc0e24cbf997e04525a3c5f9168d3e4638b88490ba53e3e1d688829f1b0eac7c5c79311013e2616582d304a93e1e4da87da9f0b0c741c44edf8b663b7a7c1c6d104461c627c0c4650a8612527bfc4a709b13df647e89049db707f476d4f7b8b4617127bcc49f1ed93dde36987669eeb1b2458e4f479e8e070a0f5c1eb04f53dce7b0872c9ee31c24386875109253dbe3ab88629edb16ac2e94f6b85ee1e4c40c4f69814a20727b3c9a90f313d9639c88629ec71e5c4764f61893a3d7e2d085d29eb7010c7ad4a1f8c16287a69bc0f90c0634da7aec36510c5117622e84b09eb73b1426f84790965306e3638c1a9eb3127423a4f57816a0e3a7aace570c793d267a486349ea71e7c3834f518b76214a7a7c3a3198114c630c85310c3d3d3624e8f4b808613727a4c1b30c793d1e48389329e63010c7984f45847e1cd27a1c2390679317e5848c5f16153d0636686cb0a7e2d3a79fc7a7112d3cf624e8f3b89be295279cc7a70e193cde13c87809e6b0eac440829f070d3a4e3ea8e929e670f9c1f28b3e9e632f5c2b284de9e5f1e5c5074f2d870e0e2c18e81449e573aa438c4199833202e40a24f2980860452793c2c904a93c960cf819502293c8e166827a9e43004c4d34f1f8026274a78ec1e1053a09ea48fc91f01d502f62ec85d3017a03aa78dc0b30b5a175278cc023004200040894f1789c2295278ac5ad01721752432c75710c92ffe3378bfe9e2715942e94f118cde311223ec90d08fa2cfa787c6db0e693c362438b549e17035c08b4f09912a224c3de8b5e9e0f121424e84d89e0b121426e4f038e823092780c6c917313bfe06b80d308fb23a423e88ea9dfb255c59f4efb8d9a1b2c4754ef98b4a169c4754ef78daa1c2277ac1f5051d3bce2d986031d553bc63208c909ddf168457c4eed81f23ba2775c5b31dce08f42fb868b1d9d3ba630084bf0be53b9e11e84c71d9d3b9624285c89dc7028405282569dc308ac1284edf8c023aaa76ec2cb05a6094223ec5a508fa171276dc4770e193b663e68acc9daf24045314ed58e1a3b4e36a89f29da31b8c14187809d9f0054008803e9d9b010c12a4ecb816a0512764c949167d3b1e36a87ab0e193b1602184e09d871b4c39b87089b9b22544488dcd0c713b062b98d929d7f1f2c5f24ebd8c863a0a75dc7e10e593ae623b85c89d6f07c43864eb58b4a169c4734eb387be229a758c79b1d5f018c4d54ead94ca28b45aa4eab81f217c22d7c5af109d3aa6112822316813a9e0fe87089d4b0bec20e4ea381f20cfa750c25704aa077c1154e9f85f6207274ec47703fa322274dcb291a4a2c6a74cc74b0e113a5e2bc84c89d2b1b4c39c872c9d270bc440e4e9187ce0f945aa4e8f8e7e217a746c0e3067d3a2e0a08b4e94bf297c00a80110026264a744c60b18c539f673e81429d0f11fc2584e8590e221cc58343d1912222541e88b4c9d07121c2e24e818d922bf273fc6cb0a1d39f64948b3e9cf716a42ea4e7990e221bc55a4e7784fe1e0a73ac6950d2e0052739c56d0aee141a738c28d1bad39be0d981609cdb0d3c02182569cd70b8c17381fa9cd308ec39a4e67851a38643c04e659c321dfa731c09b0ae61e1c509828e9cc31d043964e5f90da2aea72ec5770ae611d272dc577099d39664358afe9caf06cc0af4bed97da2c7a72ac02d00560cb2729c6e310a5394641188290efd393e4368869158539360db81009b8b1b743964c9390a607cc1944051815201425f6c78b1615290e37086e3003928fe07e833e947721ac4368ab4946f1cbc39a84f10ed128ce01e803f068528be039815e9457010401f8734944f1dfc50987c894470cb419582bb0439287e3a288629437149423a4a178ea2218a509c77f05661e1a507c203172d282e46d8c9294132324610401d93ee00724ffc9e3142d27ee4ed8a1293cf27fc50749d393f6282a4e5ca03141126fe4f989be9377277c4dd49b9939e26e24dbc9ef136d26c64f589b0934f274c4d349a193ae26824c9c9e71325270e1f68bec813b272c04e498d939626324c1c9c9130500ee014803a80632704018496f803e25ba46ac2d711a901460148050809b00a4026404f8052013a023c0a1008d011605080448093028402440478066011a022c033008901260198048813b270c04e4015802a0272009c01301390046008809c803b28dc00e4a1794460072509ca1b0039283e51f801c941728ec00e4a09948600724dfca33003926ee50f801c9373283c00e49b7945e00724d8ca2b0039269e509801c9343285c00e4993944e00724c6ca0b0039260e504801c8127024c00e409181220072020c041003900fe01f801c807700ec00e4031806200724b7c9bf0039025604a801c807b00f400e406392de018a004c96f001124d64b789348113268404448ff934223fa483c9b1120d23d64d888f491e726c4479496793622632489c9b7122523be4db88ee927726dc49d4923936e248a48dc9b7123523f64db88fc92a726ec4a9495b9376269a4acc9bb1325255e4dd8982929326ec4a44939937624e248cc9bb123124564dc891492ab26e44b349479372251a49fc9b9127d247e4dc891e863f256418f495392aa0c7a48ac953063d244e4ab831e9217256c18f4089922a))) (q (q (ReplayFast.packedGroup 6 0x31727bfc06f13d615fc2cd89df090a3dfa87dc49d186943e633385d4a1ef164c41b50f597ae161a879c5c1109e02dc0f18914a1e3211443b85c4a1df329c4218880a1db23e402250eb89421372874c8c910c1439e1f18b54a1cb21bc871c667114d438646088b8a1bf168448750dd91a622427f1c7471fc5436e2d0884ea1b316842eb50d78c6a43562bd877ea1a71fe434888bca1a306540cb88a6a19f0ce42fb50bf85b60c5285cc8bd104622e285bc0f918613b5607c85fd182539be172824093e70b9c120496b86b20cb2037c02f001e0034005802d217e269c863896b13de322439b801d216601bc1ec90b713ce39bc50183f91d4a276a037c9f3005e00b44b589ef0da61c343c48c89001e00340058737003a42fc4d3806f0f963b52823c7f314053b56007800d0016206417d90cb13f527ce4b58d0b13dd01be017802d12d627bc369870d19121cec39b806d001e0034037800b13e63b5485b828f13ce1f147378787140622f4731862d0a4d3e7e2cf8735068a12742f480e30bae278a76ac00f013608fc39a83450bd213224f9c9f3005e00b44b589ef0da61c34644873700da01bc1cd8ed507861f1276ac9f30742003c006800b1f3e0a2c4f38e6f1406411c45e4e6fa16600bc016896b13de1b4c3868789217222024f9d0b3005e00b44b589ef0da61c343c4800f001a002c4298e6f117a280c85c89f31f3e22044f34e6f80d6002c3178e6e9da70d740ec844692d700bc0168ed5001e003400590bf134e431c86589db1da6007417d89c9138242cc40c8425083a1f343e787d1032a26fc4838f9f12d6279c1f5886d11014336036806b0806102420583d720920272822c24106893b4e769904513e5432e015802d21930d4c19650c7868e395285cc00f001a002c43490b8a18b19046bd50c390e23032860c1d10d7942fe015802d217b0d541964ed58f123b5285dc2d1058e107285cc9e7216f3e7c4f94f398daa3ce285ac5570b0d42ce015802d203142c63c59031890a40c46535045805e00b482250af805600b4856c3c3065d411e3439046a15727244e0801f0e361c642b28b3f11da121c5dc86f103fe14fc77c85c49aaf19146ab50a98b4619142e350a78e2a174a852c2a10839428e3a1872ea1430a2c1d0509f8ac61c5a84ec2df0f01426e43788a4a13301ac007800d00161a1c344867d1cde02744c98873137e268484bc28b080a0e8284ac8cd1169424e33784a30ba53d064e489c1003e33b437b8f410de942463a38862a11f19e460985f70bf2127478289dea11b27244e0908b914e301448b508991d63fa2843c8d3112942163c5888690cb237c432508387461904441508197ae161283fc0b50285120e241853709b141f601780290b3617e4284496591ea259283dc64d10fd0ece47a8965076541e61db8398a0ef0d1c137507585ba0c4a839c3f9116d41c6007800d0016190432a899320df168c2e3506d8fa619bc454506b91b63362834c04313bd419e211816d0839419646188b4a0c714d429b8ceca0c3417420f905f82de05ac670505d82ea05c4670505b88aa12c25fec66f17f9416633e88b8a0af08cc1fa8342a0ab21ac43f505391da068459f505185161e0259cc87116714136826887ea09f1f84781504d909e1ba42e2504b83b21142824c68716f5411e344809ca08b1e7c38650438fe21fbc04e50418bf63ed281fceb5126e081281ec72f05b20c4281dc6cb0d9a239a81cc27304ee0b6418a503786c61d8a81ac7cd103140ce2fd8862a06321242e4502f8d82215c35e502d8d921bc240ac81504ad40ae397873520531d14264502785aa2d52812c71b01ce3aa2811c78b00394086243847f169d407e0ed86a3035622e280ec7ab0f5201da80dc07300e21f1a80cc3a3065d405e3ab8508a02b12ac2568b40a0270f4c1ea80769737224c44883d307aa2e6a808c3d90735403e3cf8836a01b118c267500b87360ac41d0500982c239bc803c1a70d7940161cd839f05c23842801c2190e1140061d881c108493ffe440887f07620ebc29b8f9a9ffb06b40ed4ffb84321eac3d48329065a061c03b4ebb8db63aea7fac6c90f9a3fd438b4ff986b20cf27fbc0391ff13fd643487cd1146158c7fb8039114a3fd40d186c90f163da440b890d130e1bc42b185350b093fe64768fe89fef1f34364878b102e134c3784ff585a230ca7f9c36918b53fc634a8fef8ffa22f27f6c8d11c193fae36e86df137d3fa62b18fe783462cfa7f2c5ab093e175a7f1c23706c609ca7f0c013002a00f27efc66b18893f763f0872e98eb164c63a4fdb91ba2ed278bc0a701423c5a7ecc7a116413f5e3338aec9fab07641ae81369fa7168c30c4fd19a5620f27e7c30d10793f360ec844a9f9721c44534fc98f9a3da27e3c78b11013f163c5881e9f871e2c40b4fc18b06205a7b3c9091ecd3efe327864d1d213ef6324864b1d213eee179841c922f245c3394fb988d615c42644fb78cbe22527dac8e117693ece2fd8af09f6323847d7c739176d3eb6470860517693eae45187cd16290f464c38584879f0f4432f83ce9f531a143408ece9ed3029c7b44fa7815602bc2ae86c09f4b21c41f28bf497d71eec5f54fa3893a174a7d0c48109b13e7e36a87a7005a00bc3864ba3974602ac05786210d8934860ec8d20879f0f4470b83cf178d3e7601c80350bad) (ReplayFast.packedGroup 6 0x279c72a835313b601bc4f58355134e0bec035824f0dde3b1426e855700de27ac3ca8f7f1392007c87888830c9e3e642c3406b805227bc007800d0016279c72a8353218e0d644e9806f13d60d544d389bf0db601b4035802b005a410c3c4878b13ee1f8463982ed208a277c0218253043e0cbc1eb88530f020e447cf5045805227bc3a0859b107531ce007800d001639b412889bb043e31ca7bfc00f001a002c72a806f13d60d544d3835313b6080c7bf89e70f2e0ebc821c88110861bca7bfc00f001a002c72a8355134e0d4c4ed82f5218e00a44f790af13ae42cc20e89bf07b20f7c50187f3118622da7a0c1af02013c363a18c2e9dff1e243794cd18c0a2172014ce5506aa00a25e8c4cb0bed278e0718344813b2f441f54029801e00340058cd1132601bc4f5802913c616a4007800d0016269c86589db0d92431c4e489c1003e3d044dc8f0d040607fc5d88f63013a30d438c84ab1dfe338485486470c86279c47688e9215e2cfc47389d705aa0b3c43990b3063a0e1a77fc9c91382007c069901505de0b5412a810d0845027603789eb03fe080c4e489c1003e08941238b3f121a027406b8eff0c8623b2786c06f13d6003c006800b134e2ee423f8487172e1e243648b991e8226e401489e30b52432c4ed90c71392270400f8bb11ec63dfc38c90691e1a3b746708b3f0c8e23b27bfc02913c601bc4f58f630b52003c006800b134e1b245d890cb13b627244e0801f044a3aa448680d301ca261c67090a921f2175c2c2864113ce280c38a8e9f19a627da7b1c0e71ec53c3606980d704a609440838f0d1ec719a46804f4186ae3952668ce5506ae00a44f185a100de27ac307800f001a002c4d390cb13b61b2486389b9176233447b187190f963d0407380e5208a410c0ff8b9704a609443c4810705da0bec7868ce113ee193c7bf883d11ae279a822c7cb0fb21f4450189f70cfa42527a0c06f13d6431c86589db001e003400589a70c1e26e47b190690052278c36487190f9633442d08bb11a02198c8228f41038242ac3ec87d1140642544fb506985ea080c1284f418052278c03789eb001e003400589a72196276c86389c91382007c088811501ae034c786842304a20b540ff90149e1b01bc4f589c91382007c17a82ef049e3c347a05045837e068c859841e9ec7334401489e30b4201bc4f5800f001a002c4d386c91762432c4ed90c7044a088c8218d011ec606fc0d181150492108a7b1c2250446410c2d0806f13d627244e0801f167e40544ac80d319c2172404e8111090e091c0e086511ec62e5a821c9c91382007c8884cd18052278c2d0806f13d6003c006800b134e1b245d889c91382007c2eb8c3501ce03941128ea9167e11fc23089570de220ce2998510813b01bc4f585a10b9211fc36489c91382007c089811701ce03940e08ea904a6095410182ef215500be25384851e9500a603789eb001e003400580290b663b544dc89a7005e304c84785f920d100be03789eb001e00340058e55218e432c01485b32086280c33c8ed5005e42bc4f38ff513ee21a44dc89a70d921c444e4806b003e038c19a833701fe33440ed809d13be12145cc8043194e3b1415481130f2a43d406b8f98813b003c006800b0bf241f42cd85ed0d8612ec419809d05d60a2c4df4cd1a08a16cc037800f001a41c43f28cd0a0e301bc007800d013a1f9c6685043805200bc007800d0016269c38884030d1a411445c88bd0f96410c00e90cb13b601bc4f5800f001a002c46189e71b671e2c678402f8052183c2e7800f001a002c86589db1caa431c4eb8357137236cc0178a029b6742cc1ef88711672107c3ec81bf211900be007800d001639544d3802906ae26e403789eb0b6601ac346802f0bf2277c021908f066a03fc45c815f0a1b1aac31c402f8b6601bc4f586c90d1a17b42f8849d066a37e438b4029a166003c006800b134e264c87f89d7223e1e2403789eb2196276c72a90c706ae00a44dc878f0f2e0a9415489f713ce095c212841d021a0f7c8388cd3140500a6007800d0016269c4c990ff1b66275c88f806f13d6432c4ed87111caa431c4e489c1005e00a400f835906ae26e45dc81ff0b4617242e280d701a614fc47688e911ce43ac4dd85f90a1a127428085050b361d82286c06f13d61b244e489c1186a118411282450a1a2cfc1ee841ca1d7010c8754db393ae21cc03789eb0d92447418d8db2a23b44744eb511f80de27ac3648b97141e1bc40ff90b3223b01bc4f5800f001a002c72a83571372432c4ed86c910e601bc4f589c91382007c2d1848708fe213c18e88ef120a191c09d81778382035c0bb50ff8016003c0068993134e44741ec840321fe280c2aa886f2196276c03789eb13922704007800d003e002c85789e7114e229433687d9167e243488f87970f2a23a4891c3b12243192c441511f80de27ac86589db0d92272400f8881141e1bc443f83b10a7623b288ec00b00d61c4482281610016003c0068993215e279c435839b22370e8c88cc64511054116006809701fe411288bc66d114d445607f8344a2270fe433188d11171444607380e52029443e7fa801c864f0e8c193509da13a0902886c60510c9442e16c844ea13b0b9c84e51098b46441e32285c4a1f316a487c510587ee0402881c57f22030bb441d50ff88020ffc04e50fd81c6)) (q (ReplayFast.packedGroup 6 0x141c23b87550e9a17245258a6f1e361f3445188a91086067c7954d63940e02bc056809f138e129c65585d91f22211442485ad0b561f2c3e687d7114e1c6c5378a6b033e1e7c7548d6310754096045808d011e199c52f80ab0cc602bc35e85a10caa29dc43486410cde19c4503809f138e171423b8d530b8e35ec44181710a7a0aac4768b3f0fb21c741688e4a817b02f45314cd186c2292a05ecba310aa456453b80bd1fea1c442e78a07015e02a404f89c7011e19046bd878914d616842e385c519a211dc24287cb14ae457428040bd90aa456453b88691e22456c44d88e514a61b2450380af0156027c4e386bd0cc6229c45183d907c60f843e5890714d624948af8a57094e372c38d80bd204a038c10f833b1495457e38885cf015e02a4047915f201b141c8068508a2bf1c442e786e7015e02a40478069105245742808b3d09314576267846f08d61dfa8acd15b14a61b2405780a911ae29bc6198c3b093a129c6a98a5708ee141c37a81df22b1456e46d88e314ee3fd453751598e221b9c50380af0156027c44688d70d7a29bc3b086630f9a30cc61d824311523e6425683e122af02244a28228a2ab30d42538a5718661d6c5374c4b815a02ac62551538f52123c3bf857908e945461f6914f02f62d228a7c353065545361878838a2970f0c1cc5149896225ec4bf88eb11ee07fc1648250a28f0d04737833ea28b00640705143851a1e1289dc32d0652061c89d5141865244fe1df83c100ed44f636c832d06521c2438581870a9e44ee15f8076a27323dc4da4b578dc61db415e8b571bad44de145839905d21e025fac2c917e92efe3a38bbe821f1074210816b021e070a89ac87f11061e441d688e8a04b3e442e985d90fae21242d585ad204944ce1b78371009944c636c870ca25f15440c58076a25b05e40af512b8fd61a042be512990de18547e988a70ac2066c05a816505aa241c5d38b3f125623bc77d8143224f0c6c4275125a24a197c5e38c0f078a224a73ec61f0c2a066c0b48e7ca24b225444883c7181d447e5a683d51129447611a872e99971e54665511187fa22e287fc7ff07f622da162c8a5180a43441658b3e832321c44418f3511020e1c1c48c05083e107429f88ed058a064459f50cd8b36238c36250cb804e009437b50c78e5e1cb425c823d008139360658e4c9373291c0098015002226e22eec33d068206d408045bd8f0e214c23880c70c5a17742de50b3865a42be0638dba99df230c6774f6d85f22d525cdc4551ed9002e0058b9aa027002c8094fa980163ea27f0c00b1fc12fae0058beaa03b002c80e4e178016385a7fdc00b1ff537360058dcc9e13002c7844ee780163b9a767c00b1d9d3bae0058eea9ccf002c7334e71801639c2049c00b012539960058e648123002c048403d801600f2519c00b146502560058094807f002c01f404180160102515c00b14551ed600587b4978f002c5e34dd78016375a70cc00b1c3136ee0058dba991f002c6474c0f8016303a641c00b1905282e0058a0a9787002c5e148d9801623625afc00b16bd2e460058b9080ef002c03b4b5b80162d6a5a6c00b16992d760058b5c99df02bc0558ceea15721bc33388a2a133150c293508f856e0c52846c17d02bd4226157828ea0fb05fc0b04fe78ab23f9a838d071001626343d78bc7001626345a683d511862252838c00b0f42007401f8041139641c43e587cd1e1e26da838c00b0f121e8400e904313f600fc01e8cf11782269a823c00b007e00f45d0504586560cbc1b7821ca087002c01f803d06a60d021e7c00b079d3e6633883e311513dfe46188909cab211c42580b71146229438b871908aa0794168908899a321a443f8883114622940b882ab0b8a14f448489a90f3241340d1884b016e0df438b87190ac607941688089121531ce5d88a03895627de288846093df166c3a0850293d7175c2b185d493bf25ec59f84b101ce175a4e0cb97141e27024edc2251dba1c624ebc0e70baa065c08843cf91b60f3a4e7c6f3040607fc4e7881f049e045c089816f01ca2d3a4e7c9cf02de044408b80e5049e23bc40c898b0059273e0318905131e23bc2c280e50aae175a4e4c203138307fc5a7406f86b60fb46e9406b86b60d0a015c75719a100a607f833e803f1a9c280400f8db61fdc828400d843e41a2005ce5500160d5c4e7400b805227bc72a90c7001e0034005835306aa276c4d3801f216601ac501802b1186007417d841d137e0f64036c7f3116d01ae72a835313b601ac0df801f215e275c85990c7001e00340058355134e00a44e489c107be21c460288a5083a0b2c47b82fb1f0d01ae72a835313b6007c85789d72166431c007800d00160d544d3841f084a0f7c17d8a03005627da016c55b0b0900ae00f802b005a0cbc72a8353005227bc3f490cd118222da00fc02b005a4064005800d001e279c7bf90c71caa01bc4f58355134e0d4c4ed802913de272400f89bf00d631cc8008f990f161e54377806d11da277c81ec9891f3f010c76290b509b93e664408f9910d2411a036c02913de1b6c72a835506a601bc4f5806d0f121e2c4fb87e10e8240f48224c73801e003400589e71caa0d4c4ed8355134e26fc01489ef05da0bec4fb87e11f321e24639904513753e66007800d00162204434886d140626842019099117931ce007800d0016) (ReplayFast.packedGroup 6 0x22c047827c92433514428808d0116023c511827d81a20314854892083db09f40f64d459ae6351453d88691b02345c5318663015e02b45338ff514de228c4538c450f9629ac7b990558d4220f27d3c35b067d3dce1ec88690d8e281c04f89c70f121dcc6bd88810de21bcc1d18175054e14ec1cc8e91149d36066c0876b14e6351453d80bd14b621440478a6b0db6456a6c0ca6b0ed629cc6a28a7b017a296c4348663015e02a404680690db61b543718a6714c63fd453791690a0214242f5875b048245726a2cf291b0229bc046808b011e19f44668a5f1a8a4152794c08d0116023c7944d819f4e0234045808f0f1629ac6c08f298cfa191452f4d818dc21b8c4c68851011a022c047887f110e21ac43683a314be293c0ae8d810c7936363718a6a9afb0574527476b8ed63e9a688c64510fd23160718f288ed735cc4628a6f0dce45b405780a900d245a43b58a570bfe1d5c688476b8ed645b442b8d7314ce2d8405780ab0bf61b0452d86631a251dae4628a6f015e02b45358d7d0ed623744204d7d815e02b446e883e918b35cc4628a770f16299c6be8db514ad3446688846f0a0535f6302916c918b35cc533880d0dce45b45b0806700d245ac44887c30ed6231453d8d8d0cc63dca462cb6122d622541e18a4f118a294c6be8b38a2db2e8c8b688dd14dd456e37186e1131a132c8ad516d9a2e298c5d1916b9af2234c4648a771fea29ea8b4c4690931459e6be88a314d621c452786e30dc22634428808d0116023c45188a910de0f6452f815d1afe18f28adc0fd0be545260ae863ca04b198c6554d45815e02b46a24fa794d61b545314f738c0a337c6898a569a1317ec5d14cdf94b61a0c7d349218c72297a110c0ad015208dc1b08274817b409452b80bd1ef238ac8ad9164817b337c8a480e3017a299c7b9873d1496342439b8a6f204a295c490822122b7337c05e8a671ee61cdc44d808d0116023c42a86671c56297c3208ba30caa29dc472886911060e8c6c7c35319f924868b38cdf2292038c05e8a671ee61cf45258d090e6e29bc8128a57044324844a180e3140e271c8ad8a4701ca010c47782211d420bec5298bd907b20fb46c788a69243409452b80bd14ce337c7b9873714de457c8a480e30e7a292c6848a07013e45a4490915b148e039c0218ba704430bc41108254a2d3038c50380ab0152027c07280e9148e2e9c09a87d506ba22a41f08a529243452407180bd14ce337c7b9873d1496342450389c711d624848b44d09815602a46845169a04a295c05e8a6719be3dcc39b8a6f22be1cf45259149140e027c8b480e700862e9c3ea82f111520b4412a516981c602ac0548a4701d604d40cf819306ba2d4452951679c5645963208ce0a2bf424c3e9884511453dce05e8a6714c63644715902514ae452407180ab0152168424290930b8a17240688173025e291c08480e7020e138429b8f73108621a44388b9914ee293c0fe90ac9ee7281c04f89c7114e228c1ec82d5068a2f6459f821f046e294c476906914953cae479831e99bf02f45338d73204a295c05e8a672292038c66f8f2b14c6364471580e3140e02ac054809f138e168424285d30b8a172424e849f01a205cc78d812f148e041c27085370e62087c11b8a4b1392094a795c0bd14ce457c53b88691e5638ac45187cb1ee5458e264872c9e57457c53b88692292281c05780ad013e271c320887f11061e241558f2b114e228c0cf87cb05aa20ec53787d30f222cfc82e88ec9e57457c53b88692292190443f87890ba23cac8b0c4770e0d457e4809025017a299c8a4870903fa1c1c23b80e319be295c05580a900d2400c52584930b42172423180d1025e291c0218253043e1cc266fc0ab0152337a8a4d1610b42452405e8a67011a022c0478d4b0cce38ac52f86411b2219542e286d314ee11dc434915ea2c3452405e85a114ce0234045808f0baa43e4715889d14be19046c886550b8a1b4c53b847722bf319c43f5149817a299c8a4873714de1cf4525902514ae281c04f808d0116271c04785a10baa43e42eb89eb0ce238ac52f86410caa171453b848109a621a4441887f055641744768e93167d45661a780430225452605e8d911c563402812c0bd14ce281c05780a9138e13448128a631b2238ac8ac87490e82292c53791490bb217546a5849d109216b42d587d30a0212c423b897b0dea07fc4755149817a299c81291590e92292c05580a901c64524684c347069e34228a4c0e32292291c8adc0a901560d5c09a514981c6299c3a08a6f0e92292c6c88e2b14c6134450380af0152027c4e3806901ce03948af850108ee456c24c85c50ba6172422981732292210c37886f50f1a27228a4ca6714d61b6c503809f138e228c45387cb0fa61cd410f9148a2bf127439385d3108a45766008344a2b7281c04f89c7108a21242d588a30dea1f543e981ff1681456605e90251b2238ac5318a67140e02bc05680a9013e271c2838509093a11dc2e985d9108a21242d685ab01c6228c45387cb07b20b540cf8345046e292c37886f50f1207fc41d88eb14de1f4c59f4e2b815e02ac7155025817a299c05780a90e76141c284849d08ee3cae2d080af0156174c3318d638d7a19042e24cdf868e04d466f8a46817b281c05780a9013e271c81280bd1ac6295c2d08d010ba6127425584ad1aa6)))) (q (q (q (ReplayFast.packedGroup 6 0x16a405780ab0d822e8c67989010cc6174c24e8a6b04fa0234033806d0fe63c3c201823d066608dc77a821d0b7a0cb2804c73d1665240648090089daf0bec2124cf3a0123b5c5338cdf01160234047888d19de297c2d480af01561b043318ba319e6181c6558a5699e7299c36490530dce337c045808d011e22346778a5f0b5202bc05586c10d0640243c48663174609f4054860d0de22e5c2e9847703fa29ac24e8cf30a061d8442983552165414e8048ba30c0a182482950af8f12329a829ca570f123b5c242827d0dee07f41ac832d215e214a804c88d11213dce39a872d04c21da268bc88d112d043e44688970faa228444e85670156223405786630d7a298c46d8a53140e027c1d18f73020617f43038a5b14ae19c468b84850b4224341a585c911f224b4022810f102613827b9c88d14c6281c04f89c7148e0d346b9841d083e0be417d82c5038224e44768f47890e1bc437b86cd0409049624188db14de29ac44687a7015602bc33186bd14a629ec046808b1e8e293c20683df10e2229413e808d0116019c3e587cd0f02299c1478ef51a16005c6e885b3067a04940804f47911a35e268bc66f0ce2281c04f88a10faa107c8308f468907236c5298a7b111a120c5318d1707be293c5358d7987863cfa310c0af0156188435e4d1794f6120c531827d011a022c04788a7115229ac438886f0f961e9c5278a5f0efe1e0432a8525051a3cfc4c683950b7618e435086218cf202f452d448394de120c37388db14a6281c04f862114b6345c1f083e31af2040c3038a5722be16846808485174e17244918f1b01d535e652d88550c1a291c52983df07c60f84503809f138e13442d08d010ba6038c0728d7911461f343e98b3f11ee022477d897f109e12c4003890a9af3294c1ef8a4f07b2210c44f8a53111a0d1410f871914ce08dc5258d3b99e233061e18cc09a2f2154537827d114e22a442287cb0f9a174c2ea8a67093a1cb439a821f046e292c3b4834b05f6181c21182550216291a310c48311b6294c44685fd0bf2291c52b834d0c42229c45488431ae6329a310c27d011a022c04783e107c618843b5cdef14bd18862428a07013e271c43785a3114617242e287d301ae034c3218b3f1df623b43c78ca68907236c52986e7111a02bc055808d0116019c04786bd017a296c33c8a5f10de229c45183d907be1f345278a67090637441a28237043a02bc03283c317ee0cbc0629008890709f42f3885284fb35e468b8a631a761dac241827d14ee223436385f914ae329c3c488911efe188269dc76b090609f453b888d1a762e8c341862191ae18826c0c32d018636ea69dc48310a217b42f8846f14d61b8c6c0476b8cc6120c3888851011e1dac69d8e2b88de132a69dcd3b0bed360607e898c8ed71dac2414d35902210823b5c27d14ee22342fc8e2a8907345c53186c7140e027c4e38a5b0b422ec43b58a571732329c24284a719560aa467685c90e2e1c6c2eb848302e60b4c829476b811e1c444eb8d1714b61684034916904fa29dc4468851015e02a4046808b0a061dac07185d50cc629ac3718d350dc2263452f80c90c7134d62d085d50cc609f453b888d015e02ac87c8a7b11861b024ebc46f099d1dae68b8a630ed629cc388827d14ee02ac05489d7068e0d0419f821f03ee39bc3ad8a6f14d630cc3708a7b131a34d4529834d1ee6291a4ebcd1714c6296c13e8a77111a1b1c04f89c713ae36043c4889707460f345298cb720c21074152915519da1bd429f890500c624ec4d5879b1ae60bec38c81df040945566c0827d14ee22343c48897079a294c1d18a5b0786293c65b841d054a418444886c70b422144046808b00ca023c8aa80b1063a057c427887110e629ec52f8345116218e28aacd1714c611fc243827d14ee22343c488970786293c4488a5b0b421b1c503809f138e2414477831b109e21c44618a7a9ee7036c0964d8d854a10726c0cd1714c61c4436386f1172e0d1468b8a6314d61b8c370898d016207f423f84870ed6296c13e8a77111a281c04f89c707b23604525876113921e848308891112e10b45294d81815a02a41aa826e93af1b1c68b8a630b422ec4388808d043e07dc38c82410eb60974130915514de0cfc53d8a6b0fa20f641fc86e114a6263419690610b42281c04f89c701a233842e4853b01b60ca452383a313ae3db420e4d738f12204444b83a3083935161a28261067d2e0e3d08cc68c4329bc8b38a7a84fb345c13e855d1a8a168403485cf084e18843208851015e02a40478a6322d217142428d8d14ae29ac37084cf131a14043558d7310d221b453d8a4f116a05745c14d7384fa15746a286410b42299c53180690b8a45a42e380d11b1a019c441887f07461bbc1978d730439351638886d31b2124860ae839e84fb345c53586e10dc6263453186db14ce09f44908d4510ea214405780ad011a022c0338065011e01a48b48f73043a0cbc1d18d5714be18d46c087710eee293c1eb886d0872220441e878b14dd3dce13e8d4510ea0234045806700ca023c1b38d7303fa0cbc1d183d71b02355c52f4d8190a22dca6b9c6c7015e02b40548c030de62e6453787891ae5248653186db14ce1b84371898d0d8e02bc05680a9124209f419681fd18061bcc37a8a6f0f1211dc5cc8d7394ae1d6c2818ceb107509f66a28851011a) (ReplayFast.packedGroup 6 0x2f92084c10f0b42291c2e7806d14ee09f404f89c70b8e1714441887f01ae11dc29e82ab0f121e2c0318a6312ee1c3438381fd0432292c3768a7b08b2134408484a714ce1ce4539860d0179042602185d709be042440a445994c6295c244873b08b2115466a46ed91a223245298a7306920bec73682570912041c22a85d6884f043c2d08a4700da29dc04f89c710d6109c53d88cd11a223245378a5314e634fc1a68a630b8e034c06b85c51aae21fc6a48f630a7a0aac3c4806311ea45cc4bb892b0912050c22b861c884f183c213806d14ee043c52385cf015e02ac045808f11361a6435e86ed11c2238c3068a6f09a2199c43585a1140e027c4e390a90b8a355c43f86151146035c5cd852f05561f4c3ea87cd11da277a376c10f0cce01b453b886b0b421bb45318a07013e271c44646ed80da29dc08780ab0c1e109c05785cf011e022c44d86990d7a199c43585a104fa1bb430688e50e9a29ac2e2879f22c11bb608785cf04fa023c30288dd14de349453388a30f963a54429846d0991043e0368a77015e02ac046808b011e296c2ae810f14e617ec68486bd11922374331867914f629bc52f86450dda298c4348c510e72349a633c47718cd1bb60368a771a12232453d88691ae9043e523810f0dda298a3b5c78b1a211bb652d806d14ee281c04f808d0116271c04791710dda1dac33186830cf229ec52f86450b4622362e385c5114611fc894476ba2e21bb42ae8a5b00da29dc05780ab011a022c04786bd0bf2295c242876b14f622343c587950f2e29bc4718a5319762e64686910914bd34360368a7714b602ac2ae80af0d7a17e452b84850f2a1e5c65d8a6b0f16281c04f89c70b6618e431a81390a4a354468685c90c9e21f442685a50b4e241447781dd03c226341c68d7c9aa301b453b809f138e035c0318909131e24f487a8ec5040a07740f1898d109e05742e08d509977212436586cd19761722446c485194e40c4440887f0dee1b2c366864d054e32ea3b5c06d14ee23344688a6f14a61e2c8588ca7110221fc36586cd075e193465d46ed8aba296c0368a77015e02ac046808b011e210c435886914be29ec33c88cd0d7a29bc2fc878b194e295a087ca5b00da29dc13e808d0116023c3b58a470aba296c0368a77140e02bc055809f011a022c4e3808f021e17e435e86630d0619e453d8a5f0c8a168c2e380d70b8a355c43f8fd30c2a228c453852f204d043e0878a568907018c4d1410f948e043c446808b011a023c3768a5b090601b453b91738b46191413e85c70b8a355c43f8477090211e4155870d197607f410c8a4b0086094c0f381e5109d45c62ae8a5b00da29dc50380af0156027c046808b138e023c5d186c119be17e4331867914f6295c52f88690c8a168c2e380d70b8a355c43f8fd30c2a228c4538481204f0aac0cd8561204d043e1d1806d14ee0234045808f1aae297c0878a5a8ddb296c0368a7704fa0234045808f0dda0e8c6c2876b90d61daa6c2c78900da220453b46ed8f12157452d806d14ee02bc055808d0116023c37686c119be45c2376c6ed1b0a29ba376c7890aba296c0368a77015e02ac046808b011e1bb452b85f90d7a1a0c8b8c67914f6297c7cbc8691a211bb652387890dda3e5c52d516f90d2228a7cbca47111a09f40328f9722db456c429516b90da0ea4440515b8b6e4556070832e9f2f01b453b8a07013e271c0fe82191496010c73682f105f60bdc52988d114f621a46bd88a3114e193c32687d31e4a2d52446ca47068e0d3c5e98a4a8ddb296c055855d015e198c35e85f914ae01b453b8a07013e271c09286ed14f62344529834d111a19dc4d188f705e6400440f88190b060b540318d17875e1072446c1a1032e044408a80d10086292c10c832e8ddb296c0368a77011a022c0478d7b0c8a120e52f810f8b66043a092c5590ace205a087c27d10a501b605780ab011a022c047888d00da234c46b88db118629cc537848314a629ec33186bd021e296c2fe85f9148e295c3768a63024a297c335866d1a2e3cfc5354d17869a281c04f89c707460f0c52783df1f4a107c7cb841c8ddb01b446b8a6f11a629cc46d8a53118629ec055888d015e120c33186bd021e296c2fe8a470bf2295c1a68a07013e271c3768d1707460f0c527887107be3e94602841f083a065c7cbc1c105f23e5a376c4850f12222c8aa410f80da234c53988c311ae120c045808d011e29ec3338a5f024a29bc46d8a530dda345c0878b390786293a376c06d0156223405788d314e6230c46b84830cc61af4045808d011e29ec3338a5f024a298c3c4888b22b6181c376916784fa019419589cf90a616ec07046ed80da234c53988db14a602ac44680af1186235c24186630d7a29ec045808d011e199c52f812514c61e24445915b0c0e291c1a686ed172e299c537827d06aa292c67882fb0f96094410f8a368ddb01b44698a7311b6294c055888d015e230c46b84830cc61af45378a7b01160234047866714be049453187891116456c3038a47069a13442d08a07013e271c0fe915d0b92171c243847f0dda273c1aa8a4aa2bb0344197515b94ae12148aad03117121bda829c5250c6933ce0fe8cef81a20cc2036c0af01562234360806d112a29ec33183cd0786294c527890190e23aca2dec28f0f0d01b666f808b011a023c4468cef14be)) (q (ReplayFast.packedGroup 6 0x2bc05585d501c601a43608641117230fc0a4c4031ad501a60328a7b00da29dc046808b011e19f47948a5f10d63f4c6ab8139074630fc5b78d6a80cb019c5d1810f0b42291c2e7806d14ee281c05780ad0156027c4e3886900ca29bc03486c10cc6229c45187cb05aa20f441f8789029218343a08d430eb61d345338a4b14c6213c5ff86f31e5e21fc68e85d503fe3efc04480e5121505260878a470c0a1d2c3ac873f14ae298c525802f14cd01a60338ba3021e173c5b0860d00ca29bc2d0806d14ee19044348a07015e02b404f89c70b8e17146bd80690f12299c420883d1a861f2c72a884e80cb01b453b8869021e019c5d185a1148e173c05780ab013e271c032860d17fe34740a48a531afa109c33186c10c8201a46bd888314ce1e441d888ed1029109e68e84d104fa281c04f88a7114617542e983df07c21f2c3e680e5093a2e9c0448a670e5a25f439d84b114c6001c365890b109d0526523810f0b4201b453b80651a3a21a45ff80671746173c30684d1015e02ac0a486630d8219040348d7b1106299c3c882ab20ba1f346844149815a02ac45383d906a6113a034c71104fa19046c88d7b0b8a1cec6334065821e019c05780ab16c21b0444d85cf011e022c34c827d00ca214c2dd85b919f203844c6806912d504260fa83a080d307bc5d04067829229cc46e8a6f00ce299c0368a77119229ec213808b011a023c084864514be19041ac8b7300d23f1c531406980da29dc39c88630c0a01a4440406780da29dc0a48a73119229ec4708a5311ba29bc045808d011e04243228a5f021e173c38887cd1fea20245318b3314960bec1ac806710312dce1d1916680cf09f403380650f1229ac3c0916710a60f5c1c88cf9067d2cce08780ad01520d8c3a98e4904ea181410f8a5713bf129c38e4149948e05241a68d0d14a5206e47b8191934619d20a4c10f00da29dc42a84270116023404781090c8a297c326864f0c8216842e780af0156027c4e38d0d14a606444258b7313d62ffc37680e314f6233433e8a6f0d7a35f43068063120a25dc599881b083a0f640a48a6a903727ac07186ed10fa206c4ef85590ba52cce268884b04fa0bec5258f1311021e2c7c58a631aa212743aa8b329e27104c20d8f129f1709f43c58a6314d61c5c3aa8a670fe630ba789c41f0752293c6c2c3551aeb100c19f4b73821e01b453b8a471a1a294c42a84270116023404781090c8a297c326864f0c8216842e780af0156027c4e38b73119a19f453786bd0c1a13446be88ed11f635d407381bf0baa04540d18b51009135f61d78f8a9aeb022c046808f14be19f40368a77140e027c4c48b3f0b0a0bcc6ba881c96672ccc5334d758f960b5445e8d65883a34f62018d3c96e7043c0368a77148e34345298855084e022c046808f0212191452f86410b42173c13e8a07013e29ec47280bd1a3a1a843068d65185a205459f8e4b14ce0b2c3e58741083a431c1d485bb16e6293a6b2c855021e173c53d80bd0c1a134452385a100da29dc68e8d0d11ca294c0c88427021219343278a07015e02b404f89c712e623b41d788811b0a0a943cb841d14c629ac1f0874d170a2e9c41d8a670f96354642585a1140e271c38b87190956079424488ef016e1722686c855084e01b453b81090c9a193c08785a1148e173c503809f138e238c4688a6f14f602f45ff860d09a234343ea8d1d167e243447689870f2642044408d278546207a68ec0e70ce21752686c06d14ee228c3388d090f26220415188189a13281c04f89c700c623b44c78b3f21022fd440e4cd586b6374a0c8c10f084e16840c889eb01c62ffc53d88cd14de1bb44ef85d30ab23a7c5258bc1043e08dc38e8a6693bf12b42ab8a671d3e308c52546ed8ace3c4a0c8c10f00da29dc20785a1084e213c42a808b011a023c084864514be193432786410b9e09f404f89c70dda29ec47280bd0d4218346a18191149e277c1d788ed185a392c45387cb0ce2205453390c7197716ec5b94c2d940e027c1f083e3167d277e42a810f0b9e02f43068d4300da29dc52384270212193432785a104fa281c05780ad013e271c4408d8510761f2c7258f9907c22e9c59f88ed0f2e298c5359003170a1c1c5258a6708ee3e0c36785c901a623ba0c8ca07013e271c1d483df03211bb60368a77081e109c045808d011e04243228a5f04fa019c03288cd14de1bb452783d7075222043c58a6310a616ec2dc80e1131a2236109832e8ddb043c2e7810901160234047806d14ee191452f8427080629ac13e88530b7616e467c898d068a0a346fe83a1074618cc6c28784884f022c046808f00da29dc084864514be19343278641021e16842e780af0156027c4e3884310d221b443b8a7b149e29ac466867d11a2232453786bd14a618342688403117a1f2c3f98a671762206440b82f91f350426087806d14ee0234045808f084e297c084884310d221b453d8a4f14d619f420181498b9e09f445e87cb0fe6299c38c821f068a33e44294109884e043c2d08a470b9e01b453b809f138e042453788dd11c623345398a5314f602f430685c701a6035c2e2888310fe352429e82ab11ea23b449581490dda20546b28a66902b281c04f8f11167e0f843ec8e4a8ddb039c33890d107c6069222cc043069230b2034c27d00d21e245358707092616e429286351a3a) (ReplayFast.packedGroup 6 0xed25c2ccef0b9929ee146878094ef16cc5de4a738f9602aa537c22f067929ae1ac885e94cf107c21282c905f9298e06b8221108a171a52dc01703de36ea52bc01b0931294e36681df0de5293e89c87de94970fe464b46218fb2392c16880aa8abb07f4379427d9c0e171205ec2a305f902be1ab8328815b087419440ab8d921c62054c3650201027e0f7821c811f1e3c474408d88d6132a045c16f083d01b62d48667195501a6325864911d9019600b815e8013002403280af01560234045808f0b42168c52d855d14be17f433c86bc8013002453d8065015217f452d806d14ee21a40348a5317fe09f405e86410c9e02b4537835d1496027c3104a07914e271e0cf85d4813f271c04f88ed140e3a447d288a70ce22cfa525cf8d0c43293c1f68c4a815b01b453b806914a6019405486090c0e295c0048a7b0bfa296c43480af015a02ac4718e390cc6229c65583d914ce11346a08dea817b002453d8065015217f452d806914a601b453b80bd0cde19c43108a6f11c621a405780ad015635ec4418789074620f4226898d8f9620561ec8e4a8c43002453d80650bfa296c13e806914a601b453b8869140e02b404f89c71af6220c15583a320ba23a44868fa5149e0fb476940bd80da29dc03280a90bfa296c0048a7b04fa21a4503809f138e02f45378bfd1af6220c45188a70baa0aac82e87d5033e2d5205ec00914f601a4529806d14ee238c43480ad0156220c65688a6815301a4529800914f601940548ba311c229cc05e8d2114b509f60368a77001229ec434864d10fe01b453b864d00d2294c03287910a7a29bc4718ba30bfa33b452d406980da29dc0048a7b10d2019431085fd0c0e296c52b85a104422ccc03442218762193c441406980ca18842fe8a5b0b42002453d806d14ee09f4539886917fe01a40818a07013e271c4c68a6311ea23b44868933185a20540e18e4b14ce1f541658a6f08460d2c52587430441298e1d78869140e027c5ff8881121a1e5c3c983e114c629ac5378e4b170a1f64533498d931a0194310860714ae17f452d800914f609f4539806900da29dc4348103013e271c47c892d130e23a40e183af16c20d2c525804519a2299c6e9822107b21d0c53782f91a69334643484a71102137c3c990f496c30ebc44082a508492cce32684810b8926361ab80648c43002453d827d14e601b453b8065011a022c04780bd0aba188452f86450b460d5c05580a916f204da13ec00914f6019413e80af015602a4045808f16c2182435e8371026e036c59983d907be293c69c833d0d32214c31785b9074207d44c64069801229ec1f1806d14ee21a45998a7300d2229a599c0ab00ca18240368a77001229ec5b080af0d7a25ae331810f90d2229a034c00914f60194046808b011e19c43368a5b0aba297c2fe862080130194081806d14ee09f403488cd11a229bc5298b330b42043c32786450c9a3ca40048a6712d634042eb89eb093a33440d181971a12356c2108d3d1179334644d8d0d0cea356c4cc88bd07b234d24b5c00914ce01a40368a7700ca2ccc4648a73119a29bc055810f0c8202bc79486bd0c0e295c322864d0c9e16844688a531136040c13e809f138e25ac3e586ed117a0f646688d0d1a6a266433a85d3093a1cb46a188f51266070c69e84209a870ebc3c990ef083a298c1a5873d149534d60368a77013e271c49688e903860ebc2104d0d940e027c4e38cf985e63db2668c3d90326100c527886d075234d4440496b8012299c034806d14ee019459988cd14de02ac0878641015e3ca435e860714ae1914326864f0b422344529889b020609f404f89c7032223a448288f5133223f4499896b0ba612742518cd1033e064c67c8d0985f6292c11b8d5b0e6933e640c887d084133460368a77140e027c0e1890d05e6356c40c88bd10fa0f64210496b8342174433a858109be3a7c02241918f260be440c400980d201b453b80651666232453988cd14de02ac0878641015e3ca435e860714ae19142d088d114a6226c50389c7094e32ac2eb81a119a21c5c4b586d10d9e172426c80b30ab200240c8496b894e16842eb80e31a1e25ac5314cd1940e027c37687d1103525ae23b896b14960bec1a58cd119bf0d5c19f4cd187b235924b5c3611aea09f4527886d07522204097c7891b05043e0328b330b4233b423b810f025e25ac533412f8b4202ac05485c701a204bc09b8d5b01c60cdc53585d7093a3c3a087c065166633b403485a111a2294c0368a770d4229ac6a4810f149e36545334b7381b2070c0cb8f1a9667296c2fe8b32821f019423b810f12d62cce05780ab14b6157434186bc92d702ac0548d5319c2175c06880e3025d043e03488cd14de2344529806500da29dc50380ab0152027c4e385fd0c0e296c52b84a7090211e42e985d70b8e038c0d080b301a204b40878bb10e363aa4668410f940e027c4e388430da2220c6be88e720ba23a2034c06500da29dc5d18cdf0c0e168452b806914d625ac5338cab0cc6043a523c7070e1a099c3b3496b80da29dc13e808d0116023c3f988b50cc619f452f886b084f185443f850b0f121dfa034c06d14ee02bc05586411e521b02033c73910bd01960368a7700ce019453d80690cc602bc05586c10c82043a0a4d04d0911043e45c83f9029101a60328a7b00ce043c2d0806d14ee))) (q (q (ReplayFast.packedGroup 6 0x1fe445e527386aa459a938d27103120382938c0e124db01cc0c0926ca4df0f5c0398183031649b62ce86bca4d71b7c36e803ca4d336ec070926780e20872932c34f0086094a931c72f047e31da930c2b50625497e3a48732a4bb15ac264525b84260cb292cc23f08120cf292bc7fd0ffe45c292ac21b22761c3273ace750b6a17da929c05102661adc09651b38cfe46ca928c7e7060a20ea927c7830efe07e41474fa1a0c63e82926c0df0655492e11b8340a493181c69a80f91d4636e46358c1ea48f191430e524587960f2403b52438c7218d40aa851d00ed490642887871426395291fc5b90b7626da630cc6118c6182c3b1523d878a385291dc8c31c1948e61aa913aa46f2a341a68ace9ffb1b147fe86baa46b1774117803ea4670ac414952318812469a917c38f07160c6c18e83ad07562d3a916caf30f9a2bba915c20b065148a644a8891244f1edc8094e978e5e3a5c398522591c221827decd8d11da0b12034c8731f4a01a47de92238fa619ac4514fbd87ce3db44398fbd121a44d2034cfa51eda21cc4538c050cda243459f8069226948863258b54a43f0134280521d883a0bcc17d8811045209ec38c884b070d486e2048012a4330a24009521783ea0a4c04d8e6b242b1cd4397873b0991484e3ff88b6a42308f41178766a41f2fac44b520d83de0d12418c8310d7d482e1ff8012a4130eec1dc8076a40f24cc0e152058e7631da901c89724030f1c1e28076a24b235c8924fef8d0e3fba8ffc3ed067947f654e834b158d47ee253866715b526ce4528c05136536361558d8ca14b0a9c85251f98fca1f9c00851f7a3ee1b8437189a6a3ef1dfc3c282e30fca3c825abc851168d00260048b56a25f00248975133801244ca89dc009227545060049140a23f002488f51258012449289ec00922790f3e00483ce8017002400550138012404a7d4c0091f513f860048fe097d700245f5501d8012407270bc0091c2d3fee0048ffa9b9b00246e64f0980123c22773c0091dcd3bae0048eea9ccf00247334e71801239c2732c0091cc9004e00480128023002400840158012005273ac0091ce91ed600487b49b8700246e14bc780122f1a6ebc0091bad38660048e18991f00246474c0f8012303a641c0091905282e0048a0a978700245e148d9801223625afc00916bd2e360048b8c972300245c8404d80120132027c009009d2e1e0048b8680ef002403b4b5b80122d6a5a6c00916992d760048b5ca3eb0aac1d9507d873e0e640d8907ca3e71d043f591f1897a1cca8f7cb0521ca2cc28f6c0091aa6004400a801300821cca8f5c17d02c147a64668e0ca3cf1b5c36c89d2a3cb0024809889323c70af41974f1f8012005478f51e1916e3fa41a251df80120864801870b0a9e44ea89fc009227d477615f82bd0661476e06f8369065547660048b4d0f013c8600480151e41405600483410e62405439751d784320cb28eac57523a716cc31f8a770c6a47460bf91749c3706e470d51cf802e2e841ac80c3144547368e585bb0b72279c43489caa3974724598886b160d4726434886f1609471e5948869165547160048011002a41c28e1c7850efe0b8c14751c18012004c0088015134146fe3bf87830dc646f6170828ea377002432c865b2026385a8dcc009223e22428dbc57108d6149a8dac01b0a420a428d9c0090a3a01dc32b814f0c712eb63a48baca36303f41a251af841a39aa8d6c097013646ae26491a9803204028d3c7ff117945d60d79174a257131c2c9912aa34b06040ed5199837246628d1c7370e5d468624284d8a33f1cec397519d82aa0e7a8cdc2db107546660d88638a29b238c8a651978fa23e328cac3af05f210728c9c1d90d8541fe30e8615033a41fa8c8c7ef1169463e3ad8840a31b06d40674269801209a4026512d835e0324896518b855a0c428c4c0090d4e075c70c883ca30f08cc64b5185817e050a8c1c23104e546062fd85eca2ff08fc39750178ce2229c0cf85da90cb00243ab859b0c0a219435d837706ea013480b917d8a0e118c645517b8a8a14a28bcc63f0c6a05fc0af5177957a1e2c55b51758192057a8b9c0091172405445a5171801200447f0516784660cf28a9c363074207d41205129881244a28a1c69522731fe445a51298ff622da858c2e9100942263fc8b22a0af002400980150022279a813c5050a0e152424c5015836a2e1a7f5c04b04ed3fa61738d529fcf03fc2f84d538012354a7efc0090d2e39d400980111f7f00fc01e83449f171b847c54803801205ec03b48019002026c40149c9804a27227c6c03920293cd64368f349d5300dc7544f8b8a26454a756c9ed1d593db64368f8c9cc715ec7314f41814e3f9a794c86f1fbd3c4e01c8fe89cd31b7c7344ef58dc6450a767c7f31e1d0a7e1ad905683d70a7c0f54e5585be3bd2046c5710119381e0f890889b2b1b6c7f54d918ff22c526bac0090026004400a89b69ad700240098011002a27ea63bcc771ab535960648f409ab700240088015002628aa60fc009183d354e0098ece877b0ef444a4d5186a60fe419e4d4387b222926a0c017042636ea69ec0430692095a69cc403067934d607c8357068134366dd8d81002e451a684c8ed1fcd33be1b6832c99a30d541944c4b8746221a616c36706512f3615382a304a12ef610f8bcc974707c410e496592ca) (ReplayFast.packedGroup 6 0xd4c511537181fa1304020536389ce4d8a9b2c36310c1415634f9054a6c7118c264530181920402218c36d065510be2178ca326c610c47aa9301265a19ec9b2536f802200729b4c03d228d4d8e7aa842f08624d8c97b8ca307b24c8465d86350b7226fa9b1cca3265a4db49b24431885e328c7aa935f0c7a05749b18092885f3d542188ca3265a4da4206842f145e4dac983442fa6b2328c31e85b90b76125c01e803f09ee10bc1a0536999464db45179368a6db1a4431a936b8b7216ec04a5369a6464d92517c015002228bc24c5365802a4c7e00889be8863328c7aa935f086218d49b2931f26cf2c944388abaa6cb22c444844319eaa4d92217c431085d4bee06292faa6cb4d7c2049361194618d498fc663263d4d8e2348852a6c3397c591535f8b7216ec049442f885e1b129aecbed11014d6e7fa8b26a6b313cc2a4849aa6af01cc03a83d6a6ab139c2318496a64b083c1604c9390b2324a919c2fb15953d56919801b1eaa4c9436c870326924d4c009815b037218ec6c9851d051a124c3c0873b0e9a20229a9c2e526a30a1c0fd5349880a101c00953259eaa48cc00d84771946125c273934926494d2e5f68b22a69306e4905534390a2225c1c9863ca64b3bd431d863502b60e5c4288013183e0ba49a481faa6373fd458f52f7a6064c6a7aac01b002e4bdc42886fb0932328c0398f550c694bde919934309e613dc9a58703264a364c9a692f700254d3e727887115814d3617482e10f014d2e919934309ce11dc651932d264a004c174877f269339a498c531f87b24c7a98dd31b16614d1e471883ca68b45ac56b53438036125c24986d90e06150c992d325265b06e40d8863aa64b004c60f82e103f5486e205921aa5f705ec0af5233a5f6026c04c801b08ee4c9436c8703265a145429185690ae6124c27b84fb2466103435d84350d7948ce35d86bd11a2214c2cf9233234b0ca41978357234948ce919818303f6076c19c8333268304cc99fc0d10b914cf62d08af2a67716cc2f653398b924cde2d08af0a65b4bec33d932ca66b2f0c44b5333a48a4cc61a98328a65f168455953298036124c9089328a65b026400d8017264e18ea31bc01b002e16cc31b815f00e6124c995c4f709ce17b2994c1fb00ea0a4a993c15f00e605e424984f709e61af2992d2fb0132328c00b801b093201cc0af867b0c754c8e348863aa643198c98fc8a716494c7659288a7263721a4591531983fa365c37a8b0aa5fb233435d52fb8cf64bec97e801b0e9a124c2a180730e06005c31d8393262d4bf633d801b25f6328c24c8549092e13dc97e88230d754c5e194832f06ae038298ac36f24554c3e58f8fab16494bfe1b78328a5f74bec98787510cf64bfa989c4a715c14c4658b84a715c54c3e97d84030036126465184970a92139c3a2867b261d365e6cb8b0aa60721a459252fb8cf64c0c20192ff09ee139c279873b25f64c3e77a88010af94bfe98787030db2100c00d849325fe150c77a863b10020e5c39281faa61f1b646f752fb8d761af421a92faa61b198c1ec810f16494c2e36f8852a60719ec9815309845e07ea981c4030036125c24c84f70a924c0c35d86bd086a2392983c67b0c694c16194832f06da0382981d3010a2a480a980c63b0726225a97fc7030db2006c24985430a9218ec2be8397099a1c9c0fd52fd8932125c2a484e70af94bee28a801b09321d4490188e4a5f30f1c03b52f78cfe06ac35e52f58a92124a979c34706814bc60aa8187073d443e88789b0a5df01dc28e8e64a5db1e043d18e19233b44fc8ce52eb836a06bc1d052e99636191457e52e791c6464a829c5b920a53ede10c83670661282e46d8fb714154a7e009929ea5cb1e2c37952e387ea113a3dcc3d30f72224a970c7e50fce45c296fcced0b8a168c57552dd80ee491492651838416460a63dc59b18f54b6e3a791de984b1b6c3f98c24a5b31b4c39e820d171d319e40b8c6709b14b5e10a8330a5ab25b41f552d38e6a1ccc3698768a5a31b4c39e872e9d1704ec74552cf86963a9292fc4bf24bd4b3634b86951aa548163699204a597018c4d5879ca593102c34488bca58f06cc1d08e1b05620a42958c23f068a4ac42f58e68a58b00fc1a252c392a2299a960c23306894afe204840b00294af61198342a56f0d8495b52bb8d0e419273ac015098239d295cc40b01f60d128f8c7fd23e14ade20580f50685428e3f490a2a56b131402052b3802a26fa958d115068a46c492b926b255a00f288ac40b222949f62638dc307fe100493e52a1a53a4a82804c6d320114abe07f83f706894a5626383f707ea4a52956c4c50e694aae1ad924aa5530fb41cd52a7846e0d6c3a192a5a02a3352951c2db107942be857883ca54306e42bd82e9253f004400a89caa53b15ec0dc82e900254a6e85282f504ad3c2e0e08f0aa53303f42db85f6a52f0fdc60f835307ea45c41a0529580264a12949c7f70fea45c2948c83f106e0ae4188528f92762412946c69701fe102c04b8dd10e5639d42fb85b701214a2e3f488cf11754a2629291c2a50f0d546e95285898a131c0088040a50708f436f80130ffa38ea940c18303b549fe00a8011002627fa93ed1ed1ab61c7c42885f69c1f08fc6a987fd1c1d49ee11f8ee70bed49e6229850ea16b137485a84e0a4ef1e2477b431584ea09cc15a8314a4eb)) (q (ReplayFast.packedGroup 6 0x201439d8725092607ec03a9216a8471a4c21790b894670d6c5195421894e3e42a0fc2950e061bec217867d283a16ec45e9409264e18ec2ba8fe922e20d12a0ed3850529506e11c8344a81339ac9af4a2fa7064e4c9dd8012852b322c51785bb0932125c9ac8ca300e613dc9f48294a51f4a3c10252338b9205cc2e25007a4662a8214aca2f1946322c2dd849900e6057c31d9355052a10bc33d90070ec24f5e1aa93eaa00f16cc2dd88511f023fa46af4f819ab639a45154a2f991628bc7a48f8109ee13cc33f90070c7128be5178c8b052a10bc65194090c6a18f43b0867b0cf24f7a72bc0c3007928be6458295085e4f5c33d8d930c7a12645178e5700e61d848ba92c09caf395c24c53e98cfe4fa2a0cc3670659505e9fa863aa82b057c90c857b0c754eee3bf82e30f09443e008910e9eeb2c4c7ba93baa21f415c6ba8013221e4a7aa09c22d03f5504610481faa81f025c40493e4a81b025c404540b82b20242a04c6db1c66322c24c8ca300ea1e147a4921923854f7e9ef940784660cf41a28361260150165928d7b1645395e0398e56a8070854194540191ca1b040d381daa7ff3fd456853fd8656099c1974fd1a712228a72bd1751fa110de196832f26ae10e421b86c4852b0a5472b88511916126424b8ca300ea1dfc3c28e5123861f949f99218a7f7074486653f98dc648643c04e579916395a9fbc6e305061e129f2c14f02b24f9403b53f5835e05641a281f50121395e14a842f1cad4fce33f93daa7e317cc9f7c85301fa1b8c01e53ed8c6a4f9c31e4e578932328c03980750c6a18f40d98e5722ea47e43c18e5506894f967688090a79f4bec197449595ee2c6c6558ae6852b10bc9e782950b76322c24c849726b2328c27b8cc70929357e1a2833d06ae393224ac07327d2198c592867f0cf64d9c24a88a311c643349f28d5ea7d70cfc19e803d047245c29f4c63b200e057a14ac2951916331a9f3c1b325f54f6612e83429fa3214c3908344852b4f3c9ec829509e6322c33f867b164a364c24c863d00e6198c9b393cb092a238c1838fd0a7cb1104183931da2e20cfa24ad3d126390a569e793d9191610bc24a807300ea0a529f1c7ed060e4d1a14ac67b1b2619fc331936727c61d9431e8e572796005c1828233052a0bac3e588a316494f8e31e917527964f8611f8344a7bf00447f08d5306894f769e888a6a7b713dc27986baa7b3322c9ebcca30c694f5655b83df15954f4e56083df15a94f4655d83df159d4f3e217867d21714f36183883ca79700440af53c986d60caa9e3c67b0af94f1600989bea78733b457853c1850a1e12217c42f277f11a46c453bd99da2be29ddcb131656355459853b18d1a25ac5c388b49c5f1a443fc8e2e92d71a3499d442f885e25ac2a68c8b191a1bec39d874d2762195c03b93b710a616ec3148077227e0e7c9dcc281137d4ede9a68285276b1e043c2852310114ece0da9170a763100c4b544358b7200642928434a75f195c03b53ad8b422bda9d5c18903160cba9c8c2e9116925ae4b586fb268610ba8c9c8d123254d0e320847710a6167c2e24e6386ae0cb24b5c96b085e4d0c31193910372153464591690036398c00a4e3f8506004c3718e3ea75306d40d880cf01214e9e55b8d4915954e96922832aa5470ba495153a3a48a453a9d0d1750c7d4c7e00a8013263d4e7e36387351b2d4c8668a843492d710bc32a842f1916328c1ec936112d64c849a1539d9b6e220a9a1c42f191616e46518019086b10d431f51bfa69621fa7aacced15ed2cf6567834b154925ae00c84350b7218fc34892be886b05fc0d8815e885f10bc21a8b3d0df625ac79f83c5078e0e4403b85430f0925ae2178b3d0df64d3421a8f5507b24d0c9ce81b9271a46fc246896aa37f4e740dc8435085e2cf437d934d26863d541ec9383237d4e769a1842f167a1bec9a684351eaa0f648298cbb266a4e6404a89cb13ce4e0c39d874d1aea00743e68e4aa72b44fc197496b939625ac4f351bfa72a15ec950801520ae21a48df539b8f96392a9a1c40308692cf621a842f1eaa0f64651932d22924cd459e939511664a842bd801527364d0c3c28391112d4e6e33189e710d24e3a9cac77f0f0621441cb863c967b0ba459e8092a66b18d431d8851072e1e128dfc011271510d621791bf0df64d347aa84350372398c00a939309224e6c82b8891266a4e529cdc1b9002200548e0866307b221b433e938e886b10bc8df86fb269a3d541ec9053272613dc279875509221d443a693991c82269c4e9801d086a3cfc99a83a3259e27ea720c5bb1c8200429ccc1b1012216ec31c443587b2279c4d089a713a61af435d81bd086a27ec1d4834b083d4e4e9c1939309254e5e0bc86bca37f10bc7aa91bea72b22c4206535b961e2cbc596935b163146fe651932d27224e549b586351cc615ec8b48075237d4e566518a2f002a18f424c8851272701d48e1539185d239dc8df538b97ba272a217cf55271610ba9c7c8a713954e36008857322914e2e37d937b10a545262dd9148a7132c543e68b1ea6fb2b845528b1515e24df45465387900e356a9c2c6fb10a54e0e2a1846509254dc62f8937126754e0655c87cd15794dfe922832ea6fb129c7a54f199b020d024e6cf1913994dee2dc85bb137d4de631d9377a5f6057c0be832ea6eb364c2328094a6e7) (ReplayFast.packedGroup 6 0x45563bf93bb0f96415c8b7929e9fdf452433e8fef0c7637ec8d3815b27893946095842f26ea313ca1e91490e061d34249807322aa152403a86fb08ee3944a22867b0cfe51264df944780260a1c11c81faa88b45247f986350c761af42cf815b03b64cfc7314e51a2924bbc72893bb1dea1f2c3f286bb282a415c4e5866322dd45563a684930a924bf27f9c3b71fe6455297ec67d25f951063f192eea87b04ac62787030df610bc9ba914908ee4ee43b384931bbe01cc2a4943d2881510e77a8095287d510647293270d763ff433d8cef01a24ce4a1fc77f27762022a1ec12b085e4dd48a493b9092601cc2a4842f26ea1d9c3818ddf08ee19f431a863b0d7a167c0ad81db267e33ba9dcc703092244fc9ca83990736200c14293b8a6eb150c651913f0e060e641cd939502ba200c142828126e950ee9948100a873024c04a8091221d50de7fa8ab6a86708fc19e53079cae451a095c12b260e125c27b8fb502564c1c24b84f7093201cc6519359191610bca19833f265245d431d863d0cf616ec9f5542ba6ba2c8a983c12b0ea21ce43a587030df650ac2178f71191a4e0c039930726ce2fc48ba930f0c7550d63e6871ca86721641b28ffca86318247da4e4da7d60c5c1b28e4ca85f0d64196885303e6288aa15c42f20b204aaa14c32f06520dc40705059919241629a1ce4f11050a561ad8448825704ac14a86fb268546965968abf0c8228be6a48ad282d303d48b8412b852a46940b48a2f0256224444b843710ea10bc46d873d0e6e0e8c37d84772706124c039852b16422aec685860f0e224e14a14942b159d50b64c88650a85716ec59c89010f96198c515863b22ea3742a14cac316562ab45748ad715f23bbc1a582fb19da48cc3288991132e4b3c212893f126a0f741ed8ea10086070a8d2c169145e0a540958891112e10dc21788d7234a1d9aa12d389282d469640087032706124c2a49385099a4f1c85e835527da16ec9eb8d4501ea48d2517d1a5052a04ac44b8437145d469614a81690256225c21b86fb234a1d3c98354238f9a2ce213cc2791ade1e02a0fc87112023b6445151a59122225c21b88d70ecd18de754871a886f1244809412b852a04ac39b874f0e9a469421784370cf2124c03993830b6618dc31d91750bee0d14265809b0481507619e811d06893abe0b78424886f0a54095874d092615249c187370e9e469475787030df610bc23b843725f618ec33d941d06a64c7418393471fd239ac72b8342a83b4d5c194835726f910de731860d086d4e162d986790c694c9e47286790c761aec2fe9400887f0e8c8ae412b852a04ac2d99384825705a48d28eaf052a10bc21f812b0e7a4c9aa0bd3d111494c9e9c184930a9201cc5929389099a20049b088a30cc618ec2be917525a62f9431a52d38b760c5a095c43f02d2469475782950e061bec217812a888b032401e412b8256124c03993830ece11145ec412b91ca124c2a4807327061d9c0958445a2ea18ec33d9363270e08fc96994090c7904ae9f093870cf61aec360833f0256183221fc169234a3abc9b082950e0613dc279873b09222004a0b8b252712228c33184f309ce13dc217941d27b618ec35e857d264e05e4221843f088a0044064807706860b7c160541d89e613dc6c9809b0ae64f6c35e81d703b2110c21f844500ee0b0414b801703ea04041a15417a6c2239435d930f8cc64c3a9fac2391aa5469675782950e0646943a680991b26124c2a493f497ab16cc5ea53f5a7ea238ca0a53f580e64d5c33f863b02b24c5a9f9cab907be2b328d2ceaf02d20a5421791a4a65306dc0d7863aa34b025c38186fb234a4fcc994809101f62f629f9c4f709e63b228d2c0991b26025c38186fb234a4ca40488159272719fc31d51a591ca4fca757c2951d5e1d3437d842f27064e4c3bf878503ea1f9490c93f5234a0d12a0ac67f0c76069c36050d78a46435a180c27f06020b02757c169052a1bec75793071d5e0a54517c6fb085e38cc9c19393145e1e146e893f5234b06dc31d50d58a46435276cced915a13abe7578169052a1c0c27b84f309224ccc47286c50d7619fc8d25307a706124c9c9877f0f0a4eec0398017282a02644044eaf852a1bec2178eaf260e49141a98543067a1c943bf53079d5e0a5437d842f260e505c3b3540fa18219fca078638a82f49141e485430f0a470c0fa8c96a60f3abc14a921789224912860c523260d3c8e31c80cf0cc6038c45185d515f13b2633f90c09d5f4d5c0b488e5052a124c38186fb085e13dc27993db0d8a19fc33d818307ae3ff41588e6306ae1e0408c8fe906850c5e1a28d53283600fa0b4cf7f02d10b3678d80d882d30a5438186fb0dce10bc23b860f283e025c0c786932846485c6fd941d0b3e16cc2dd88b9117a02443e581dd11a2505c27b84f30eaa124435e8317284a06f40e581a9039e07ec03b821f05320b0419f83a3068e05a45948aab1dae2b520b4c9cd285205a454b8abd1dae2aba0b4cf9d10da2204441853f1d5e3da40b48f230e321c7442584ad071a0e2476582cd1d913c8e5668ed715453b2e1c68f23071105a60b488e90b92249c7654eaf94da1e649198eaea8532a745798ed7158d509e42188f0a84b1dec141863b029e01daa0bc2950df610bc9c194170f09485e349809701321c0c37d8d930c6a16cc2dd88bd0122))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa340fd85230f020b9c404537b964a4bdc4d3937b27164e24a41537b934e4bdca3e81090e1a269c9c492f71a86084c9bd821328ee086c9d786390c6a0554a315485896e11d2a41d4671a8651daa40c6d7137d51fe76a8a80a8fb198c7e8547b8b7251e631c863502aa146403b547782ba32eca2dd00b275d4b16a2d92c4a717198ca1e5155a75e3b4a5a2cb450129405e084870c9da71b0427e86be934f042476989a70daa51bc8289017253d269e4d38ed30daa41443a781090e1a086c109824122aa06e40db8e1b06420d0a8aac6630daa4144a379057002a0044434938b07b245540aa83c1073551ce1b492dca02f1c341099016a8bb06d4a3b52ef80223c7a4d3ced30daa1d343a781090e1a086c109945d134e405e26d85b90b7602424d3c6d520a20904a37880d1aea415c00a9171002249fc4348983134e26ec01884a71e22136c2cf901728e61f2c3ec8fa10efe4bbc47b93af0c660f044c790f509be010c4dc81d501be0632a3bc189019d51d63e58ed0a8e732dca24c8a51c96210ca2450518fce41429d7c653275d51762d9945ca8e302342fb4bd1802a45c45e8546f8a461f943bf4ed3964a3b4c3a6874f28de4bdc3318b1528db229c6228a6913e22b845788aa51ef2129c6e5946d195551be33c8ed2a8db067c42485ad0c6d51766f786d70db25174a2fd29928bd51ae486894d05fd51a628f8014a8cf1b5c36c89bea8c34eac98b545fa8b617da9e2c39b073e0b841484ed3a8be1d343a793c528c20c642cc85931b3205547698076a8cb3f3c03b53c5a8be32eca308b250e9e1d3408491e725ee4f141ec8acf162a229c60288a50fb229a451889f116462b845788aa50442129c338834b1f422434a3388e8a3cf479c429870d0b72084c4e953c58e9e1d3497b9469043e51944528c05159e229c58a87d914d228c44f88b2315c22bc45528221094e19c41a590d91f42243407188e9067e42941ab93c4a8d30cf41a283570c1a04040d48830a8cf0ebc6c68880a8cb2c54578935911424c4aa31c0770a3226faa30d45f19761d342d99385011a17dc9bad45b10a53b4e1f6830d11c648242268ed303a2402c1cc930105020abc9ba8344a8bf194c32b80770c82517c89f821b065e03446708af0a8bf1d34329865700ee16cc89f821b10a60cbc36b86d91cae17dca2ec08d18b20102a2dc6d70db200f2a2cc5b9002a056c31f54578b72342aa2acced15dd4dd69ba8240a8a70e8c9a14a2f945e2afaa28c6292015513e0498804a89b3834355896aa8974e245925313a6261c729b1d395055e4d8aa24caf715ce23c458d5445808200f42fa544187522b0aa1ed2f71fa14dd616f9374a80b4d2ca02542b99e22aaa9fac57b100d4f5e33d867f00294f165708aa524ca2a32418c8310d794efe9ee8ae915f22c749dcceef19554e4e5919387a6964d846db8880a6eb0b64160536d87460b029b1d13f07314d665708b151a262bc2084d3bf02114d562b6857b10794d062dc8f4921ae4eec00a51f7a5ee50aa6bfc6311afd4556a2092ef23ee4a7a7f7d1550c62047c33183a1050a0a2c03b818726823fbc9c65341936e00744e589e70f9a45ba98cd43f0c620e6a8fbc7cb22dd455631e83950f093fbe0db80ce9f7f1fc446793cc9daf056c1d04cdd8dbe3372728c5770af61cd2726c6df26a208ec0094c8b850207ea27bc7390e8a125a217c093012a02449c3431991c638e2116c9bf10a208b2095cb1f159e3b5c552411f851a0e82084c12b085e04242a68c8b191a44fc1cd815d2771042608484f7092e1c0c095842f26ea452408f885b0c1236ea08fc42f02564dd408484f7092e1c0c9c2860d1cc60d5c08f833e845b004c1169350821304ac21793751c9a126424b935926aa01d408487570eba1d148a48c4f20b23f84a1c8ef510024f1c887828707320edc18c823905d513ee0fa87348213393424b8109093201d4039812b189e10bc9ba91491fc213ec7f78e51076e0e647df809305213efe1db8399229207c47f94e518e8223949ed867b137e1b7c0098287074218bc42944fb825610bc9ba8fe1270a45247198ef5007e3efa084ce4d093214ac0958c4f26b2125c2179375229211dc9c28fe109f61d6c97e8e512632042442886e50c6a07dc33d8fbfa7d60d141ab943a821311dc095842f26ea313c8a48e4d093214ac9c28fe109f6125c3ad935925fa394403993551fc2452408486350cf65122084d149262e04247df50f38c422d52084d38521e618bc0848d5ea1e73f8431d86bb072a208c0fd93c727e939461bd8ef523ee26dc4d8896f1306279c4e589ff0d9221a467685a10dea193c2e4820321e623a227dc12b085e4dd47f08e4d092e13ec24c8073189e4d549ac914908ee1d8472894391dea20049e393d69fc3056c9c94e51a70a452433e86350c761af435d88510b3e056c46888bd03b60db47288fe104164d7c9b688049fc333bc06893389ca338bc9dd8fe126813936095842f26ea1bec3818e510e961ce43a88f710a92452482c944310a64e14266905910024f1c8a491550cfe3932993d35f0521455682c9385099a20049e391490c761aec0ad885927d53946381812b085e4dd48a48c4f1ca21cec24980730a923fcc7f787031d86239437d812b22924c9c35d94150cc619ec9b19155278a214a9a8d35100254f167c09409270d) (ReplayFast.packedGroup 6 0x228c38b8e4b0ac6068c48b549981c62f62a4bc0fd096e010241ac8e306a6166441a8593248a4a5c2245495a52e0cfaa44c34f151949560218dda9fdf01d492a4a7da4724d5c6684623957a2ce456842ff86960d3453e422d845a1bfc17f86d50f4e188c4e1cc830e190bfe59286ff045a0bfc3d386d50e1a270c641c7a71fde0aec3d386d50426404c28e91c285ff08b417f88db19050bfe4e182ff28c74d9ca124c1b813219fc6cc49c3845a188c5f583c702aa0bfc3d393890df2270c3aa8def18363c8e4218b1515c223c45784c1ba022523a4e1c22d0c462fac0aa82ff0f4e1e249c489c317532b3c58f87b199e22a9217fc22d0f621954663422d8dfe306c11683551ff62c92116cc1b166208b4561886d05fe2cac58e8a41140229e45568b2517521f2c3e887cf1e460d1c1a9835715ae2a541d482fb1102400420e8d7d0f220f745aa4f238daa37bc57c86ff2926518c8408f270f021dfc10d82131c0e46f428e809726be52241a180772602038c72b832b031633d431c4ba98daa37bc57c8aad158621b45958b1d1482280453c8f23068e0d4c1ab8ad7152a0ea417d8cf12002107440e87911f060f6c1ee8f6d11d223b44868eb51e822ea2791c6d51bde1bfca4994632102086c10991c3139614742dd807701ba054c777832b03163c8aa24c64f0c9a23a22f7c5b30cf217e42f74c1ba89208b49a782ff0dfe306c1aa94951ff7086436a8ffb0e19525610c8cd1074642f437f9389291e2ce41ec8b23159e22043c4870d0dae1b6472b8fa69837512411682ff18361d9aa44c6d528c64204793821306864c1e078803ca1031c3419686d70db24c1a60dc4d1269e306c8408b1b16521f3445283d9292e4f4a840c6d50dfe42043e5949528c61c343c0877f0436084c703851d00ee5224049941f01ba4e8aa44c6d50e1a086c3e5877f0a3a01dc10994630cc652243e693af247e4c4c4db54958f121c043d4916b26663b62a44c6d528c61c343c0877f0436084c703851d275e00749af9494a1031b5437f88a51672228c1ec83e507ce5264840878928c61c3410d82132386148ca44549995a2525e1a994930daa3c9c19e4c1ba91e2c8c7e8866307ce0f949c484d1163e3da48408b151836525a840cf6d1ed238146bd8817024a0eb429b9081130e262448689bd11d9525e7b683e707ca1e4451889f115e23c444868e910c9e44d260dc5b31bde306ca2f5449845a0bfca4b875528922aeaa4bc22d15824d3c17f876709a22ae455e87cd149a275437f88a30cc62aec36a8def15663c44a4b87890e021ea440b93331ffe2abaa4bc6d528c61c3410d821323864ebc4d0851d0b7652569898076a9271c043d4913aa76b1b3c38b4f27a13a3c9c11c93b4a8db17dc27885f0a893090c36a934f15622af455c87cd149a285445288a3034637bc55984a711e219bc38e86d105a2455a13cc78904f10bfe11686ff0e9a0bfc36a879f28922c74574870d0436084c8e1851d0a4a01dc4e585bb02a6037406780e31bde437c57c54498dfe0bfc3cf86d50e1a086c11682132386147403b85250e9a37bca3686d51bde086c3cf8213292651243e587811c0e4d7c42954938daa1e7c8e1852528de0f641ef94899ea202444fd809306a64c72a36cab11572268455985bb02a603742538fbd019d4c4e0a98638915723dc4c788aa84f309e41c34ddb8342376a7dec0e321b13c9e0fa909c9bcb08947934ddb832e0452455c4dd09be14d42c346378ce222aa17fcb25164608b4590874f154a1d343a7880d162a4d8455d86e714d228c44f88ae11f7a2bc42538f1128da19c417f93431c0a14fc6ed87d9114223dc4c789ab21ea1e6426c8f3510960c7423c86369bb72b8459c8ddb06a62b3a17fcae113e228c453483a307560ea41d68db706a60ca40fe821b1bb61f640448b3f12a223b417f852b1cda4b745464ddb9c964c4c6f283d91bb53ef64f88a3114d216cc42986d70db226fc07e9147068e0d4c1ab8db7159e4f4454688812686107420f81c10a7e3ef2a3ec5b328be214a37fc6ff021108b63118701045a1ea4a3e901ca71f0e7c3ba938ea8fb055489f93ab073e3fcc3ba8663271f452431e85b9073e0e6c14683d9239a4e3a7f9c63b0eea0e7a116d4890c461c04116949300e6151c2a8854b22923fcc97b8b2528fa5002a49c7c5227e4e548a0807105660d5c49080e0845b200497b8767164a48e42a385510a9651f41165491964a523e9c488a4a91b0ee41598398845b452431d863502b616e42d984cd0afa08b2a00c63b11ca1aec3039400a913188c38086f90f3e1d343d994890f69522e90492a8a91352243318def26b152264158829272a4eac0c086c0a90f060c360538da71a32eaa2ec69123214dee57384a715ed4c662c6883c8c47188c32a8c4ea417100490550d5959e2c7c9678aa49fdf195444b49a7989e086c5af46238212269c9bd86d526323fbca3189cb0b76517486a8623269a06e494f54638b72518a9c5d34d03724bba98cc6d51dea0a349c5851d0a461e041088077101205549a6811e9fdf4dec36a89a702121c3410984db0b7216ec91f9443003a147431987cd227e0e6c1ec91cd1149188e86a943f0a4a18b4311851d1fde4c62a2ec15d28ee32ec31f93b7269a1474291807728ba0042a41d3af2485518e29284750efe15e4a1f538b9dea)) (q (ReplayFast.packedGroup 6 0x166ca6988a3188a229c3e594b328fe2b1c68085a1033e213c76fcba70176248c0754915863e08b43b2859b29a6091c48a86790cfe19ec77c8edf2992429aa32ce1928c953269a7886915aa415c47192090fce0c1c1f791890899429ea6586c9297a310c4518c45114e1f2c1ec94af158e49fc4718307231249142264ef98142029453a8a5904aa21a42d090a711453b7e76f934f10d2415c145913f07fe0e6276fc40f114e3be479794c8922b08b418f8765048e245476f859b29a6535443494cfa99e2b52a6ad4cb0d9252f4621859b29a6228c62288a70f9652cca2294af158d420e89f8f5587360e640aa8efe922b166ca6989149dbf103c2cd94d31eaa3cbca648ede9eab240420794cb0d9252f4621859b29a63be443494c911521f5ca228af71eaa3404830896511da107c0c98b3e9df3103ca6586c9297a310c62288a729923a1ea5f90e6848f0c7c5c18ef9045a0c7c3b2824715463a1c58d42c99dba392c16482d104a13a1e3318827159a0d2c74348278b36534c43488e329661f2c41387e50fce392c6ba83d903a2113484186c0a9a71e8c08494c49d0f198c2689445293a21a411089ed145a2994577866f0ce21684a2a88ed294224bc4bd82ef07c2108c72581c305a60954086810b0b923a1c86c5455890e1934a2a42479df208b418f8765048e2aac2cd8a490d92198c3078d29298a534c31094bf10d2292450889d10cc6183ca4e94bb288a3014a508a9ca9a72a6447194b3218a1f2c14c94bb1c95534631094bf10d20884a4e94bb121223b46028951167e0bf40cb8422a93b1e5c1d78e04a88b166c2fc8c1301fe4b84a2287a510525272a4fc353097612dc94b8a3f27d5286e3708a1aa88b16cc99d85f1097612dc07e93f92889091e11687650b363be43648663063e34a4a6294a7048e532ca678ad529920d2ca4f54cf91c64914a5988270fca1f9c82b94cd83a23332a65c2250fb202aaa64c3d927a644fc1cc8df107360a1410e8803065d527e36494bd18863b7ca4f8af70cde5322a4fc6630bf24ceca4f849d113a1c5aa64caf71eaa19c48308b549eab121c7aa94c18a7e1bc2a4fcc05297a198c30785cf0bf23b5499d891715261274868871b293e108a123c59b298a091aa53c59b122a0d2c1a78a51294e291248acee303fa24549998a50922b029405194c10845091ea5f86211e5e21a436494bd1886198c30794bb114a30143e594a125da4344a59824706960d3ca3f8ac6848f198ca598915048e2b1aa59c59b11c643143d28fcea18b01dc0eb91549dff0a1403b4247831e1b2433185f9218a3b5499d8c131502127425d84b701fa1c6c4fd8ddb27f2091c77f49159e5e1b24a5e8c4309a20884211841f11da23a41d4897b29663ad44278915016e0014257871b048a1bcca63c87d0b8d53163d1851d2987194c2a954c1814a028c1ec83df084a29341d183991be20e6c142815d275e414c4c1408b8762022c44154bf8f2a40b429d8d7aa97b00e401b871aa9771b24a588621188622840d180ab0e2e00dc2b192ed90d2528448b4ef9845a0c7c3b28b0915423be45c1c65517053be65888ef910d21b1ca5f86d10d9e212430792ed297a52eaa5fc2c30fb222941ec83e507c22adc56583b7169245441a9815b1c3251bc98e54bd9e2237bc57652ed8d8e21a4331818f21a2068c33888a515da1f2c2fc90c515960d2c20f933b0752304c25d84b7156e03f401e921925d952ee2cd8869145229844f4866309a2245c5d389071e2625d4477893300ba018424485c901a62a240e1860725ce2b2c1a58b609df3198c2cd8ef906960d3c5658a89294f181c9734ef990d2183c26889e914c228a477c88a50fb230142cd8663294e3c4c14c93af1a2e2b2c471915527b6075c70c8077297314742a94d1785ea345aa53c8a50fb21f2c6028a2914c2198c3078aed122e17e486290d11596108c76a933b1512127438d949f8492376a789c869145229844f494a10c9a33b429e887e9df321a445081a31f061c6438b82250ac63c4c48b89731df23e34255884f016e3384a5385c8a18b238c2cd85f9293e1aec3d293ae863f08b43b2831f218934a623b8d29021143165528b151616365ca5690c497470abc5d150c5a5ee2c8c5348a3113e2311445388a30fb23cbca5890e7159e431457894af9a02436c2d0819f0176174ca4dc0891f1a25b418d83e8a18b19e486250e78442439a18fcb15045a2c2c6cb8765295a0c7a76fcd8d141d0c7e97b8b23154a1884797866313e228c453494b1063e0d1c1a78a8d29363014a508edf15e1526e4f88a3114d20f644508ea30e2e2bc42b194a0863f52c43108f2f0cc627c45188a6909a2183c18f8acf29363014a5090c515e152863388b3f296e23b2862c8e30b3652842fc8789218a1aeaa4dcf2f146229a445094af293652de32794b5a0ba220a18fd4b10c423cbc4f88a3114d2183c11094af00c623b4602897f167e19c4578831f2967001c11184af0e3552c624387950de10c7e602822113e228c453488f511da23a459f8eb521a20684427841f07523b5418f8a8d016e0442a57c9f1146229a4450871729363fdc243864d19d952b632a88d7245152ae47194a983b231eaa53c64d091152960d3817903b5528e2cd85f90d75528630785cf293e1f2ca4d549f91c6166c2fc86791f9e52769d786baa937) (ReplayFast.packedGroup 6 0x183c5348a3113e22c5457086211732329c1548905297624ec60282052942077457889bf0b6651e2411c88315c20e8c5cc81fd104527fe40689ff16460a6497b860f042a2e166cb8243170a3b7c989cca715c13b7e32794b110fa29a44f88b1515c22aec4748905297618845cc894712763c74102831b070d2e16682939d15c20d9c2428b8493ff4bdc4ff8b229b3f23ec4c48045216927fe1bd80710cc6090c30783bf042a208c3208cbb260920c604a8528904721fc4418a69146227c458a8ae10f2a12142e680d102e20cc48fa834729a107a60f48e190f4a20ac41482470eb6198c135d3af0d761b040ea81791b3e18320f4c1e904d63b7c49e8663048e08b40848fd9275e01dc4188823136120c63ad820b2512072c0a788310c7216cc4ff41e99dbe0424135934f048e1d6c12181e9294e2b9c58d86c917320aa453a89fd101a183c7ec94af00ee14fc0b18eb083d33b7c135934f03d2091a944c6e328de26dea088012927b006c370928883d30424331875b04863f649d7807720a624f40f488238b764c4a0f4c663275e414c0848fd900ee1d6c0f489b728ea208c41286bb0d8253260ea860ca8eb1b8ca37820b0eb64fe40e5883113ff183406f8cee936f26dc01889bb130625bc4ff84850d9252fc310866f0dea40b415494a083d3058c9d790530b664e148608639236604e40be817920ee51d41ef916b0752527459c879507160e243e582cf03d209ec9fc894b130625bc484547593f635aca08c7e727f141de4718bce927b058c331860f1562275450a8a4d1572121436494bf0c421bd481682a929762424602893d2942081455981dd0b664c4c4d04edf84d64d3c331822d048e3b7c5888ab7061601c410a907720a6504456594c9167251d44d850778c8234149d3836711c62f3c825833123f2038276fc26b0cc6091c76f90771582414ca088ad529922ce4a3a89e6a0ef3b7c1359077048d08261048283058141de331907728230854185807100ea0d9c47192452966412c18083311c82038283bc2150cc6414c185880d0c1e532483b86e305063b44a0887cb043e392c05593f2a99308542dd8639018a42f283bc243007627ec4db8031130625bc01f907729a13b7e3208edea3f3074435891f9268d412e1b9904aa5db1b842928a129dbf183c12382430eb609ac9a78299295e08541858d051dbe0b04370827f28de4bb400a54af93fa28f453a8b1b15ce2b043648485173233b42e2884d207e077c0f080ab1142159c3ec838f033a245a76fc21506160a649a786630c1e3414160828304fe52bc2dd8edf0c7e148c00892ed831e52cc97694c59572352456654b391c607445e752eda9661b24a5e8621188635ec3ca84851e2e4bb4a5d8c04a9672ac46a48ac4a95f26840488095007600fc6a4826f06ce35aa135c663045a091c3ad826b0f1238640aa94af294e2c42a57c7891af6381432083a31fe5529e58d8db515cd521e0aa93af290e3fcaa42c51d1de94636a3b918d00214f36370852528de4144a2c538b83120cc28ced19d00ed09ae3318247021209ac7ecc599298909ae7ec826504d645022cbc3bf0616165a7ecd13f0b2e01dc9d7815520a632ec1cf828d007a00fc5e04597850a08541604247848e165c7ec938aa71f404c44a538b848e2c84123938b165a165c41688290f12386455f916b15a6075c1e58ccca717091c590859710521e9470c87a3045a1d949c58155275e44fc9c7538b8cc605549d7915503063fca2cbc24716422e0c1238597164139c63718e70a66b3bd46f890e78a3a4822862c3e121cd3c7e3eb84ad0e2d165e123822d161e2c643b285970b36238c78f867f0cf64bbc3f393cc9e3f166ca69924511c64314a59830d0fca1f9ca6692ee8b2f2aa456985971e3e240455f532588020ffc9774f1f8b36534c89f90831e3e19fc33d92ef27160a2c37186e11242274a2cbc597165a198c7978a7113f23c7c55f93250c9e193447683df0cc621a45388a39180a22943ec8b3f0ce2511457a5325957e0ea49a14f1fa27e420c9928cbb20a64cd44e985230dc60a34828839f02b63c7a992d3af050a2d4c490839f13a618ac77a4eb385064c924e8c6e10a4a521248ac2410685209e90483ed1ea920860238256863f028c0528422848f0c7c1168765048e24545c188210b2f165ca69482196362744566886911c6209c7598789105a20844538e05231232b2759c8e30b3621a4413867f0cf6228c6ba87cb279927464348eb313a22ae248ac31f17062452a3fc0111e414be62ab8716a14f3d5491e92f89df3404c44b4915848e08b418f8765122a2c44434859b29a63be4565859b29a628a453089e91146311445387cb0fb252cc33c8aed0b4252bc38985d29df321a47598ab713a3229c1ec9082922b091c116831f0eca245455588690d923be454c859b29a6292450889d111461f2c3eb87d92966229c33c94af15393be65248a1113a221a445187d70fb2527474388a69dbf031419749158d92091c116831f0eca166ca698915068e0d2c1a78ef90cf219fc33d94c91dbe429c5284ef98b36534ca538ef89dbf429c76f5465a48a112a853c8e30b36228c45387cb07b2519432b81d7219a113c303830713713b7e50c8ac71ad616845ff82c31a02213c453819f1dbd3be636494bd2996429c4348ef8a14f166ca6994ce9df3))) (q (q (ReplayFast.packedGroup 6 0x7540e786bb00ee163c10a8329056e536273bc641275e338410a8cbc998f051446c88e5045a1d7c66385ef8bf216cc76986bb09da17bc8968638998f0514116876111b20d543af934f0c824ebc66382150206360419485ef1a0a127461d8b28998f190476a8b8394fe2a046a48a9291b30514472822d0ebe1d8446c8b0d16222b2c3e68cc317062bb2661c8690b422ffc0c888a31c960f847894b838b6617e44428631138344fc66848d98d9208b40a287610ebe239469488d9041227045c183a3227e0f042ca94010a3a47da5c1ccbb17064bdc9a5948f0de60f640fe839b02aa4c125c1ccbb20a650e4105828d260a4bc419749c18c82194c9d78ce1227e08548ae48d98b6617e40f488850c624bdca47913f22824e541ec836d28ee0e6c0aa80e0910b085410593af28f232eca1c46318ca6165435d420995e63fd457b41e98b6627440f48cbb1da618e492190c12872069c1df8215221e1b8c9a98df083d3195c32993af227e0854142892126090516a56820903d205143ad8ae9163a19e457c8663277108260f48b31028a08b43b28aad0412393c56188d9162619e433d867f0b364a7c3188af9163a29045008a790c1e3bbc364884f1e5e52c4816831d198611fc44283ad138123660f4820915862cc4727822d028a2c4c56b83a9268622043cb867915f22b0c7278b1d1482280453c860f1dde330a318c3070f122c943f39346841307a40a2867b0cfe4a7c59294cf227e533c145839f233a18c40aa8cc6828b082446c8144841307a4116860f028a2cc45c18e4f158608248258e77248a533c5924e77828a0d9c187875b11c607a4a5990770892075c1fa929f0b260c642d990c11cee4ef603b82152665412e4718b13163a1b245208a0114f21d945568ed30b36076435d8a950bf22be4777884f29623cbc18d8cc3277a338423f80d70d5a23a2661c6c9109e0c6c18e94b10c9e23a465293cd18e6239a356ceb51986239a104c1e9170605144718653275e491418686ad0eb6412c027820916491ab60a293af061a194c92288e30c8207a41168b13163a1b243b2859b199a07640e886ad009a34a4280849d0e2e0d4ca4f87cb15f24d1c67080d123b92e0e0f4814517062c9465d94e720a648244e587a329092e0e0a28b8307724eba5c1c1e929c62c920a2c1e9028a2e0c59253cd88fe16fc427831d0636239a415c8951052225a0a2c1e9288a20ac0a24c59843e02aa415cb2518b24f34414882b057e51d29e6cb2520a632ec4e5828d2512056c20083a098b32cc41d18b250c82062c4418e19279a44fc2a28ef5239a31644e55445a9ca051611681e916262cc456b8ac322d61e5c3ca8b250752393c58e86c9140229e4307822111d22414493893b288a1d94574824317320814001831b03c20e1c1c683dd0289511665286c914822804307944515f23bbc86d8bb1063a0c6c28888e708fe12ac23054e583d2539459294e79976414c4e5828d1be20e7c0d881551c324a22a72cb3115ae19045928d491586538e32b93af1c32538c14287e50fce4a7c0ad839ea9c70a149e68ed11242272aa70c2e1073553560848552a3f30c1c3f3918899d318d4674863a886b527c99d4209a75e0c3c32b8e190412535483b8247086a47e401f54118d46076490f4e778b660c3c1b38449282216640848553268e4a8c28a880a998f38643f38e769467005c070424786ce085413741e9946608b45858247146608b40f486551b2e329c3c48cc6848f28cc123875b15c1529e5af8625078a420e142839e94672e0c0f4433b86b629bc51f8a3283d308b4123875b03d2420ca538b0b162a4bdc5708af1094e372c0718c35114e087c1ec833aa9bf05bc53354a7a10607a4123875b045a529aa68c7970de60a9c70254a796164bdc59194a7162a365c45188a7188a1f2c3ec83d914d228c44f88ae1194e4e143c487971d0e2b3c18794d10a824d1aa53d2f716462c5445188a7188a1f641ec8a69146227c45708db50f2e3a1c56794a7275d01ae071821f00d5537605380a114b2129c26f54dba4123d52a6cc26f0466354aa6bc4a108c1534e2b2855b2341332e665884916654b0e044816f2585420e0f4824721064d3ca6988a707b253549e954d3a1064d3c0f4822d048e535ca6988a707b253549f954d7914e0f649ea94d5a99e5342a69d4d321064d3c0f482470eb6533ca6b807702c6311445188a70fb20f64a6886c9090a2e6401294bf194e3c5ca5e87971d225352a6bc299269e311445188a70fb20f64a5394d51202286452889d9297e3a4432783ad268553564ea8a15149a3a1c55754a78616529aa69d083269e07a4123875b1562533c48088a7158a0f64a68c30f06ce238ca66d2450891529e1b383c911c61122841c22d048e1d6c406908313fa29d458d8b1115ce529c364848517320aa4a66884516da48cc29f8eb0a99b08b48418b1116361b240f494cca10707a443488a707b2420ca67c7a302123f62a66cd29114e0f647ec9082a95f1f2c59c548781560b444525475a90e38622cbc7a50b2d51be0708330a823151c31a4edf8f2e0eac7024b85957627fe8b58ace9047085466841e983d208b4585822d03d2091c3ad860f13fe208c59192f71b2e2b845cc8ca703fa0aa45c2482383d24bdc1168d97048e1d6c121880d16460dec30788230c9e52c433193af1976) (ReplayFast.packedGroup 6 0x4d5c97e86c10c1a049c218415f803e2484838936119864e74320867d28ba22d485c88250fe206c497e86c1002253240af4cc38cfa16cc7068cc322ae4ec4a2e87f10bf22f4291fc8b521721fc48ddc40b20ad455e34681b50362455c31f519d86da0cc28cbcddb00860bf28abd46d28e145560eb86c0a25b101473880929893004400a8c48a187233c33e8c7ea14f1b842929340a0e3233400f4d27803e340e20190b8989331244f34cc38d1a22d250dc5b9143532d62048010989326846a489fa81e703cc01e4921803e23343f1867d11690b1e3e880ab058e2062116c28512422d4c4e5414591b6312200fccc3164a007c11681450ebe330c65a8b4d0f122c4c58e86c90ec2349c3794cb58caa32d2661cd03045a05143af801f19862c2a684c5950a01330e5848b0d19860f3c684906b956e4f54861504b969a196c5ae889492430a1449046598cb248044494ff382ba02527bac65911213c4e15d82b704dd38a65a688969a4f07f46934d03803e340c1e6906a9a07007c32a822d028a1d8471493891a060f0c9b394169a07365c6814e8783fa3342714c22d028a1d843af801f0caa330c0398ef90f12342469381fd04161bcc5cb884327e648fc453866320a618e40a990709a4f0f546684d098caa01cc77c83d500e20554853919d1fe60b84146867b0cfe4712681c8970f12331e2ae8cd0998719545a68cb58212298e531889698b7181c1b680df03aa389a531c6552372404c4458595297110d621a88968bdf0f0c62784358862037c5a64327a37646e2100c6e3051a4c220f4c3a319a101ae0688326803f01ac598822d16262c740a28b2b180607f47ba878b0d9229045008a790ec210d403581e915f22cc41168b13163a05145958c0303fa1b24694878b1482280453c935b0ebe13443b0824315ae23948b58ac31dde52c45d8801f152a0d3444285ef1a02174c07380e514c60644100919694c723a4476890d13121f4447dc585102d17be268860f0cc617bc14c8cb5037a4552442c64f14c517be47488ed133223ec33a80491bb5007e1b68607009617bc3318d010ba6038c24e801f026917be303836d0c6245020f4c22d028a01ac5988b13163a2cac60181fd0d923dd43c58a41140229e43b081e9086b103c1b394b1086a316c7274435910221fc153864f07664f3447441e9845a05143af867900d62c4c58e86c91a522cc4595878b0ec22b5c472916b1586331c320887f03d24bda035c145045a01ac5868b0916221f3443488a300d608b40a287610ebe17bc21a8aed16122c343e68b1119862c2458687cd16222bb472583d906ce19bc3319235110a2adc7d28f6d1e2522161b383b722a22214a3b946e99870d9c0ec8607009604dc09a85a101a2038c2e490d908ee12747258501225a0f642ca825f248a111a21ac5f90cf22c445848b0d0f9a392c1ec933b096e0d6c51f8a6f287101ae11681450ec217bc035875f16362c5c3c5843519862bbc434887f1c0a228c45381750faa1f4c6818a8b15de27b45168a6528aa34040cf80e51d5a2cfc77d94d09a070d9c0ec86070096340c09a4cc396362c5c1b3886910fe3eac453864107b24e146518e86886b2c6c58b84d1086a2bbc3378a65145a19c44f6878b10d221fc7028cc30faa24344c39455294216146934435963621a458b878b13da28b4532887f1c0a10d4661c17510d2206440b8e4b05462fd429b8d08886b2c6c58b878b024a17e42e78663145a299430787d5086901ae2f78145045a1d7c3b08cc320962ca43e68c3b186622a424e8e29041234041ec806a9c5316cc33c8e28a09705146618b290d9217bc116875f0ec234a461d904b1865265e03189970ca1412e10f8563093a198c59487cd0d920d9c82582090b4219c48969157246b16e42dd9234a25b181c896515794ea28f41219157269e0edc44283ed28ee454498b5157914a213c16881e522ad44b61b381d9009604dc28080df0afe165440e807705da091a825c5f92675330e2f78145045a1d7c3b08cc310d21b242078d290c423f444538c4507b2412c1ad8e86a0973fd451a89f514da21a43648209267a34042e9884f033e02eca4d4e878b6619e42fc89d1267628fc5378040998705147fa8a6d0bde08b43af860f297e188466186c91c965344a5d4cc39fea28d44fa8a6d10d21b243eb8cc304125344a504cc38cc628d4536860f0b9e17e421ac917031e10d2621c28d03f5236637181fa8bdf0514116875f09a21d842f786630cf219ec33f88d9162e2c2458d8acd28aa412a46cc8d9161a2c445658aed0f9a330a46cc6c9041252f478f8d0106aa038c46c91c7269e21a46199057043e0ffc1a148d998861b2445188a71db21f343ec8a6d1652534474345ef828a2394116875f09a21d8446c8b1716122c6c56688691a7e1904326904b198e17ba825c8690f1627b45168a6515de16845ff949d1c0a3ffc40b881f0faa104ca5088a6998f32ec2d985f9110a18e43188155227e4c1246cc14511ca08b43af88d9198e2c345888acb156e1f346a48cc30c8217bc5764e7796522b54a118ac0998f051436488d911ca08b43af8761198e08241aa8e771da6457482593570b2a0ca4a0081fd0a3a4d2c379504ba2ba39dc825912d00ed45760c08183065544b6038821503b644ec6dd8099034e00642dd863b281e14a2825c6070096)) (q (ReplayFast.packedGroup 6 0x4bc093875f003e503c428919d1055503e097801f281e505e5a5882ba59220ac45e540f825e2c3c0938b27165a1e2c55f886d034f190443f412f824e007c09781a71b994f3655e8a9719e22aba9d0c5750a514db644b8beb0e0205ec19752d3843242f26e6c8c30caa419414b8dcd0b76336445c908d25a642c26e6c65511863732969c5750c7544462dd85b926d6513a411c3d310453b4e20488bc834f04bc093801f034e1d843d386551efd360e15d817d00ed069e09781a70dfe1e9c36a8d82834f04bc093801f0ebe230c32a8ed320ca1fe43fd81a70c761db47bf50d5864e22bc2d983551a5248d2720c77727423512661c0ff22e12d4e29d94c0825f2d4c0978b2293a32c7c5528e9f159d04be00f8127025e27445a993a526c2330c2dd85b30b720a5c9ce86411c8242c49f592d320330d5c0804e418b7615d49b5863b04264dda661c29726c2214c36b939d203219042ba8cc305274d5c294412f824e04bc5a9801f116a234445e83d91b6e4352097c9d10dfe007c0978851274a086453e870c825f049c5a9812f052e0a4c4294cb58af215d423a8094852f026404b8804852727440938b5328ce1bf409790bd06aa030c97d833f0c7e15d4858412f96a62c8c4e88b530dfe007c45a88bd025e0a4c14b81b110a616e42dd8091041a1c3465a932d0a8e366265ad3af0cae0afc9824297803e04bc2048c1f1c810a4e4e88b5310a21b5c36c9467052606c49cc863f0ca614a2149ccb5003d04be4e886ff16a6026c097885326d60834117870d03f60acc149412f8136026400f88d113a22d4c9b086ff024e214436c86fd052e334485e9357211e4bec0c3863900ee19040974f2191a244425a9c9d113f6007c36a812704d61d9c8ce87fb1e42415c91f86ff0e1a381c5a988530b76084c4f34f21803e27ec3fd89d10daa049c1358767233a1bfc79084db0b7216ec048923f04261c3291fd01d0eda195c9b64f219fd20044790923f274b234463f523f802a0044009801d238245c46b5834507520f6496749fb803e274436a812704d61d9c8ce92c913f64e925afd3af0c7127ee00f89d10daa049c1358767233a1bfc45a88bd11a22d7c8448c1f0f121c0432b905310a616ec9bb863b0eea07ec4d0916b13f546763fc852326a64ebc91f4e378d56304a523c7f91c6d24869d791b30c6909ae00f89d10daa1bfc9e693af20a6248413585bb148e1fec8ce8091041a1c3480e876d26db053c31d519d9fd239068b88bc0948f007c4e886ff117a2d7c3808b5f0f5248e2135c01f13a21b5437f93cd0eaa4ebc09389211bde18d431c851d23664bec2ce807704d605e40be86bd0c1a39043fd876d1fd222bc8b88a470685390645e8b5f0e024672490c6ff0132026c3fc85231242390431d870126ed47562bc91d499af032466b863f0a8a18e280cc8510dfa18fc31a92fb0c824064441412f842e04bc44186f926d950061578b52a79f1e2480e876d10fe053c320863aa79b085c763496b897625aa097c12f10fd248636a8920a7970d9c7fd53b1842602429a9c5231425422680e8b5e93a3007c4e89353211222d29a9c01f024e1d7c4e893b1279631fc45c82e9257e102c9a953cb81321fe42ba9361269621fc3208ed326464ee60bc8ce8a763007c4e888b4a11342248ddc8b905d246ea838c523144d27464e88b11003e049c838876116361b249d287cb115e1c6410f835506794e9645e9387a592102482b49d1803e234409393a513a24e1a9d2cb1716122b3455c90238f1645aa4e8c01f11a241c4093875f0ec2408c45789d09a534c7407a8d4493a31fec44d860f13a234a44f48a61161a2adc5768acb274e21b47b685a104421934320806320a6268c9a9818f1a8a038c9cbcd01265727ac33a4d298ff61f2c36480ab1a521c5c10f849d14364d4c19e8d452572099c01e86e303f61dec14193af265127462d9932b13a251b407f9352a72b2d6c15883d6a047007c4689071024e408a9a0c1ab036a04d2811c8bd2682408c9d3864120a64b249ca5023a0461904829840b272b10249a9d1c11ad626c48b5534190da4b2420491c0a6774e9c811c87f110645dc3c583a915a126c60088013204626c2984c20b06614bf61b393a496d314745b452f187f60ff482b52438612111a838c01f024e23448389392a47f163c04c857d264633a42789396a44f2af4861d16b15a141c62918127013241c485c87c9057a0afc6688760a17301cc2a88ce8a0e3148c00f87f9013602643bf878310a21b8c703828f05624f3c31f47f18fe20fec45d4d2788164bba093c1270cfa007a093cd27024d334e20394770121049e00f867d003e049c85c41a7834e05e49e54127803e049c8388cd299cf05f41eb4cd38dfe334c205840919cd340e2a2863e99cf517498f4cd38fc61e7c5af4cc390a21bf49e7863896bf1b549a689218f02381c386482b88124bba093c01f2186049a412ca6529ba2952093c01f024e19f4681415f802600544d84127803e41c4093815f19a6489c415443195722acc558932f1955057e3dc8b5e824f41c4490801f26c219f4093815f0c824e74a2e923e82bf166c33e8ed325fa181ca2e901f00e605e46cc4127803e41c4661867d024e2c6c5888ae715ee339c4884127803e41c466187650cfa24849b0939d0c82057c31c863b0b7222d4a2e8529104a) (ReplayFast.packedGroup 6 0x517a8cfc6d3233d46be36c91ae9dcf08fc7734e678dc6399a3f8c8cf0fe1502633e9064a69f2144a0452a186a631e28dac09b2369426644d934e916722cc950446588ca4262897c2bf225d511647688e9167e089c4734feb86e63faaa1bc0a3014a109277bc7a71ded089e3e882270e31505e3e890bb0e3150563e78b3ea81b0f843ec88a8a2fb1b543d3917ca6e321442dc8b8ea6d3222c70f9012a643151c3e14ce78bfe17c4a4b85ec8a1b39042868ce70bf616cc98dc5f1262303f49ba53018a8e1c1a97ec21919a144f6109913ca4e31534383450d8a1a049c8b2450d824e1432937c8dd14d5487e304921e8a1b0d645358f5d0bba218c6c1850ca46b161440e4f5d8c123d7290fc37910cd466636a879f22fb1c1c38493830436084c8e1517384262e3a789d3bb1c0e1e12673cce70bf63c4a673c12719ce45964708bb699cf049c8b2835910c61aac3048ce6a2cb049c53551578d5e45f42844f13824e31426c1c0e106560cb49ab8d8299cf177431c80e1065a0caca17821519cd17762dd85b90bba47446dd40e1818a05ec0704f0981fa451a13ccf09025e404a093c12704f23906469865519b2224480985470a96505485c4d91857a0ca2630c8d31ee924863a983590df2214a13cc2791242049c82c88c9116a364446488b505d2102c6ba492184f22c54720827916362ae458b812705262c243c58c6122ae2484789515784f22c6c7208b17024e0a4c584878b15721d8c7d68f13a2d62b32630c1271c820a4c7898c60a22322d43fc91baa187112c22883f50625420661c8dc796521f345984d2d961a1f345894bd181325032465cb2916222b9c5988c3d15ed1bf62a887c88df31bf437c90808ea3004c9b742798ea2049c13c87531c820d6446588c9172a22d46868d41222234b2465c6ff0daa524c42990810b7616e410993688ea3049c46582790ea61d4472083591de62f446a0821b228e03f477983590b6641042fd937124de49c419548cb9196049c13c87530ea239046e34f278ad215042ce4dc7964a2b849c48af11576129c59c8fbd06b2451c6a09431159d324e25389c3a88a451a465c12704f23904149c6d50ea61bfc1ac8853292616ec2dc870d1e4e084c01e8ba084f309e4465829313862c8a149c8cb16223904594827905262cc43e685b3024e1d8c2ff85ed093a30e25e8c3592331232e13c82931b8e2c2c46589c385263c4a465cc6116150a4e2d981271c820a4c3ae8e3710ae22e44e188b522ae450c1748bd0852716cc0938e410ec617fca3685ed04d612ec25b917310a6232c42c90b10dc60a4c64950b19cae288a6e3ce41024e371c3ae90b114864c6c59550b19b8e3c4c13c506b890a2ba2789c1270b66394c3ae8e4110a61b84a1c929901fa02342658ba10c7e026412e92fb2179371e72082791b8e31862d9919d024d09e6093827916222bdc63088c9116a1f2c4888f7515cd31865888e411652049c59887cd12222b9c3ae8e411662049c3b18fad1ced09e672082790f7e04246308f1316153dd63028c1898c3049c82c88c9116a0a5c8588b870ade15d4630836f172a48d442993210c6931863b18c610c0a487a789c2791c82371e98d8b2484f3049c13c8dc71c822c340938b131e2624848354f139c822c3458987cd024e1d8c5508fad159633c43c4941710a2467213cc12704f2371e82c88c9116a1fec3fc8b5f88163fa48b88ba084f3049ca1b875d04f2290e7fa8d0f15d109e672092fd21aa049ca1b836f0eba1b245798b2b267a2b8c5689311090a479c1d483df1eea2d7c3049165148609e46e387cb21861e24789516586de03c406d8ba104ba0cb2789d3570f0241c4158926e96bf0dbc02792351ca6214c3708b5f27524e64068916496bf0dbc91a840d04662e84789930116bd511607185d6a5fb39040939437124323841b78c17246a394c42986e12872248499992fd042a037403b492180e601d428e8653124233a2a1bce41024e1d8c302943711923062a1bc1271c821d8c302942321ab43545615423a33a3ed442894170f12430c7fa9344a82f3c9c5d08ff9036a4d34206415f8022057aa07c8cb18fd4df60fe8cbca1ab50dc55e427990e209e43784e41a1aa049c3a587571c8223743ac91d598320d648ce86090b7616e48ea8d0ca3cf0ca40fe8b98a3ab17748e8c1ef007d469694b93eaa33b0d64729942f10a6451c3708e56a1ab435446e8126a3333bcc68650d5824e1d2c3ac8757183a2b845858485183218249be4f758bae038c5f84e418bf638de2d98c130bda023413549fb813201cc329851519d1274e15a82bb0899270e45a89c3117104be3dd8f74824f04bc0938b2093874754858465ba70a38dc135c63523a218fa093c65b0dfe1b5409387a71385049e32d86ff024e04bc00f89d30b7609ac4fd87cb0ff21fec9778f2115522c9c5698cf10f12479a4e9c9d3274a007a4e9c65b0dfe04bc00f90d50ff21fec9778e4120a618e431a8159029e14744e9807704223b1a86ac12f003e505c720c12f2349196e0978b210cb64674097801f0ff21fec79092ee8cb704bc590919d024e1d8400f87f90ff6503c86a940f025e467400f81270ec2196c3fd87f925de18e48cc81af1a89196e32d87fb0ff24bbc2058e4110a5503e0978ad3161e049c55f8b2720462cb28cec12f16424674832801ea33b)))) (q (q (q (ReplayFast.packedGroup 6 0x4bc40092f7261d04be469812f1129200636a84cd815219fc33d88531ea23624317904688e75404383854700ed07e66ea8aee82472a2c5478ff5151102a61de81231196196496292f710022c940fc85b90b7650e423985bb015218cc31484cc81530e8414381f5221602a419e44cd8b7213342dd863b02aa0c5c9e3858b00ee0a041cc83a326b907e696283bd164a4bdc0fc847387b2523a0fcc853258a048c5fd83bd25ee232c239943903f207dc1d0834526e20cf2239d34b08e6069c31a52c5877a048c4658d89258a21442dd9439051a4edc1ec94e90a461e1c3e58e4b163a2be4574891116254ffe9ff8acca76f16eca1c8ff906b208bc2ee87631eb94b166c48e5328720574a3b863f0a4653a2091c12307b20ef49db82108247048c9d7947728a24b12091d3b702460ef41ec8211a5ee5242091d481276e200432c85b9099a32ec09181550c664c9c18b93c70b1601dc249828104220e6415f9130862f4fac18b937186ca3592993c5b926d65412091ccbb0c76402c1d09327050e07c40fa801322164dc419e85690202048c817548199764edc5be948110a54b165be88530dae4b129dbc6d52a12195c9d7901d27820a149db862b0741542636a8cbb20a6136ca8481550c664074a215509a0a632ec36a86590c76148c8235507a1a2107a823d5072416411aa83c11f2a0b00f418b5503a25e0e7aa80c70b057a1c1a465c8cb16354c7698e815b28ee047c048531d812e026498e54ff86f2392232cc15b08020e848059477275e51ec04881f51ff10ef6469865519b219641de83c72402152c5bf86c10d763f8430481daa9fb100c45c4d159446214c68a9268a9f72cac3c58b12a9f301cc03887c8a9ef0b9c3c354f593e228c45348b54a9e727a45148a6116a91f162a887c4a9e3010401e85f6a9c703e41b294e31d450c1618294e1846609d2780cb1b1e022c42a67d4e1073d3bce420883705ba0c4237dc5b310a63bcc1ac86fb1a1a07cca6c86d7285e2e8c07094cea9df0c1413a4c5386e2314aa76cba1183e2fc2a75cd53062937b61b18deca2f718fc8bd8638a04f14142349026a2cf0ffc8b354e987fe100488754e78b6617b40468634a9cb0b7413a4c6d81f231b224dc54f093544de15d91369de73bcc07c83651d461a2c9059146a097412c32c54e3983e0d02a6cc03d007e0d02a68c6c923cd4bfe10c92fea8572b54a158b28a99f0c941cf4b6996d201da5c0c7c90dfa2e02823cf511b12411a6eec7b31bb9532603980710f89530636a8213188552ee038821b172152e68a489caa9670dc4a5054ad8ea60dbc8ef54a1a27e4504195821b01be01da4d3c6d50f4e269ca4dc70d02121c226d6cd5322e236b2a4bd00b052151e617d8aaca8eb0d8c72453b589564ed2a38c74b1ea551b6349946b880e22e2a2ec59f10a504be0979200a8970bcc40c46598cb22242669c40719a544b6896815d212d334e0ad811f012e1a4c669931d8a4a5162896c7fb051644b437085250f0d454e4f584b0a2170cfc8a98344a133229c45183d90f9639c26c4c6e11b113dbe1b2860b1edd37561048aec94870dac4708fb5252e1a8e19e86a322164c72149ce19268d09e6286867d0cc60a4c55c8ac31baa09e484c8a43289546661ac946a948714346ea867b0e96290c8cc8aba9bab143433e867b0cc6375455c8ab315824354a2e8a438eae51b2149c293148509e6469827885270a4c28686632846507aa37c753200551b646e86050b36219c899900c8527143433e942306b22c9414984db1eba1772a35c605142d508e46e92c78e9629aa521ca43159a4b1c6ea8b1aa58f2c24286867f0cf635d48b587890f162c5c58a88dd258d290e5218dd591a6195444a901316fe46e4286867f06b2305c2ee8dd4a58f1f9c963513590da21c45984a438a1a198c89a941f14854ffe9ff8aca9487143433e8b3116262cac5218605180e508c59251358a1a19f433188dd14d636a43ab91d522694b1e96391d4a8cf1d548ef4f538daa3d4aa2fc2191b014af61b092bc86eb0dd43ae8866a8bb344c558544b9a4a2af29dfcaf11a262b82637c8dd0eae166c63752c7860a4b1a6eac63d1baa42324ddc011002a004c4dd52c78eb220e27f5c309042e3faa958c607039e1afa718c6070b3638c289ad367277d3c267b691349a5349cc69445dd8b66177237dc0171e111be637d86f8a48f1024958522983724b1a8edc3cb23b545462d19246992b2034a254bc3878245423dcc8d70f722f1c9144a0b91b6282c64a8bc2a7d31fcc46488b50cfa1b6c34388b70372307c39a8d5b05c21e1c9a68547236d48766c6921ca18b21a48624fff814e3ffa917c86d245d44d64369134a31b05748c6539d9fc24fa2162c0a50589248668589209a530db46944e5f9cbe4e728afc66f22bd455e3559156a8231a9ca0846f98da61be28d2c35323495156052946aa07f009481f5407812e501a887c015221d4ac63ff92b0a58f025c963526d831249b28c4c6a92311219646f8864a3cb01d48f24fdf8d2a3f7a004c28d0011089e3688226936300544d851f98d5247e291fc67f247d2d7e1748b5e968b4dac5a2536380ea4d8a9ccc1b927314b6600d92d8a4930d5c924524790d6491a8e2c0132389474e34691d29dd708fc775512d8ff644b2790c6891e41091e1848246a8971c44a25544f90a2) (ReplayFast.packedGroup 6 0x3b1e10d8ec6a4d32c2456e88f115d90c2e185821504ed48a63208e5e90632fac03b889705761c22346c68d0136131c94c8830a293102c60f51338da647546c98707299211ca88ec6dd0dbe02425a1c6dd1686005267dc1cd19f540ae25c84fea05309ac294917b00e645d27c0c2350e653b5e2358dc49cd31b744294831a2f251a4a2188309b5f35941a24d9587b237e2672d4eb1fd25392348c691184d32663fb911c990f1fd48384c4d846e0d8c80a8dd298174754235921e975f49a45114a438f121c1c9a54a1f8fee1e1a27dcc0b025d0ef61b88a1e825f02a41de812f0dbe1b6c27d815b0372200227dc0a909f628ae39f926e90bb08fc39944fb815204bc27d87210e8e1b4c8e78d9489f702a409786db0dbe1b741de86790cf613ec264885d183e5204399485d90ba47b4399809305be313242ed3f505c636ba27dc0a9077a04bc42e84fb0da61b6c36f86dd0c0a218c515804122923b0489985089457141c27f803b194645224d8c73f175d200604b8bc4885f3264009412f877a19fc21783bd0cf604ba217c3bd015210bc39f84f71002326400981b9036e3742400c0a9077a10bc39f84f710021f8475d867f29ce290c8f6480181520ef421792290e7e13dca73880128f6004434d8c4c90031cfc27b80150fda28ac46e885d107d13de2bb857b0e5910be1de80a909ee3d44217801b261637bc3178c87012e06e408f88071dae40a47c0442f815226c47a888530b72200421749b189ee0ef405488530b7216cc31789b1190e025c0dc83a1023e07d4403902a990f004c14383a129ce0ba43a284c91cd126c642984f7077a02a49af94e90e8e1ce433f93d7002235ac6ad905728fe00743e589b119e12f16a4b83a094871fdc1458787189a14940204a2b85ba0b64397485d8d3e1a9442e469b85be0b8c39744fb8d361a7442e44f7877a02a47288853047a4daa1dec0a909ee0ef439f8baf11ba1cfc42f86db0dbe1b7442884fb11ba1cfc04d80950fd6164ca3b929106660cd467243bd815213dc36d8851077a13ee6438d94877b0ef405484f70db61b4c36f86dd012a32ec320940489ef02a427d84f70e7e23743f5859323aa20fc41b82b9275e1b0435d863b0c12290ca5249cba8a24eba27bd30f1396006c05484fb14560ef4993873909ee1efc9b88bc5227e510c1ac863b06520cac1078802978b14545e25371a75e18a4140839f05764faa993c9cb01524dc427d530faa12272a5fdc4c7230128aea8285230fea4d4c9b593af0c6913ee05484fb0e7e23745158bfb00363264009815b22f616cc42e86050992336a5fdc0a909f61cfca854a2b91ba1cfc3f08ebb23ee520c5fd85b3145547de14287a50f0128ae42e8605099113eea7885b3264e006c51580a9261e1d1426491f7273a393404b815b100e13ec1cf539d83de07c49ce8734a3ef0e8c054930f077a28ac39c91f6a61f4c9c51580a9261e5434726809702b6201c1cf81f50e5d54360f781f10e5e4e76a408398a61f53c405485b3264e006c515930f099218144318017227e0f0419091330ca61654726939d1b261422a78d509264f28ac05494f110a528ae05489cb241628aa980c4e30d7928ae98e930093970ef405488530b7216ec8e68a2b13961f2c6a185b90b760244993550ba9d2214a643c15d190e32eaa82c5232a09542698580a8aa0b1fd45c5550185020e7a681c4c308e9321e6818c86a9e316e42dd842ea9d316e42dd947aa9cf487c60f8b870e5d4636a67918ca9030ba4403547b807e01043984b4389862d0aa21c5750ae23372a1cc015002653c29f5c23d19154ede6918ae0a6e308f4887530f8e621cb41738806a60339c43fb80129daf1cbc11d81f51dae47b27c0c7351f0207d476b52e186c6374a90fc7311fd21cb28eac5750ae21cb2887c72f0af21cc2885c49124012e5631d8d990a864c02286c371172902a6054867d1816143282cc407080a36b2605c40320b11bee46e8759243d02a605486790a1a16cc2fd918110a611bc6058c070df5302e33c850d0b6646042fd94e7011a194c32b93af0c7e44fc0ae9429041e010250bd2e11c321e0a13ccb1d15d22cac6878b12815302a413c465981c20e7a18bc2d7073108460918a92815302a4302821111ba302a108d30f0152181463083590cb2285c18b83d929d2163c108867b06b246746c4852310a216ec2ee936b28860a348ea8329073e0cac0f786291742046435e4317815218141ac8863142e318419e833f221644fc1df86530b2a027c6c0832d01e20464817867b221e4fac18b848b0a321efca614317812e026c1458d890742057418b46598cfe1962987c0a9258b18146034dd58dae1b640494daf989a024a68ac6d70db202525a2cdaf168a123404a4a4391ba0c349d786c10882217a054c0a911ba290c6ea8d14a3ab44fc1c9912f0a8e18ea885c39b073205540ae8ba32851412e1458dd69a2b305c8ea83590bba343442981f31a29411e18882ad056e0e626eac0a91aff23746d44bfba75e51ea521d423015302a413cc50d04f219ec33f8a4291972adc55c8ac3157a3fd456046a383ae0632097c8e11f6a0fb41af86a2815304bc054869d0d363062266c6d5050a40743c2412f8152198c0978b25287a234c1e18894825f04bc054867b1b122004a7484cd1afe1b8c8a494389003234c825412f8152)) (q (ReplayFast.packedGroup 6 0x276a348cd713aa28545268ac115664cbc55c91c1013a063c96487cb03222d148308879108e212c8248bb111e223b467c898924692d161a68b4490f34ed40c891c1031e293450a89d520c2356c4218bb12a4e1e4443c95289ab747040c78a4d142a275444d9049109e23a4368899911ce4e5c0728b44813b293450a89d511360f6445e87cb0ff647040c78d5b10862ec438c82d10139356e0c89049044223a44768955133226241f5808705e641ec91a4cd79bf610246ad4b958cfa44b45ca4b8d8cfa304c53b85f90d56414c265413d9332251c493884f0d9e1b444738ecb03323c5409e932a96ff14f429f8cec93a31cf480141598c9a23b2095cb210cfa4e9409589d102b22dfc33e88b5245215bc2ba80990cfa4c8c9dc86c093a304ac66b89bf8d264c7a346c67d274a1a4c6b54159825619f4a7e412b96fe21d466b867d119a234409585b31baa26fc9b08db702b249bc9bb896b0d564e14440857128fa4d2a0acc5b30cfa1a349bb9439035e056453b8dd1256926fe6ea85b30cfa056c4df937692d719f44b58e36937f19f4a26412b91a223345bf887519ae19f444d860f02564d844f88a69163e2aec5788acf1b6e4d744df8127162a352411090491e123db432088ed133226245c680990aaa41ec2c28dcd154a27446ca92ce9b9b19f4a8b4b8d900a4b2498f49bf919a21d49b088d1159e36dc9ae89bf246e0d2c5c68aa4937f2aec4f888d1159e233458f8a691b6e21d49b088811afa4d2c3c5879104423c24482893f12761b4c38888d1159e233458f8d0b256e3d442dc8aa5137e0bec96781dd07b6081c7704dc195320d3c54042f185e2243260dc0990da6214c7a8936b0426510c7784b45a38254d453f46ff824a370440b412b91a22dfc33e86ff18362c54567812b068e0d2c69c840316ce2a9410f822f28ee1f2c055936b012a3684585412b95e2233458f85a111a22b3c53489f10aaa21d433e889b0c1e2d146e6934b0f161e4c3c8887721e221e42e3812b120a23a44ba899916ce41ec3e593b5091104ae0688acf110a05ac546812b06da475a6e6c843013219f42018b6728ee1f2c38c8cf1043e2a9469c834506c204025a2caf1119a2c7c4688acf14d228c44f8855510ea19f444d860f044235f482488e911da26644c4840316ce51dc3e58dcd0f124d2c68a907b15c216144e88755168941ee6898cd921bd37361108dcd2a4e344c0d090dea0931e4483d4dcd9ffe205a6d0c6d710a533660d0867498371bfc3fe867d16cd2ea67ff8d869397070c21146ff919a335c33e86ff100a548c98f46ff99ae2dfc98f88750cfa101ca3b911d117a1f2c0ad88d1119a214c4e586ff26964a1c5d44b7f9b422c8c60d8cd70cfa2dfc66c8dcd20924c7a66ccc1b19ae36b433e88b90caa50242ba9323072633625bfcc1b0caa335c33e86912566004466c908d0c762dfc6cc4c1b8cfa22e432a81b1265a2dfc60d52b38cfa1a4445c865519ae51b49c692b2a89b100c5b385750af251349c253938cfa22f41ec92c90da64b4455592cf0746214c2dd936b2886084ca308ef099af19f466b840911714e469c88e0c9da71ffc45a4dd58b6619f431c93eb0d5617b266bccd70b66230c46888cd012e19f42048ed305ce46c46ea95192a2219f4a3e93929bab233458f88cd1186335c33e8409234e3b4c3e582e316b20e8c1738b23236216cc4688acf162a37544218717093a49cca3e8aa5269633c26ead35d1baa214a66bc67d1da60b9c20480970136335a6d0c8c316451a4e3498da0990f1b6c6fd8d5b0816148c71990b9190d54e63a38ce2a51b4eaca14446b88d613228e9d28d22291a3604c85b3098e1a3428a91d2a8931b4c39b872ca87316cc0da81b127d629da9bbc01128713c267b694491e113bc69bb93229ab737ec3f986db0816356a75bd0531de2286a5cac40321a64c746d646ff972a18ec6cc86ff0a8e2f1475b83a0aa6f036c96954d988164afc00894d8aa6b102c66f553390a61c2c109936aaa2f0d548ef92d310a2545aa98c6df144554be10c870e9e9f33c47a792ceaa5b0abc148552b84320db4194552999f21072a93cf6917e6206440b906319f1548e20388bca6df102c90d92bf26dd4ade10c9522971b402411b92d1256e2e32968c23725a1337e07a8cdeaa4b0c6c3565523984608dc85e8cd106aa360408d908f04dd548601c803521b22882a8fc1fd2a3b034485653498dbe08c488752b3a6924acaa8dcae5090a2c3a8d1c6d32345546604d90292836024a8b0c79f0daa4582a8bd2fb0c71406615386f299af40641a285bb19ad406619e90190689545618f8cf911da0e9420e5513874a23b2a88c5b908d645e290ac6d324292f065e0947eaa1f0e8c967550d806a359a80bc7a7202e3bdaa85d12f08993e063a48f80aa132b8c6538b0c905f20bc16b8780a9e3045452254eba17a0132a72c22f068947c611b91f0a7d74fac31f541b8812506aa4bc36100960c12a34c7fb1da55146555878b154d478e89791e2a80b2c4461c8b1aa58310249604217842e09c29f5c57108d645ea937c29724dd390e1b98e42a263084c89853e59df2404c8f14e5b88d6396a9cec4b908e94dc63b0935f809a140a993c6dd0dbe024a1fdc3fb0ff622ea669ccd325dd30de5738af7186e2c42987d0530c6a18e428e814f1c324f92937c1b11179) (ReplayFast.packedGroup 6 0x14cc0b391f49a532af455b8c3b1571349e4378afe99d7500c03b4cd9943633ac976408f8f1a023a66bc8950f5e2f1a669c21b00ed2eb611b8bac894b12842528b4088ab11542574245972e206452982a1048a4a3a659c5b523a20ca2643c89311220f145e34c7d8e8e217a626c6db0e8e313260dd37d0b912e568ea8528971b3954a7b4b4f91ee25fc2d08d010ba6359c00284b096973bbc2e44b458da630bc80483f7170d25ae25c848d0a050c0e06d904281df181c07741d387ee112a077c0ef009631f2077c0f901de074c3ae8a7706e603d45a280d101be04644b5830308ee14142e4496b8b1e16548b883f516950c0e02583730c0e074c0788b4501be0464181875b0eaa03bc0718501093a25ac8c983f90d0e34a2181c3cd06064c5c72b821504ca01dc223848b252e12d471e4b458c0e0dcc0ec8e2694ef027400f496ba1b207e2282c5a30b422baa181c20b079a4c120e9c0f50c0e0dcc025850503a60c0c8b884b501e225aa181c37300960c0a282c60706e6012c06d80df02322d1472b8a770a0a12d48b88303860653825a2c01b12d529de72b848b248a01dc1848a7681df181c1b9804b0e92460c5a280ef22e212f40e985070a0a395c2b7848d204e30ba077c74906e6012c8c1860701de06d40e680911c4e12e406f85070a0a15245a5d245248601da5a2c235060609d212cc2590e61162625e85890a0529de13a8339088d291e04d8097060609d460f844683a70dcc0258e270a0e14140e98549137f491496b807683f307e457c496b807a24f6105822f04e516c62d8884e90f31b4c39d8706905702dc0b88b4e8d67353c37946af8b462c1a349c8d311262244348c65d20251a363698739221e485233ec6d5203a1c3410d82132386151403b4327a80224f209ecb9915c104ae8358b12813b027433e88c901521a4476993e9137d049e9f48aba813b19f4095809d024e1fe45c69409157e2cb445a88d112d62b4a093c09d024e19f409588b511721fec6934127813a230c09e8abf165a2344466812b0cfa20ac66b9469024e4bbc193923f10f10c9e56983a910da2c9c7e38b0e84d7061c9ca413d813a04ac8968cd2813b04ac33e826b227204ac135809d0cfa44a434988b50fc61d4204ec12b04d619f46bb813d013a0c9a32dc21b0e110c9e894868c827b19f42d98e0d27224ddc0da81b10cb502761938b950d5e19f46bb81270c1e44a4349809d1172004c6ba927f027a1684425831b29b20d1c6e646af8cfa444232dcc1314ee18fc2fc808c84d704ac46688d111862d145c6826b157a2ca44b58ad084d704ac5a28523171a196c2aa88c311a2233444d860f04d61acc5638aaf14a227643578acd1e12266483d8ac50b1e38bc24e90d919b23d7a32dc67d0b66196a359c12b168a09ac359896ba2d635243c48641148e21445a546b38d6604ac5a28b8d0cfa2334461826b0d5e049c5c680990cfa1fe44fd8523118623346ad917720e22adc5cb88511a1e07f431a863f15624bec8ab8e6329d51ace0958b45171a19f446688c304d61abc09387f913f6148c55c886d1ab641c458488511c0634fa357c09b171a19f43fc86db190e4d4c9d78c1a84d723445c685231186233456a8cb304d625ac355938484d72e3433e88cd1186234456a8cb3024e1abc46188d115aa2e3404c867d0ff227ec29188cd068e0d345498d5b20e221448bc826b0c6a036c35986ab02611abe46188cd11a22e3433e90d315aa32cc58d8af7024e0f648308d5b16221b243574d5b971a1fe429180990daa136c52393532a6616ec38293af1de11abe4618a3d13fa29d433e8b8d13f6148c3fc855501322334588907110a245e431a80b10c824ebc3578ced053238bc243847f093a511486c81a11ebd32ce5c687f9013619f49c98c86971b148c3fc867d17164daca41863f25da3fca5a2c8c311a22334095867d172a335c0939469171a32cc5798abd165229b451a8b1715a24dbc1d488bd0f961d446ca8d5b10961c6485d8b449b2b0d3466f8a8e9ab70ea4436888121b61e24364887916191d4600a8750996704ac5c6867d28d2230c5ca8cd7024e23446598ad5158e2abc5288a1913b22b346b5886d25921f2c78493b51ab6212ca924d5ba5921684436867d109e1b2456593cf10f12e3633e946919ae16cc5c680ff26ed32ce33e812b28d2230c5ca8cd7024e183c04e8d5b1b2a04f4425884d063637341a3834b17824b2420587cb19660cf25e0d1711aa62f026e6d521075221b48b58f6d209208843c4878b1b9a375493f4dcda86e505c5f98bb1120a24244748943129624341ee921c827b548433e94691136183c6e6834d069604f493f9535150904f61d4886d0b42213c8b582210d8e1b243c4813d14c2400c5244dcdaa420ea4436867d28d2226c3078d4922d60884a1b86410f121e2c8298dcd027a375643c8aec827b3db443685a117e604f26e6cf6d2a4221b4008801324fe25bc2d0813d827a3c226cac67d28d2335c0938d7522d61e243c58b0910f31b5443c4d5b8cfa230c5ca946919ae049c58d8af720ae4b246ad92c90f96102c46185a1147a29d433e87190e2e2d1410f849d044a4ae475b8aab13ce0d545374d5b8d8e1b24588923f10f12d1696487cb0816063c2d0889b0c1e2ec438c881b043e278c680487989b616e42dd93b10e1106468318b7f102d))) (q (q (ReplayFast.packedGroup 6 0x366e0dc8d9aa2e31b4c8ef4d919b221f0a89cc743061e09c2049d297250d024604880950126007283ed1cb10fe47bc57b4e139c260072226d20907e21132721c1d90c0e390a82bc2370e8635aa822c645160d40363f687eb0039402636086bf0b3618327eecfa90bed3e6e3338b048c6f3ccc31b8b3e9e9f12f47304e2590d22cfc47b88ed136a1e54a5f87db10fe35d629b8d869ad71b6c7ee446988d2006c03a854f238532de1ab8ea29893102420591f10039279e968911d046e40245c381b5068126ee04e82e1269a1e1c3d491b69373228c16a88a6934f00743439138934333fc71284dc9327204421249838bf6189a4b7c40b0039249644a865f1c2d1d464548751114d227617d834904a119661958ba30cb1056646981588f4316d42f8475190de1f34580415f86b20caa0acc15f09f605620afc3c3112622542a880eb002e057c70b8077200a03148f2415f80e2062482241598786224c44a855101d641f41598077251a06240f8904481d70f0c449889517662fac3de817f2756084c9e240419d2e11b4398403b9a7a3b6c762401f8d064e4200ec01118924a7a008c01f1aea004c00a8011008245c46a9801d20ae21a401887cb1e1e4c7a00ec01d236235aa00ec01f1aea004c00a80110082354c98f8159003a057c98f9171002a004c6a9801100622ce443789a1134e264a00ed31f0022354c009801522e2007c6ba8cb723da4bbc5e0947f0696260c4b780eb13761d4491a8663181249fc830866f00761f8400e8cf11d3e06446c68f9a8ea3004c00a8011003e35d498f8d53008205663e58f0e81d72f04a3f931f10ea007c6ba8015002600444c1896f22e2354c24280eb0f961f84018801d108a21bc5b68cf10f1a1e3c919899681d74c7c01dc01f1aea00446a98013002a01047874031996e229200fd1711aa632dc00a80110026312494f931f006221a4437887113ce264c4d0801f24fe16cc9bb866311521f343a887a1294e313a00fc0311086312494f801f1a262274478401f93761c4462491ed0022004c00a929f006221bc4c9801f10e2268443489e71782469498f865500761e8446b859b11320f14779403b802600540088c49253e00c443489e710de264c32a91ed25de2f04a3f91a51ad600743e68f4e8063312494f8c0d114e229460280eb02b249fc018871321b500c63888c4923da00440098015253e303445388a5180a03ac0ac927f21ca264c00f87d9130600c43388b3f0ea200ec4b789251376166c806860721b643644dc86d10d9e0394475492598924a7c8f692ef178251fc8d28d6b114a1f646028015002600440188983114e3034075815924fe19c44838933121a25bc90e834b20c23e840e188e905ea108a0accc49253e1f6433180150022004c5e0947f0082260c01891710bea4ddc2fc85fd0b3e16cc4dd89b9109e297c02187130cda22aa075cc49253e00540088013178251fc45287d9114e198c6028c0d0082260c018917102b21c54075927f0bea4ddc2fc85fd0b6626ec4dc8a5f0cda4872075c013002a00448f68bc128fe4694624929f114a056438a884d10961f643e58c0d0ea2301445387110082260c01d896f0062439433890d913262cfc48380bb003e255c4928ea901d648744dd859b0a064a4423b88d719da118482b864d0a21487602188aa82b347b4977884b178251fc8d28d6b0696312494f871b002a004400988a50fb230343a88c05114e1c440208983007625bc018921d24fe418487284a70ce2264c4dd8b3f003e166c28187b908ee415c6768d1702b148768f692ef10962f04a3f91a51ad60d2c624929f0e36213400a80110026229c3318c0d0ea201044c1896f006245c46a985f526ee0d142fc85fd0b6610344dd89b9224a297c250804324ca415c8548d572536078c599882aa34b005400891a497bb0f645ee51c5988a1f5c2b1871c9b5b2f04a3f91ed25de45c46a9834b243a35aa624c013013a297c8e2905722e236b461f8645189147168e2926f91863dfc3488892a43b0d1c90e51c5a38a4c7a0d2c1a5190d490e30e853310fd35862d486671cfa35842e95235a2e2354c65b88a89783090c5e04cd786b609d20d2cb5d19ad04fe09f81bf07ba19a407381a4a45321bc3338d24a43b0fe41a151eda2e2354c5d04b9f8e962e7a8ebc59b0a014706038828523b146c61e7931ea35f22d445b8687270d30262fc8c08a32715242a686c0a2f317ac0db921ea2c70dac7fc8bd9047a3bba8abc3a31aad44b636a8afea23b402426282370e7a1b4c88792d1236251ec6e891af1985444680680991ce6076e35d86c3030a076a869c5790a0d0dd6470860506e942ee85394b892ef297404e8a78829321ac2d18d5710fe171415581710a7a23d4031891d12ee26ac85d80d9000a02dc0a450bb8b46171429e84850f3142364358005016a45447e9855f8abe143a83dc3a72a2541c611e872ea0d746dc3bf5043a3e645c2813ced71fe647548b14ff38dbe4474993809523d93bc642885b929d208f474b4eef9446030c5d74ee190a216e42dd947b04623a5a765d44115ad3ade4c790b49c7b3bbc04e85049c6f1e247024e2f8c8a2bfa706d0a91c0717246eacae7090a2c426e6c64515a9365634285fb0be1071e07a81c701be04b26bbc6830d75356e8e58b311b8e228a525c2331495353e4348d7b1106) (ReplayFast.packedGroup 6 0x180e1b286031d562cd47708a3f1b053b863018b35098e3aac0dc94e29daf4a541fb873107fa0ce493d44478796111a6c1d2b50bd63742671c1b929cd2ebe0fe8fe2900f40343994379900e0de405486092121201e5d7836f01522efc3a38ce314561a8430286ab0bf6013c7709183012218d404e8519100d2ebe1b780a9177e1d1c671809d025e2e542dd86a10d5623846c186388e430d649858baf10a61c848e74b958caa2e52734cb4301212e5697c88d31729390611b8732972b2e540548e410da63d42720c7b9015202745ca812f2a7216ec4488895057e4c849f6942e981701cc6e78ef8972b02a45ca80910b7239a25cac0a9172a027409786df1bde50ec720867b0cfe53b25cad0dd0f7202a404e8547100e1ce43e182bf210d201e4038ed71fe62e5245fc4c51b89201e2ba88072742025c9938c0a8193032404e84fb26cd0326a1e94b9052e22fc06491e129b2484c34454d9a87a100ca5c51e19172309c7698805880e007214bce5916450326a5c943d0f7222fc20194fd116e15ec14b880523c20b8c5ac83a1078e03240b054b99a4e2c92a53c78b1af547ae2d985b724564a3494e811f23d637c2a46d3ff15a908461088a94a06b1e4c81a51918d2a4642946d22b24324a32a3fc7f90ff60072a3ed21b098e3372a3dc0d125a50b8636d82e11e8a11ac50f547796d62c2aa36c48515bd518654d8a9d19562a8aa26c6dd1815511656483df1569033e0678090a88322dc0dc88b481f72ae46da8ab0807b03ec01e543d957621cc57f543995de199c57e4fd79fae2beaa14c2e705b220e27c2d07b1f0a23aa65ac091003a48142468cb4a517076447184509dd734d407c8db91dd537763a68ddc8fe30fe419e87f10d124a2c12081ef1a191fc61fc8c3f060e1fc49718f4308921a9c0c18fbf0f6a126c6c0540f9b4a4ee2a04c86b110618641d18139073910f641d843d106d356e2a8912f1ab50c5e2238317055a0e6218bc31706254b8e18392e2a77331fc79093b8a807076430386c4a8031b4442781e50e354f3e42994692456357a44cc3cd11b622628bcc3d522f14ee6343801c8d2746e4492912f0d2540e629280909b3b450c8948d9d003934dea9c804f11c21b4c1b7821913a209dc15c90389a5f39c491546a98c0634bc1b887530e7234dc07c8d35196e524c8a381f52682307c35492b30be140e610c9038a2e7006c36c9172a763123c03b5397911e2df29bbc8d30d264ddc1ea8beaa7270ad418849818da626029c8d22b10a54e36188883aa70f4e341e983d517d64e1a9c6c8c326ed2ece06f8bb2a70f2f1c7bf4bb386ae0caa33ec0eb0f4e46e45d9800b031619f29bbc893112a1ef45e352f581ba0242271c4e325e91a263438688a6df0384195536186e218247b25353982e0d64535869318c234343808762a657334c1944e998daa1e7c74c5323803611c48e146898d120072615c4c924ba30aa74bc577036e0072533c01b0dbe3a5a4a6c90d129a299a98fc01b002e47443928708a62f1f943f3801ca60b46cc7a452f991a6305a863c01719b6431c2bc8806a5df48ac68552b9835606a41a252b78f9e4be440b52b390a24a6e3c085750f0938ee3fa8e3aa51b21442da85b30f021e1c2a38526a46b0d6432c8328a45716dc2da8090a44306e400e50a186b630c2832c3ff214140be04c809b081900ee17d8d870f1200ea80fc1e50d92190c323824520424a3c37a42458f1e0912348d1b90d2224926c8c91115f52d7e3498609281e419445c8b5f0ff215bc6e7901f205e44bc32e8d90a3cb2b8c5738add1fea2b7a8bccdcf1125426634b801c9ab70e6ca46817f00ed32ee8298cbb0121289e46e943d1eba182446e80a92396229c451909907b21f2c19e833f01e2024437088531bae11c416f877f04821e24724825d144e01cca1483a31c0a356c58d51559cc60cac511820f07ad432e1ac913d04323edc8a38c51020241f62f088529f6f0d648a38097036a09047fc49218da63224384854f2275216e301885b1a821ce468691470e0617844904e03a97e220444186210f2e48825e5c5b9179536c6146839e99f71f641f288a499cb238c8aa45af8d9e16ba63cc42b25010c5618a809719c928be5178b2c94371b7c11d8e6b0e5d16f636e84c50bda1a042f991790bd9126e15e821c87fb13dc90f42658e7a45c212fc6db01361fd42de425990fe2cc20e6d0cb13d1025651d8880807f0d9c8f280db007e48ac048403f807e11b45b2403f8db60d9c01f87f5246a0ca201fd1e501b60344077809518f2407424d86db06ce1e240e6872d0e6a08d41188263007e097c00e934114360f641fe85fd0a0a380c2e4907d0c8a36c457d41cda3ca025463c901d0f121f2c3f987f7003a0d9c19481cd01b603bc36d836703fa082c04888531b12167c8e68259088e0f6467d8fb684b3099412c527f8fea49ae3fb801ca46b1cb412e8734a3e3191457551e586ce0caa8dbc3f100393ede5738d23162133ee4528b070256441a63cc07300e20f2c06f8fb70f910c0e06f92a0812b236c04a425f846a097c67d801c812b0d9c04a8303079a08dc61192872542334408c901504ca1142181c6dd0dbe0c0c63c40c38e5e443c403409581860f346118cd1012603f4105809524d644162da88528187308c94392a1018644128d8c5bb0b7202428d2ce791145)) (q (ReplayFast.packedGroup 6 0x21cc2d48a75147a27f4a9387d1167e545438980610c86500423e452d8f4e2bdc59d8a9301ca039c0718013160a2c6c5d585a90f3e2ca453a8a3d13fa40740b1878924522cc430b881710324ed47c28b3f11d61b4447887170ba214b27c2c2c305e61a249d28ad48a5b2cfc47b8929131e14b230bcb1b175616a453a8a3d0f961f446fc91af167e23dc331868911a224a44c78cab15aa14b46c392c1155514b62c2852d0a6e185c30a887302852cee3d38af700262c1458d879f1652407459d92291662359e468912927712cee0ea81630f122b540818af70b522ca458d8a75147a1b9c5d5922916623e146808d13092a174c071860709562cec555942b1b0e1f4483185851ace262407491e09677012c59d51e192e6246424480d90b91359e68085a9167e359c4b98f1b0b92171c32184889f0b2eac2d48a75147a27f433186692a4e1f2c3e88df916ce2cfc1ec8ac110e61c4c2eb94011ace00140a080b31f0a190c2e3471389561c4c427831b063a23aa8e7c60528e9471e451941f270146ce1f18cf8a31b034485450cb8f4e004c8658789160e2cc432291cb04b145566558adaa1972324848d033134f44a420589a6a10f084c0fd50339192326645c88b70ff61a225c6c6d51932214ca5687ab0f520d64a49913b227a3edc8a380cb21960244a598471206610245c693cea0670a3c8f687f90f0d326680e87a90daa326489f94b306b2333ca49903299331e9c009901d0f521e7c3c486d506b2524c64c913aa0670cac06e90ca99330d648198c991ea32ca45988af7163648a45824c9986b2218c30490cb01ba0cac1d1809492ef2c0454f8a871592116456d413788a204dc22548fb9662371c452468d9ea2394c04843159932289a11dd10f0629064651f8a6f012104969d79304802708ec04e80130f4e1e7c0c59053203a058c3c4868d006e421c0c88af713c22be452c8aef15661f34451812520923db474888a483231e243cf87a7203a058c04e818b002608ec3468037210e183c2d0905317e606445618b3112ee2c748248f6d1e1223b44cc89892122049433a81a10bae437c47d50919ebe344c25688fb8e2a23ea0c8cbf30b4200dc5ff819115722c6c5328fa520923db47568e911b9106462d08bff17e600dc3e68c0d1a4a3da40c888171032068c168890d174e261c47489430b0a0bdc25394010451421e82989f5210d1a3611d809d00261e9c3cf818b20a640740b187890d1a27d451a908794da2ca45958b17157a22046bd83ab0c9a23a467d8af31cd240e67488dc91219054e0a980908d1b1a3404e80130f4e2c6c0c58ab920a640740b186d520923db44f68a65145a027458e8fa520721f4c7568e91114e19c46f78aeea07327b45328a2d013a2c744518e4b1d2237bc3378aee8d1b02743d3818b20a640740b187890d1a27545268ac115861f3445188812092206438e8e4b05462fd47fb468d8f121e7c3d3901d0c1e02740c5868d002629dc3d593af20a61ea48439091110245ac1d1903915ad42463d3809d0316414c3e69091114940e61a99473227a0cac2ee80dd20724fb2848c09d0f121e7c3d3860f0316414c843901d02c6424286ed13d25ea0caa848c3e507ce1f344518817024a029c8248f6d0e3a3fdc01c8bf3122d421e5988a3d14ea371c40b88a3024a1c744528fa507ce245c4869063094e0f42829d1351c9e2b02813c20d282532262f885f70bf2132a11dc6d51bdd004e64490270a461db482980130b66394a009c0130476421a829d0270eda148c644801b0f5646cc2d9823d2429409e64480170f564ebc0c586d5270a409c82987871c0e395484380990cf64de2843c01b2429414e64487f5247e004a813c289143d35b6843801299133224a2b809099131b547a8468d8daa3d443d593af0daa1a3404890530a4a4f5c05487390d36287a346c68d0316407436a814f01521ce4429863321221fd4920910e8d1b1eac9d7901d0daa2df42d980a90e72437431d85230eda409c6b68e950d1a18140f780131912072c98050dd8cfe19ec3169091a3da421e90c8a1e8d1b006c11d868c8317062c80e81550cfe19ec815d065003916ee08f929d1715062e80e81550b76047c6d8818b0c763b86291920a8b7740740aa8bcb0f5632ec7708091225e06242dd918c9dc332ec9b585230c7e05fc0ae80771f160242734c5a117fd31de246902a98d7076430386bc944f00743fa8c768f4317e4635460b867a0b649dc45bf9092211443f85bf0de1176e2a8844b0892061415c807683ef0d040fb9146826f0b6c93040f181ea03c4734412f8c1204bc4648c62825f04bc09b80a916022cac2ed90e515e603e469a860b0cc63aac3d085f510a248ac04684cb0af207d43c38b1e8c1704bc58b80a90ea22caa2edcb2b025e02a458085a3026e2b8c58b83d917e2038c07c8af3094e199c2ed4365965221ac8e3809d160104de305813706ee489209bc60b180e04bc09b88751dc23fcc57983650c1602a45808c630a1a2cac3338a26996332c40fd4ff386ca182c07c8cb7228e31ac9054ee1825e3b840548b009dc304dc744cabd1b072b441dec6451a9104de59488d31d1104be1de83710c1242440289361161a305c4698b2911c22b8c6c1860315e64cf42428ced0b9219140688b01026e04bc0ea91549b074fa458f460386ca03e43018c652455) (q (ReplayFast.packedGroup 6 0x3ec60b8a7f130628ac55e8a4d142a17240b9804308b2332476285831391260e06985c88a1b17ec4c185b51582191455a8c1301f603f407f86df047a1cbc9498aba81f703ec8cc850c9f0b18146284c6191ba00aa286cf85157a02a455a80fb15720d6428683a31aae2b049c388d31586218491485fb156514361ac8f85157a31845578ab101522ad407d8ab9199e4bfc0fe8213152e451c22c8a7f0a1a03e456192291565405e0fe84589f0b508c07d4c6195722ac48208ab3094e02a455a8e0b1a26444c56140fb815203ec5618ab9156a3184558806d156617ec64190d51582234c313903710c131863028c611907237460c4c61a1aa31845604b89879e2aea07dc0fb06b2181487440fb971203ec5608ef1157503ee55b917701f52e2655b80a9156a1ee45608645156212147bd496783b20d74227402d92ce00b4531cf852879259e5609053013a28ea016c02d1de22b0a016ce79005a2adc36a8c83202d00b673c865512ce3be428e9385156600b46768477090a154c2ca8ab092cf1e9c55b87ad0f122114421802d20261bcc5c485c6805b00b44218b52805b190443a89d5149a2114421802d24661bd437887890552265c4378f7f158500b623b84851562190443a89d5149a46e43dc83cf11862af45578ac31cf221bc0168163169a298a016c9970ca21e3c17c8995103e20644b3802ca5332114421928d96a63a0a91fc237068948962b382cb1219080e3c782031a45486e3208f7a9f5348ac69a8cfb04663ea28f6c5a310d6186430a908d0286021428751e187f20a5207bc68501ee30228e8c64f2367035c2e351af81a2033a8a4c64d19da14f46bd50f3a58642ea7eec7d91fb942eea5f90f29b930f8c6e44fed8faa3f761f088a4968b1cf45a28cd4829305248544f9583ea1e027c2c09d26cd3bc64618c99934e326273ac689117136ee36e86df1cad1c7e38f8e2a9a332e6c2444d1584361244a39414b807a052c0674cfb8bfa3aaa269c4d30b890916030824499cf1b2495b482b804620aa65ac09d217508b604e822c81e346c40784cb3a4563f725a1c09d287d28fe4388cfa905f16cc778480185ba20ba2dec157100116d62da85bc8d2f16e45a14161a456339a0a8c7f31a3102460a880908297052c048415782ae024207ec0fd0121036e06d809082bb057404840cd819a0242063c0c70121031606280908197032c04840b18162024200cc01902c1005e00b81608203005c08045b7965232cc55540dd8b6e037434b8695183e28fa06ec5b701ba452451fc33f147e4dd2414caab24ca2b9a06ec8291a8216dc04c809b01ba12eca279299196a36ec10c824081bb16dc06e80fd1a2a214a6fccb2915562b54659c45915cd2e1e3228a9e94132a4c555915915cd26ee6e68ac881bb20a404d8099043e35042db833f1cea30fc2fb927b080612740468b87228e08641948d4101224b4c06e938726ae0f5c53e849305621e0c7f786c70e362c52414c5b7196e03e469a840b081239d4966927b16fa0904a9b80908b6f21442db922b0b6a26ec1a0833f283647441fc840324364b348598cb3227a2f04504882924222dec9ab4bc1897618042fa4829971e124c908870d105246424ddd22b01f23502389d02f081a0ba4946420d841a09bc1388755009d14be2fa85f30d2e1a54946452d837a1af223ec7a7171a14b456a8b1b08fa1c4c0098b050b461e7c2e78b2914ea28f43c48f850c86185c59d85c51b0e207c40b8ae708ee2aac17987cb1b8e1f3c3e687551bf21a0c2978f951376063c47b89a30ced26ee36a8bc1251a26ec2f64f958b1e12ec27f452f8b46190c2e286830a5e3fb430a4df99bf2371a7c2c7a70f3e2ca458d852d08fa2b54009901d02c61e247ca8f85103246bc1ec8df98d0637e28d7c7a70f3e2ca45c68b1b0f1214b440f857f08fa1c4c3d38b2d203a2b548d78423037a1b5434186bd10a64eac109922aa35f0d2c1a68aab1526037c9694fed90e62d9c5604f858f4e1e7c5948ad505f62aac3d48f849f2b2ca45828a75147a27f48e58b311b8e23ec79491b310311c4e3d38ad50f3e2ca40098b0514ea28f44fe901d02c61e2438991cb1662371c47d8f29102e20641f1861719f11c4e2fc87a70f3e2ca456a8013160a29d451e89fd203a058c3c48ae716763e5434187129f2b1f2c3fd87f9102e206400e8581031e33e2389c7a700262c143cf8ae716761ea43c488bd0bfa1c4ca158f85843248e2389c7a715aa2cb4549834d0f3e0f645948f85037e108c17d87129f0b1e9c3cf8b290f9e1f4454983d915aa29d451e89fd203a058c59f88ed214a1164389c71315552cee2d18f948e271e9c201821914f914b63d3879f08fa2c6c009901d0a5a23448e588fb0f3e1e9c6e38b310026472c80e81d716522c1453a8a3d13fa058c3c483d91a4a19b4335881710320bb45fa8b3f0c2e23b417b8aab06ce111a30bc5a30c8614d42e2452d83ae2ca458d852d23962cc46e388fb07b21e246928663102e20642bf82ed2a161b02296cfed22864bc223ec7a70f3e2ca458d8013160a2bdc80e9229166216a453a8a3d13fa058c3c48bab08fa17542eb86630cd24e9456a95270f961f445b38b3f158221cc389447d8f4e2bdc59d8a9301ca039c5c68b2d00262c1458d8bab203a1e7c59481630f1214b41ec91ef07f2100c56a8ac1069a) (ReplayFast.packedGroup 6 0x3e0489c8af10062026404d87eb229a12f42c88cdd1b8a20ec83e88cd260621d45928acf01e22a946e482ada60a0c4415b82ad208e0e7c1ec815d21ca2bfa018cae100622fb425c87410dba487c89c8af110ba2a342cd86071ade13fc23b8d9319da19043228fe115fd35be5f684b90e8244e4578859b0c0e13fc23b8ced263219049fd485d97da12e43a08dc50fd22c9489c8af126061fb43e586dd243e39847c081032156013457f8e4b11460f6433189ef1b2651645ec931880632fb45708741006235bc806885d003935be5f6874119b645ec1a98d6f0b7a4c660c7913915e221d47c080f1154a2fb49828b250fd24b22982ce5f0a7e21f45318acf157624041ef866f01164b0e20e82ef0b1935be1ec840108160ccc5318b251ade1cca8bdcbed0e82336c730913915e20cfc1ec81b9081606c459290e515fe46c48bd5169a01a307c399403195c200c41ab9168a33740348cd801ca2d3181c730833f068208f460f81cf1f7b036c098403180622b82082c67f003900c65f6859b1f022a3424e913915e221d407887410f1200c441b883b11c623341768acf164a16842eb8f5f23a2039c33791490b1a0f84211841d020a531a018ce6117da1f2c3f4872b164a4c0c0184e61a2722bc4730849d1f79398689c8f8117da1d0466d8e6101ea00f40268dc50fd22c940718af117da27bc651847719da43e4320932915fd39865f6874119b63e043c4900d1cc21ccc6e2823f260e0074026914d0b22140c41d88e3062201d48b4513997da1d0425f8cdb258603fc89c52c397da1d0425f8cdb245617e42f94f818f122fb41aa8d99846e47cc3a08dd3249606d400e900d05b60c147c084ef107506a60ad900b178a4ebc6e88fe11b3203d40d485410c1a1af295bcaff0c8a168ca3b50f78d1e1a2c00e4e35907238d4405507d91c6403487b907ca273403445f80fca0fb403400e8307107110be26284c701fe10bc07e4e8f841644e26d6c3611b592cde4288b37245536b607c924a8b1b2c2c3cb94f48233238c2c993c70cf63f3c28a81188a27238ca618fcf023301dc9d78ce481e34d2c3c483471d1e41f408c8db9201a36b465b8bd928660cf457880e3003a08f498384c31b8a144c4678b2521f22bfc08480f08a272c8c7478dad196e2bc49a5907d023236e41a39433003a40345ec833d047a4c1c2618dc501c64adc1d19245076e16342898a6325862f8c59252c38f12220c87c864129aa2bfa6d6d34b02323a3c83e8db9201a1e2494b8dad229a01446908789269641f408c8e8f258636e480692971b5a4c648a683f9164a4bdc1ec8af121ca229c57f866303b24c1298cd24508524c62982cccd061a164c9d78e389b5b41f4471934a9ae311dc72e4119a58641f4747834726961e2408c8cb71a6a39bc0f78d711a6a32dc73781ef258203e46d68429065136b671a935517821d9208cce8f20fa0d1c6dc934b260a233c1fc8c3f067a4adc1e4809f02324b8c6d687ef2305046661f81191cc54ade225844902320c3495b530596462bc497b8b2517e654842d08e69140e4c1482e9300a60b54845788bf31106193c980d2cd16154bc630390cca59b1e5c53490bb1629281e3388a06a58741f4747934b11be305a960d297196d4ade04f8330a0fb2a947478acf06962c849a58fdb91ba305a747caa5151a0d245678a8d154a0d3c59083472696237c7478fdb25824ada7edc3f711be3a3c7ed92c11a1a087404f81f3174241f408052c1945601d4999820f1dde451a95bcff9013e343295ac8e3248a112c22481d7061a01da8c1c689117545363a08591106d444e88981af002d444e22281af003143ce7cb8afe9953234465450e9a5ce3efe7df8688a13f31143eb909ea06f18848794fa3a02a0cf27c2d0d103893a562fe8b349aab1f5c5dd468d8e864532286c66d07c6229a11dc7d9290d049e0cf88a681f7049c38f80fa824f40dc55e80fb156208ec3018a7f0bf62efc54b81270e722f7c4d08aae824f2ac481b8abd156e121411d85fb024e355456088d3183108ee558932f0a1a08ec5b58ab6847700b411d868d26ee2b0211dc02d206e2af428680fb11c2234c5578ac11a7e2adc39c86d31eba29fc0278e9506c608dc11d8c2e9d2b2ac428680fb206e2af469f8ab70e72268454b468da06e2af428680fb1a7e2adc39c8a6a824f03ec346812715851a3607d90e9156e1ce43468ab51d2a2acc2fd8c508d1b3e148748ab701f61ce4363868c9d2b03ec8748ab71092210c33388a30f963e8c74a468d905e2aec193c0130d1a0c9c3844f85a1d22adc07d87391f0943a607d871f15621214424850d0b8943564698690a06f28ac07d468d8db61a32664c359047a0cf45d08b89836a0402390c2f704a9143607d850d0e3f1d147c2450d8a1a1c7c5c48ac08e3f143447080fb06d6019ca9c9431176e191455a85dd0e41143607d8cc90bf6190428690371582191455a85b30cf22fec2f6871f1bdd40de46991b91575143628680fa999303ec6648bbf06de1d1ca9c860911a6013c56091830c8a2ad41bc8e9da3622d92664cab1155e03ec5158abd152e332439c936114fe26861a480430da6268474e845899932a5c5598aaf01f628ac55e802d13aa293450a8ab71992234c4648ac11586193c326917717fa080c9e688ed0faa372459f4cc9956e2a5c559932f090a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ad2241cbed11c61e24187885d03a2075c2418cbf13622b8265fc59b231d26c61ec8bed061e4c0c592861b0f12134402788a50f964d1c2cc859300ee307c123448390ba07445f6830f0c36238c241859b0b26013c00e8a69161626c498180311b2e2c945ab909f297a21544f88bed19ae29dc57f8e03197e445a66bc30f0f1250a466b4cbfa6062c945ab89f11c060f9c55d835b22cd2d5e0188b1489072fb418788e310aa00c43c4884114ee1d6c24149b187460a5242ecbed061e238c42e890386b6113a42ec3d917da0c3c9818b250f1222943e593470b264a5a30dc61b0cc62fb43c4887510ba0a5c57f84830b36181c8748b250233168c32289231146229c4dc8fd30c2a066c2b081190b1921763318bed11c621540188789013a29dc33f867b164a4c0c00e83071a5620e230dc1d917da238c42a80310f1252a4241809d14ee186c1868e3510720ba44b3461b890602749818b25006227c45f693af0d821afc2cc85fd00ee2bc4a908b0b02c616847348a072599120e95b8ae088bf23346d58689116910be17e8422855b2d5c78141a9890619ca08cc0530c96220c0b3861b0c32117c2b0850f14623bf2084c5a301db1214883403181da2bc42178b25260626c459080310b42281a018c78917da00c426881a901da0ab44818aa510ea10bc59280f115e204242079303124620341a98e690b1a017408c8a8d008632fc0fe8e6d04a600dca2a4119855a0d4c3c48bed01da10bc5928af111c64c0c6dc81d920fa4b8c41a801d0232198c33d88a715fe144e1ec949921f104660ec8bed11c61b0432094b4821321d43c48bed006213440d480ed055a240c0788aa515e210bc5929303058621744dc82c90cc6199c0fe8aff06a632fc5468db9003a41f408c85930ae204242894cbf80860ca419683a301a2220c0b7811693630ab44d88bec92071d0c786830f0fda1b746ac485d95e226e43338aff058601ec207892317da20344f88b0b0f2e23b44978989038a43d442e8a8d008632fa42ecbed0f1236e400e8f0702310ab60768af110ea10bc59293030062248c56782ad154a03c46e4885d00f60bbc1f084230116392c68b82d304aa27c4021890290bb39a46e4892310ba16346c9c3b11105248e3ca8b0a90bb372429f8e690d6b08842c6469f8aee15c431a42ad885e03b457881a9006213445f687890e863c343f686dd1ab2132451582ac885f03b457881a917da21d404e829715fe10bc1ec83f908161024201801d0aaa1a7c3f6857721291a7e56785a910ea2a94078885d0cd2175472f819310fa107a217cbed119a2f8a076c1a90d6a03b459288bd248e3f7a076c69f0d6a03b407f8345046e2a94393849d035200c407f8345043e0cfc1a38bed0f1210bc65b8a8c885f010c12a910309bd03b607688690d6a1a7c263849d00622fb4773801d068a0cf416180e3085e03e41a3873f0e862a345908aa50086456426f81151e4a14e45eb892281db21a435a869f098e12740188bed01da3b9c00e8345067a0b0c071842f01f20d1c39f8743151a2c84552804322b2137c60288a7022a14e46ed892382d61632076c69f098a1ad407f8345046e2a946e880b1245621a401888a70cc6248c0ab80ec924721a435a80ff068a08dc552833f068e30140c78bd910bb2b3c72f808b10fa14fc96146b58d3e131c5f6887507b24a5456786b5003a102c2008b25260621743a18aa501e239041778e5f10fa107242ec69f098e1ad400e840b164a4c0c0d881b901fe0f64262803110ba08dc11e8aa5245602c4076c0cf01a203fc0c785cf19f636545468b2122b203b449190a9180a229c4ce867290bb1a7c26386b5003a06c40dc84c503521cbc42886df10b91ad634f929507b206a45f68789012e0b0c11f840907fe0b6c59293031b261ad4720cbed0e8621d40788acf0116397c602887d0a7e541c2c646b5898e1cbc217919b1072214435a85f09b271024986469f8f122fb40d48cdd24561a7c6c98d9b99ba03f419c86dd0e69364e6cd85f70be61a0482a82db00391a7e0d48cdd24561a7c2fb93e117ab1a04342801c8d3f2fb40d487ed154a00c443a80f119ba48ac74a8a8d0d3e2b3c02180e301fe03f408a86dd0e6a3d1410f801d04aa44ac20d851f1aae2bfa2c8ccdd117e03f42c847ed8e86390234fc1a919ba00c45f688750d3e038c07c80fd151a1b747868735154a03c410f83370672010c12a811505da06f4471844e8d3f06a466e922b17da1e242fb85f30d0a1a0434f93e3003906a65f687eb201a06a457880ff0d0a1fb42fb8bd524564a5c6e84bd597da40340d48af10d0a03fc5ea85f715fe48ac6e886450802397a3f6cbed0fd22c9480681a915e203fc3e5872b102a0d120d4cbed14562fb43f48b250b9e40340c793030fda1fac3e5803109a21c445858797146229a445290ab11460f6457f86630cde06a455d83e5174e250c94383e507b221d40c78bed101a2a940789305081e515466f8a8d1adf010c750485da7524fac06890a915fd1646399823f19650ab65678b210b222fb43f5809b164a4c0c6e4885d1e1a443c3968aa5047a130c156485d959e2c842c8809b0dbe1b7442e82ad1549217636e86df10a22fb43f582370e6615dc61180e3088a43e49f58afe8b232fb43f5887501e20d349a48f0d151a1b749838c2280632fb43c48ae10e82) (ReplayFast.packedGroup 6 0x2dd21aec749193d0c4e1fc835d03b2259c22582b7062641d46d14b5f91a243fc73a4b578cca19a45d349f38e9230ba4edc11f1ce254140ad926a936321bc911494f8d36462c41d4923a2b243f4932402b8d1200aa354c6d701f9180e2fd8c6311a6180ca7f936100a2248c9b08c5304ba03e45f886a907b252423b1cb3116262c740958c468c07314c1b886030ec625366368fa892470974464c0a92395076e2b581da918f1f44a0a48659b2e213a42ec2e92765210645a8da30d1120ae95d94411b46007212ec8c904ba3062217c853144642cc063926722890976217825d11922016204840b0d12309c00e442f84ba23242048689085e1ee44028ded06c62d7c42f4805919210bc3dc9352885f0974464909107f210bc07d809d16462b3c1de8afe8c630d24752442f88060976217889b0bf638f430488c904b916360e8844b089e0f24189425d9ff229ac1ac8bf101c636042ea825d03de198c77788bb00ce27ca217d0331f6509a69098e7482331b7407e402b900a22e200fcbed003e2b842178b2100563dbc546402b8206007c5708bed085e2c843ab80310f1200ac08c85ff11ba166c6378867108220dc13490d3101504662178b2117da237408c842f164200c4081801f15c22fb43c487570b361814420886704d24442015c42f16422fb4463801f00562b82217c119159e2d5c0188d9713e2248c5f6880d10ea10bc592809d052e2bfc318885d154a03c4a5e858d0c8a168c6ab8d490b8a171c42782ab11d2249c4d6907f08ae20ac0f18f8313b615843ee41498c8a05222c6c92300f201ec03e858c90bb2fb400f8ae10eb621d42178b25013a2bfc14b81190f12166c4668da7106e1fbc00e86450b46171c06888831cbe0e8c20383991c8e0cba318c87502322b3c2178b25013a0a5c1d8912115fd10be08c8acf10aa2d5c0188d9710d210bc53b909f15fe14348918630885f007c5708bed0b3621a408c8acf16ae00c46cb878910ea10bc078885d213e18c41f190d11c96108c3e5910090bb21a408c8221159d10be08c8acf085e0d3442e8a8c885f090c5ab8119159e21a47ee80311b2e248c5f6880d297a427c21783e310ca1634546805d00a60ec40e0894c885f2d5c08c8acf10d23f744f8892317da203418f808b1b1a23b42c6894f21a210ba432c361003e2b843538bec90bb007c5708bed068e1a9e025893d0b36181c718850908c6036c98381328b571a147f3447b8af2202a00fc47b003e4c0c5928119159e16ac1f188a70cda2bfc3538ed515191ad643e85c48d4f007c59286a71642046456785ab07c62c2c3cb9303069a022c43245ab96ae0464567801f26062c947ee80311b2e355449186b488f7007c9818b250b5600c408c8acf16ae365c4f8892315e2129c7ce884f1e225374a008611161637244878e0b167e02ec4ab88eb0a2211ec230401f8b5600c443a86a7164204645678b571b2e248c5f6809d052e2bfc466801f15e2129c42794dd11e22ec4308890f195621743e580bb0cd222ec2c6950d07b20ec40e0834d083d007e5f688cd23d2007c8c8896e8b5716ac592809d1205184638d82d30e2d16ae0188d9716ae046456785ab0b3e21144918d551fba184444182ab076216341f188a710ca198c67d8a8c8c231a9c5908b570062365c08c8acf0b5635543088aff10fa21147ee94bd0b9e3b54546834d136250dc48b8cbf87c6541a2d5c84500621a9c5908119159e2d5c6cb89f117da203457884a70b5216ac2d68aff013a5374a5e88f10e362c941698b0b1aaa37243cb8ea921762e9c45583b111fa220c022834d206d18464228119159e248c32586111372229c1f1858c93630464567887d006250dc6cb8b57297a27c45f6880d1aaa2c2c453879707c6219481b81c102e63202481c5a315fd21965ab80310d4e2c846cb8119159e0d346aa94bd13e2248c5f6880d14d22c2c47690bb0476253c1f181bf114e465c21146a790ca1a9c7d9486599062fb2353c5cf161600c405485051c5e2daa08cc11916420dac2528b5717da410488693be894b04645908031094a2c940548aff0cce410457844a597da04645908663013a2bfc32285a3161621945b58ae089071a5484c411997da1e2424184a50b363efc3c48bed0062238c252859b0906198c42a8b2526060462252c48317da2b8442e84a5061e120c3318ae110ba4c0c59288a707b2228c3e584a517da238c3c493470d4e240a42ec66316ae02743418aff1a3e2bc2241cbed0906186e471940e8b63238c1878cbe89072fb44718855081e2d5c0188d970f122c949818483154a52f484f84a515c2166c2d8830d1f9e21043e58a771146229438c8aff1362089431880530c963e3c60a45b197da120c2528ae10b3600c49818d97164a2d5c84f861b151a238c42a87890b6218c44d881199146046442e49b190aa1e240d1866d114a217657f87cb14ee20da318c0311b2e2d5ca5e89f1260116c60b1807701ae47442d090a915e22bfc2fc8630894b00c443a80f12606365c5928b57213e52f4552861b151a2fb44718855081e27c4491878909a2010c3b2885d05da0c341838e6d04aa077c11289b1106e1f2c45188a511e21c5c0d1858d00a6129448b8c15063a16c24d8c2a90afe16642c98ec500ee00743778163031e53ca42ec03117da238c3c48841107238d42cc82e906a6)) (q (ReplayFast.packedGroup 6 0x21d4727930323960eec2ae877d1dea32d411693ae8abb21d472793030776472c69b88430f12004c5898d890dc60a342ae86f303fa07ec10f8a7316b61f2c7f487f51c7f02ac58e4a73843e37c46d88c1f0c6654145c58a73163915760098b130aba0fb46f8455d851a1b8c3c4912f16b643047f4855d26a1362643a91cb2606004c72783bb1c32473471f83b9170236240ae4e3f90ea47348e593030026393c1dd8e191c7e209ca4193d705160fbc1cc482780ea209a71fc15d073e0acc5c043bba396195c0aa83bb1b6247344b3422d877208b269bc67f07e24c725b8c6e10a4a429c9e093ae8efb14743be920900ee2fb45b88e3f04591df637086e302ba1df428e9209073d1d8e3c4878b0b622caa135c26b258a09ac3b187531f66237459286d528de2e349b08d369f671d8c6f6826a90bf234c42f476384d61d8c6268b248ec709ac6bf8b1d15d22c4c5958b250ec6343c3498b308ec7234c3b14cb59dea32d264fc04f193d3eb68168b1c9f3b164c9734f21825a04c4303805087f71a0c46883fb1e413e3e46887f320e53c8646891431e4200727c0ce2f11053dd646688418fc621027b8c6c91c5e1e7c671c64515f513de27b8ce296eb1b6c5ba4f6f84ba29e2783cfc514d93c0e62683789dfb3ae43874eed860e238c0ec928b089e44bc9514e75a4563bb2730cd351cde3a8a723c49d21b12fbe98b8b2490af215c04e865520a62b0c32993af1662190410d933317de2b5a42bc09d164a195c9d784cd050a18ac291885707413906007801c9c6b404c19780d10b992dc60ad8b709c0722349154da7879a4cc26c9c2a7251e23a44e4897901ca454c2eb4bed87de4eec28e94da8e3f115c28747138dae036a34fc6cd224d07ce47a8905125623bc22b907e82d350cc0b4833e82db05b40b8811682c30d6c14f833f21ee4a5c34f85f6825f1c7c7d68b51233209ac0548161025e228c62987cd0e2504be135948d01522d440978b01165219146a480fb03e61f2c0ac923507820d64686919d174621445ad41f3914609aa0b0d19904d63eb4a4680a916a2058451a89f514da2a9c5868b0116522c5c79786c90cda19ac32294b1299624346c988e882c3198c8cc826b0152369c0f981610e272fb45844161a33209ac7d680a90f9a3fd457d8645291a352407d835902c23fcc52d88151ff107ce30291991f5a2c6c1ac81610e2603ec7f9804d1a1a296c5d181f31ff2482c591858f0976214c91a85012566153c89f471386b22c441bd9081164612742f685f501f203fc52d87131ff1369e0fc8fd72872199c649cff516092fb67fa878b25d235ea5a8d1cb09f6414a535d0ab15e1270e2ca84910a1123265a88a9c90af4194357c40100390dc64a7878086bf355c5f690a884d709ac5958c8304d62cac3dc8b3111ba0dc42fd8e3d06be02a4583864514d61d2c09585c486bf09ac5158b2a84d70dc45748aad04d62c4c1af88e115ae1abc3048857152a268446446af8d5e0d7c4708b2504d62c4c33e86d506e2270c109870910b20ca436a870d00363dc49c18ef526ad1abe592826b16261b543578b41a362214a357c26b16260d7c47083710d5e314439c8859168223264648ad696832c74406837115d2180c6498af893872c9413590cb162524c649881c286bf30741b88c1704d62c4c1af8ad715d22a5455688c90e722682464ca95155a2ba41ac90171a190d7e71e8af906e22ba460b826b16262edc1af8739163a129c6a089c28cfb234c33e426b964a09ac86a8b3084d71e2c46486e7164a2d046d38d3f0c8a2c1c05486db04d610be1ac8cc9085d09ae373887506e22ab43c588c9168234fc3228b0701522c9436d812b28622b5c67886f70f9607f4667826b1cc5369e07d904126892d0646484fb0ed62c1a226c1d10899232643a8b4086e31c7c7ba88d311921c7c58e91991eea237446988e116262cc456b8b2b1b4e1e2c60181fd11020e8c19483712469369e3c5916b01f536565ad8db096832d047274d1f9cd6202266bc66722dd31be1cc840107fe0072631c09b012e1a625a0c4fb2395039e07380e51681306e0ac8c62982331249434b939fc608dc1b18c9f067a0ad485f49038da6400a0accb1f120605647ae490392062c8c9c4815901922e4c5528bbf0c0a34dc58583791c5e34fa5c9c159271245945678a8d14d228c43e987d50e22032417d834918a218142fd8ae115e2010c6e48089128a3a824ffcc311aca4aa2481c8d314d605660ac89ff172a240a0accc1117260564546463198361bd20accc6327121ce4585874515c21d1c5528b1f109627fc0ac835923ce0e8c1e68acf27a218c2608cc6327121ce458587450e8e27fc5ca80c917262c7c51889f114d22bfc5528ae1151a121442782030b921b2c36680d311de171406b864312092e4e97c89fe86ef0ddc5c949ff98de1ce468f809d16164d2c66b8747163e2c8c59287d50fa613ec07d8c11151a50c44ff4c1189f603ec5708485013a2c945528a6913e228c406480431ab22bc42d98679182246026accd3f0c9a193c7848f6d207134ae32294a69a3f31bc39c825d26962c8c8798b24992b325458e4cd78e8a31be9c48c6384ba2c92629cdc71635311e46981a497db03445f64c27a52e50cc00e4bf18db637ba5f6c3a302bd2dd63f0878092cf259ca6786390c7a15cc00e496782b6) (ReplayFast.packedGroup 6 0x2ef412a425f8696049405280a104aa087c6b54125858204940d6d0d514e10496160825f068e049436d824306960d3c5288a45079a4a848ed8329169a36e45d181ad045a1c8c8ec42c194ea097c1a3805500ae01e403d807d00a60494a7982430142029c21c8a7106960d3c5288a450582181c52a848509c10b066dc81d90db60b043c4878b14da1d04471883525c60144973801d1faa06b472842c19f1e29e443480a5014e220443f83a30652191452e8b652362207c0f782c114d910e602a805700f201ec03e8053024a53cc05280a70e7e3c1a1ddc7cb1ed10c06469892484bf015402b807900f601f4029812529e6029405082551dc6087c0fe82c114da09fc12f832e85bb03fc949427f874609fa160c6db0142029c3f087411e7a1cd213fc0a5014e50dc52883cd1f8a29d212fc32904be034405080a3014e045c522836914a240c452a87411b0e29b212fc0d10f121bbc78b874114da1e2c53a8dff0b99096605183a3079a264c52841258e76295439b82590e7229c41a781251489096653686db014a02840538ee309c207f423b87c10e190496092873914e20d1c1a58a51292636e41168725047a08fc0d6801d065a0cac10d83b7248a0a3c28b8782845b1b6c39a9293068106b636d8725047a08fc06d801d0a421dfa092c49d0e76049452a41a790a648ac23684c90ae2284c12f41258142029c26f4105914a228c0d18105024a2cfc52e90ab14b1049651290ab14410416337866b15d503ce079826b024a1b5458986db14ee2c743638105048608b456183bb140229e4a58836702c21e2c595830f034e2ba40278df31731069e53c8a01077608b456181050486049436a8b130db62c7436394b10ec605864408b970b7e0eb41d5869f251d03ce09286d50dc621443638105034e096485381ad01e605820d6c373162638f4077812b0c61049608281a704b2429c116812504fe0854789851d248a06b213fc259034e04948d890d7020a0d9c8538443253e4eec28e924506620c0497a8076824b04140d38259045a082c092843904fd049610583670aba0f24092859f2166526ca0c80ef01a204ac2e4427fa7f239ac94f4105834e0964853822d020a0b0416e877f0f021474291827f03e24cca13fd245236209fa16ed0a716561b1c42886d50dc643045898443253e4dcc9f692f50a3a01dc922830105af07f497242c185ae2c741168105165609640d38bd1087220247f486a305821b54371877727da4dca160c2d7020a08b40d3825917a210e440482dd05c6429c5a1851d248a196c1608e6b0359196e135822d020a2cac16b81a704b22f4421c8b430a3a491440482e31fd229dc58e90a703fa196c3b98b13072e06b23b9c1fd05ae04145958c031639196e843865a8d470b8c42891b1269e421c0fe865b98062c4a21cc523218219ec31d885113f64bec789937e85af069c1168ac3155a041459586db1c660b5c3fb801d031e10e442987cb1402290453c859f236216cc57c8f0905e21e2c589931f210d0bc640c86ff05e110e60d38e3305ae1fdc00e82590ef61df216bc1a704d6041412c843905ad09fe221929f04fe06b2221d40b0cfe18e221cc6db0efe14743c08e3310a646c43168ed1243207c40fa80770ee6526c51b873524da13b476442d78db6069c3bf851d0f02096416b8ba326650b5e3bf851d248a1e048538709072e07c40d6c07725ea054c351410585ae1b6c0d387e10efe14743c08e3304b2429c9228105061a3b4413f91b1003a4e6498781ad1ab9041616b81a7020a1f8436d877f0a3a4e8a16bc65b034e0964853826b045a29dc08287e705ae14742918077248a1dcc94f9289262e0c1c0a9832b1072110c0c642d79e924a2498b91c30f061b5414782d71746288c41c8439065d1f9e8d892890ee614743bed32d26522f623b9c077248a053c0e4818c820b09ac0d38259045a0344082859f236216cc2e4928908ee238c33f81d11fb251cc8044105a14e4fb428e852300ee200c97a86392512025c082465b84d608b453b81a704b2429c03a830d248a3acc8d8839726e64fb406285230c7204143f388e310710e5e36a865a84b30eec12c8641034e220c1d183968d633e0c1118c350aca12ba2eec6db209d0e5e9d788e3061a33341c8c1d10d624c5c9a342b986d24a2a12cc8571626190415c41a787761e240d38258857334fc595425984d609643d287a31c320ae42d994730722238c0eb90090cfe19ec00e42b984b238643d282b90a460e44092929e87230c1c1e588e303ae333215cc2591c320f2c31e8f4902f2238c860801d060e333212cc875045a0d4c15c90c104b20e4415e83c906510e461a980130f920494039806525f600748ba829f14450ae61a9801316262cac3c4822d077621d442891b10bba36e444083a3065207f415e81ef18061f2419e8b1d0a3a42e4728929684b30d4c00990c10c7a18e45c092970a3a0f2415c8df7299908b6116825910a21b8437187710ee60574a81863c84b308b43c483bb04b20a2c1f78deb07310966116877d236209646ad94db1976147431e93d702b909663be91b1045a1e241dd887507e24a7c29188270f0e0e441cb89670c820962413d1b11166209ca41477d851a0fb483c455d841630b2116c22d0dc64cd477a8bed07e2148c94f422d845a46c45b893af02ba32d487389668777))) (q (q (ReplayFast.packedGroup 6 0x308453844399fea29b21ddc12514920284538874706c62efc63e860911c2181446e804f17250dce7028cad1c950c7e2c9801c80832144020402b919a117c6d587ef00550c0e048807684ff191467641ad86e63f32053c1d906b6181c3aa8e430096389c7f580f5138601dc0c38189148e00742c78e7318d502960538a6c814304945248355014a0282051c4bb1b0217b4105922a814329140928a49035a0284051827f14c24b4c068811684ff29140928a4906aa06b405080a3022e034419581ad024a29241aa83a304fe29b418f830284bf08dc9438c230e86312469a90a314ce1b7498340a7814e3da20d6c347035a29141a68a5104be0c7c7b48a6c863f097c0928a4911c6503c18f8a7914ea0f341dd44118fd6024a1e6c86911c60c3c45288a307b22fe495a844903a20e8c98b8e05094a1d3c62043bb91c60494524940f14f20c7c53a8869061e097c45283d9256a11242cc83a31c6e20f212fc1251492097c53687cb1bc6295403e807b00f2015c02980551e2e11dc5348ffb090a53ca18fc8e3061e369c1e68215199a2f1c0eb8c0f1131097e0928a490f96097c0538a7884bf23441fc8a4b230506b61a380a4814f1f2c0928a490142029c3e68a6914ca08dc36d8735185e12743a48f3a814b0494524894d035a029418f8a6104be45cc38991de84bf0494524873d104902960928a49035a03444a68a590b4201f403d807900ae014c02a86070096172423b8ce10c820eeca7980a50eb61d245368ead04be3da43e68a7514f23bc453440a580aa015c03c807b00fa014c0928a490c0e012c1dd94f3014a029c353850914da165440f825f0f123be453a43bb8eaa270c10c92390e1d06b60928a49129a296403e807b00f2015c029805525a653cc18f81ad1cc50c7e52a84851e2d06b610a820b0c0e012c62d813300ee038c98385950916391c280412580f201ec02a807d00a6015ca7a831f14e20eec1a58a51069e29140ec8347088629b44718125076e3152092c31f14e20eec1a78a45024a06b41a58a51079e29d4412860703b2110c53690cd0c82238c1a3841111362934438843907b2514c22544438aba104221cc41100f201ec02a807d00a6015c0928ead088606b418f8a7107760d3c522834b14a2104409288e3104a229c33194a8835b0c7c53883bb069e29141a58a51068e104444d807900f6015403e805300ae049475682431a6a32dc9608e61216e0f640f78a4d035a44d445388a50cc61f3453685fd1f390eee05280a101460eec53a8255043e1c8c3e58a6908722944a1b842307460ea41ec8a4d073639c432d8a5924560d1422286e110a5196e21c8a51082201e403d805500fa014c02b81251d5a1c8c05180a50846228405082550e2a3d7a21cc65b148a0c7c5388ee303fa10e406890c88e7f148400e465b814a028412a821f0cb634d452c465b8822196c1dd8a75024a21a439f88a70cc6028c052842314a2173c3ab473f814a028412a821f0e7d1c8e05280a108220eec53a8255043e392c391873f14891d5e47194a910491cfe1ec835706791c8e03c807b00aa01f40298057024a3ab418f8a7108220eec53a8723276a21a445180a5014209541118ee3140a028c4e28439022a02cc2e888e70e2e24dc36482068e4710441dd8a751c960f6405280a104aa087c52c8d35148a02940508255043e028c4f181148cb7196c20843bb8776028477181fd01460ca4197835701a2045c52246a386a61fc463f868903b24b8a208c41114da29e418f8a710d460d2c1a78a51148a30fc46780f918fe038c67a8a588d4729e405280a10146095410f8d5114a2108c1ec833d068a0d5c07194f0882329e42088a511ace29a2208c31f14e2104453a807900f6015403e805300ae049475680a50142028c053834b1dc6361c12a943708461e2c11183a9040e0fac4aa8936882329e418f8a71014e230c2088a51069650dc1d18d8b1125104602a805700f201ec03e805308210c7e18f8f6e8cb729b42aec12500f201ec02a807d00a6015c7e48eac863f01e403d805500fa014c02b81251d5a0c7c53a87b908873f245364411879e53d218fc31f14da01e403d805500fa014c02b81251d5a0294053881d0f9a3dba18fc31f14a2237c03c807b00aa01f40298057024a3ab45db875714aa4104a6e431f824a0c7c0548a5d1aae0d245228347024a090c1d184110752333c5268443080629e48728a591cc207bc69a431f824a090ca1b831f07460ea41ec8a4d0887333c7fc81ef0482026c16f8c6e824b01f403d807900ae014c02a812529e910e605080a3069e045a1ddc3a3079a0c0ea1b8a50835b0d1c1a58329079a2942092c125035a1b6c05080a71f1e29e4181849d09be295425f8a591c16297442991b120e2029405387cb0fc2207453643038db63aec39683bb14d9097e05280a71f8906b609286db14a20c0c538834b035a298412f8a6d0f3e3b0c0fe8ee284bf02940538ee303fa1f0438441ad835a29d405280a71e0e2944181825f14e10c0e528812506060d1c1a488630c122912181ca51024a06b453a9437063e0e8c1d483d9149a057c7ae80e107350b063cf8b7484b32f1c62741ad835a1ee453680a5014e0b0452884390606207c7b4878904b2224a181c34f148a0c0c1e68e1688730b0446d8a5085831ee453681250db60294050834b1ed2) (ReplayFast.packedGroup 6 0x14c04448f580a623d2484c0531211018e0298062920b014c48248ed80a623b2474c05311d1237e0298ea8919f2a8c5508ff5154d22de0198f2a91672c8c018c03110fd224e303935e91230d045c4833c90cf2e847fc8c171711218e3ad84fe906b34bc42943158e921b6c18a48279c7649aa3e0d1451cad1df61b38bd282270764300811321991d6652b821c8e8b493403b472381b60caa389ca3b11051c2e4bf84b08cb71914580441780a62fcc20b44df99c22bda20bd05d23e906a667e90a88227166c9738eed17a900de36b87a90a363c4a01ac1d925e100ce32d8a3909be28b401980350e2600dc50881a9141a105c50c834d2a42044c068823725a60d546119287145203fc3858a1d097e1d8c92f822d0d024034a4044178e46105c5144723806e284426f8a2d2a421c2c50e8119897e1d241ad8bad2496336c08c4417806e284426f8a2d2a4209561ad89e6835300dc50884df145a36b4a9040819b7201fe8069262807352eca394037aa42196c51c84df145a00dc1a7834b141a286407c92c11a6a026c263823d196500de0298033006e094c0fe82550542137c516807f006a26f401c8a1906a6369c51e807b144a3bac5068113022a035c0688331248a14ac47a8f9280f732e46ab40398e2629040408a1510e200cc01b825303fa137c516803919fe0f7c51a88a5114e1f2c33182ad143a13742428a290da6512439b807a8103014c019803704a607f412a82a10b9e1c4c52084df145a020403f8035137a1d1465b8a0d0226045406b80d1215a28f443487231432105c20d88a71c0a220c6ab853f03511c8e1db87228e8b137c516803700660f641f683ff0802286400e8cff098e28d48068cdd1b3648ac2fb86630d16229c4378a248e470d4c85b91ff17860fb4198833f047a451407e47138e46288426f8a2d0e261df450e47138e4628843898a110e8a196c51c875906960fe450c477d8d062d1c6049231245603fc94147458e4628843a287131422027451285a309be28b401b803304a607f42e285c708ee12140688a290da61c349c3832f0f12312c51e4763897e1d2459b8b468e271c8c51084df145a1c4c3a48c2514611c4e3918a210e8a027451285a3143a1c4c2e24745813a289426f8a2d0c82191451e8683118648ec4488ed318524e3c00e854b03561b02389c4df145a11dc2428cc514511a8e1fc8b5e8627234435183128cb7196ca90470b806600e4782465b8cb628a426f8a2d006600e42fd8c510e8a3c1450e465b86b2137c51685fb1ec9137e3918a2109be196c3888037007252f436386c9146228a45c6871d0f961c2c52087cd0ec51c2e45b88b5269a120a2aecda50905137e51c84df14821c8c510865b1b3a28c226fc72314421574385871324562094508805109be0d2c6908a188e2715743918a210e261a0467d47138e261df450847138e4628842ae80f90bfa3b5467d85ab144a198c00e886f18024af2385c723144215743008ed50e16289426f87c110de28445148825245633ec3318712904b0d84636477d8aba1c8c51084df068e0d2c751929714311c4e32d88a314621f2c3e68a350b361d34807470b868e1c8c51080f90cb61e8438581cf0d0a04d436184ef0be91c2e3918a21196e307c69a455d941a1574508834f09bf196c01b8033007209543858c350e3a0bb451a8a3114521f2c3cf8839107a1d3450e857f09bd1576506803700721c2c51a8713069a28643f8855c8e2700dc0198035007230d4089947b1451196e32d877d11a21c4a3acc34f0eb11df63be865a8fe3086466883670e9e08641878277227a49141e587b317221c3c36b832d0922036c02747e78f66387a32dc65b147a230c46b8a410e1628d23e0c037007230d232dc037007230d450c865b14721c8c51087c114321c8c510803700721f9c04e8a2510d6191444183a9297a1c7450a86c70f962d9c5bb885314621a548f547e780a628a43918a210cb621d450c8037006626f452088e510d21c2c11094bd0d8e2124518879f1bde2f245128a110c8a355c7cb8253179a0e8c7b381fd065e14f468d47c1868e0d341a58a0d129a28423bec8e314691dce5ad828d27291d8e5cf8a348cb7196c12e8a408cb700dc01c88dd0cb51d6665b8a0c80170864005870e8eaf237436a8b8d28e220dc2c984650efd1c8e01a803921b11c4e520870b806e00e4a1a465ba86a28d22aecc351451129612e826a888b1d0464282db17c50b86817840d05d20b82221c237250e0d5461190151b760caa21cc02d147621cc58243bb908621ac38b8afc824b0a341428157029a146c03b40a5813231ba050c7b9160101f67cd8af680f71c2c2318b8e80f31934741405780a600847be804880ab014c010803316a9014e0508a710776014c0548a5c80a701e403d805500fa014c02b83bb1d5a110c52c80a114e2097453c8667014a18146898a54814b0284538825d14f210e40508a71024a29243ac80a488730284538825d14f2111453a807900f6015403e805300ae0eec756812514920d8ca3a886729e6237421c4445814229c41dd80a914ba1ee4536844314b201e403d805500fa014c02b83bb1d5a0284538825d245229e2221c0a114e20494524836308860284538807900f6015403e805300ae0eec75681251492097446988dd0bf629e453a8a6d1c923fd4a7944438142)) (q (ReplayFast.packedGroup 6 0x3e22222c59b0c0e1b0c35d81210c82475c23b92de86fb1d6c35343758e821fa4222929086df2b241b48b05160e472c0648ac903b24b8c1b78adb00a2121469092df15d6141432085c901a23c8407180f50baa007433185931c710dbe56481d9022631ec30390cd15d6141433186411cd2281c82688a71372220c1be8a7086c7249457f43019a8e472a15dc6e30ee5032612e809f81922c045158afd18c22b6c04f836f15f60d64a6840c98cb203ec0648a87182e50c44698ac9160a0ea442c40c98cb209ac07d8fa5019219641b1826b01f62a7c8208c1d159251144698349160a0ea475240c995d60dbc57d809f0cb203ec064826b13ca2ff453a83011609027e32c80fb019209ac1b78afb13ca027c15d8b0520822bac1ba8b010f932ff47d28a7486eb0dbc57d809f05760dd456d904115d6238460b8a8706c62a7c515802f15f90aee1bb809f87460d8c1b7885f0f92216c7fc82bb013d217e32c826b288a2b241b18a9f01424be417d8a87069210723e4c659205e2b241d1836306de4d5c1ac885b17460c9415d8a23013e006c5d0852710ba1f2446e8c190bf6219a3e4c36f15f62c141b18a9f16021f243c58783183633c242dcac904d61964a228363153e1d1c5808ea506922164543474786b223745158c171a1911369a385930b32113400e465986b20dbc1b18aff0cb22b243a38b05153e2bec3ae83c110b6288c3718e53051a223c5ad85fb0f96218446e8db31601216e1b7836315fe1d741d18747064a216485988530db6343242cc36f15f62c140648c1711ba3f1c580475d86560ca45d1839f014a03840bd80170032036a32cc36b076e3914a1886588e8f311c57f40c984d603248e58c471cf1189e3e989bc86c7189c3a3885906c6217a313c85901420dbc57e875d04ba189c30285fb04d6216c56d475d95fa1d7442c88d326c91d763ae8adb10b202841b7825d0bf609ac42dcaeb0f9a364242ccb0506de2bec4bb8b010f16216c57e8859177e181456d804f175e348a4bbc85b14562bf242dc25d04d62c141b78afb1fea35fc58048598df62c0412e826b0c120dbc57d8c17177e234c6498afc8ea72e5c67081fd01a242f2252cb011a1e2bf21bbc3cf15fd0dbe1bb836f11c22b221b7c4a506ee0dbc46e8b008cfb1b643698c6c86df0dbc3a987cd10b50dbe33e836f153e0bec582881d19e23dac29c885890b74d8457e48598cfa2c1444d91cb13ca22945eb8a2c90ab23b450a4753950e0dbc54f837711361d4c8cc8adb008623745808afd0f9a19f48e588a507b20d2422c8cff03fa087c19e885919e249dc57f475386ee2374580873906de2a7c543919913422b6a1b7c40f239e086442d804f10aa08643a9836f04e609dc16c908f199d216e304947490ab3a6457f46f99dee2bfa33ec67d15fd0dde6f692c723320ddc1ac8067182e34340fe897686ef21541bb8cf915f90dde5818be706ee2edc5da885b0df1346e26d8afe8df30dac6a087111f6e1be48a391a90196214a67ccfaf160533d64478e5299a7034c4e44cb992aa250c1144cb594e623a2656cdf915252f465e887f912dd321607e914698ff2e8c3c348b192de22bc458857c97a32f442064c7d8d1222f2636c6d7260e07da3f7c09b0fde4e32634c789177a4d2a62ac20b217931461b692d69897100c6d78b6e98831b6c6204c49949626f2620c7f50f0d30b611e80409853363459f4c258daa1dfa19bc337019d308624e9448982b334c9994c0f90822c8a4b7c40912dd30063868f770e1d2fe636a8f130e190f4648683d097db31a4806917f003903a607488e697c74b3c5504bbd8dc61e12382c54f0e0a4cca5d6c6d70db2036a5d3c7cb25a24e225c6cb8d00391f9e10c83550fce45025c9c1b102fa0e4c0324b8fa27e533a5c6c40117892e2600f887e970338fc5894b778fa2512a46cc28d11b12dd68d8815d0c792d7e115894312a92d5ea4e822111d12d564778954969f455457e437586d60dd4886812e9687239c474430186022bfa178c48517321bc41548a4c82c32434474405380a60582019c03300a60bc259fc0531ecd2cde01980531b2507ce019805303e529e6019805316ad0526029814881cf00cc02980e694ef00cc029908a94eb014c0198d58918f00cc02988c694e7014c019922494e300cc0298c1494db014c01990ba848b014c1224a6980a641ea532c03300a6407a047c053011d18de02980330c6d298601980531c49293e0298033149d297602980331ac129660198053169d295e0198053204129560298d4e94a300cc029921c949b014c9474a4b8066545240dc03300a6206a524c0332a4d291e0298f08948b014ca864a4180a63ac251ec053259528e6019805319f11ab601986ac932f014c4cb43b380a60eca51ac03328a928c6019903e922f014c0198916945b00cc02990c49157014c01988aa9367014c01989b29453014c019922e944b00cc0298e8a944300cc81d406980a600cc0344a1d80a647d24b2c05312c9286601980531cf90b1601982c4939300cc02989c8942b00cc7a04a1180a63e32506c0531fed28160198eb493f700cc77d49e78066014c79949c580a600cc74848f3806623ca475c03311d523be01988ee91cf00cc47349bd8066014c59f49558066014c5d3490d80a600cc48648f78066014c47b49078066014c48340898066) (ReplayFast.packedGroup 6 0x27a4207887504ba2d4413580c91fae338c7e986151aae43941bf8a54825f10bc09790410e8e09741358693019214143228f970f162dac5714867a1562bca349c42f0e8e0974135860902b2180a304c8e101522fa427d943106d61824194813703ae273c9e44609879249141e593af0a3a214c3498ce9012e4cb42c6460391c202a45f4943110ea09745a8826b1a86458a217c747025e21d412e8b5110ce10bc2fd86030c1203240548c130cf216cc2f68bfb17e213149ae83a301fa057c9368a328f63007c56587b116191826322812f0e8e10bc301886710ea09745a88d5726760e8c4299235262a48aa217c8670e8e0974135842f15e62b1c5768b410f163e5c064442f90ce1d1c097842f161a2b8c24286090cb64b7a217c35910ce04bc51583d9067e038c5d080c9015213ec4ce8b41085e2b3a5d0c25d21f209aa5a0c8670e8e04bc12e826b015213ec4ce842f003e05643d84a2b84ba09ac87280c90c1313ec4ce8867025e02a407d8a2b085f01441ac825d168210bc3048c1a94571d1c12e8a2b04d52d061708b41047a3fe2515c15916722b3a433c86726c22372433c86706b235045a048dd8152219e1af80c88e8f23749638c1d11ba305c6d48a2b190617ec3a3835903de2e844338eee983b237460e80970136237460b8da906b253b40808eee984b06243624c1b839e03d409a4c198d022fea603c5a31c1918163c88b1e82cf19142d1887504ba2d4413581671af504be12e887518c21814603812e97bf04ec06c88f312392f4e01380230b952efe0708db0976f2a943c48cf0975f491c24147ff8ffe2ebc45e47ff8ffa1ffc5dad1d300392ebe4b7947d098e48ac5cfcd9b0bed066e3f98b651bf651f491541439b42321205ac0b502ca050a0b3c2ab0c32059c3c486150a66142c45388a31372066c3e58561184a53d25cacb49076e03849e44a7597a6485c6624a6185be09024d0cfa514ed234e0318eb6813f0eb44e2407d813e01f2349d1b10db619ec33f862d1ad9027e4698693172a30642fd825d013e1ee460d8a6b04d517fe8728af080fb01f4630807d134217fc603807d04ba04ba4d0c9a104ba01f44ce812e9343268457b49ab843e3e8a4d0c25d013e2cc403e90ab18a6306c626812e92ef055c1cd46fb88fe1b2c3784327890e190c676407d84ba2d441938b11166227f45738dd512ee027c4d086fb155626ac59494310c062b5457b807d17fa080c67686430c8e23b4511c50d137226f24d5cfdb13411bee4d08b2304ba25dc04f8ae71662313458d86fb00da180c57b46fb8df6268659189a1145631344d581fd144641046564a239646268462683270db610ba4d5c32704ba25dc04f83590b46375499f832c93430d6412e8977013e168c1938dd516222c6c3648630933b3c0c054497781523c0c0548977015226746648e9d1645267612e805106b202a427d860928622c8c36d8b41047a0cf49a082e092ef2fc4591474b8e96070a417c8f7131d1d5e1fa8d9b252e1fd49fa474b920e24ca39cc58500c6263a193c74b0da61ce48cc875709f620bc193475792ee2bdc12e91ef133a1d5c594919915ce1d2c39c8ad507b24b847ae8aab13422a4a3abca2b0e9725dc12e80a9166201f412e8b31164625dc5a880a911463d443e5874b0ead26767d8825d23322b9c58d8977133a2cc403e8d1315ed268e0598a44933b3ec40544977973e25da193c327164525de594919915ce180c2fd8a9312ee1ce45ef8ad528ea268455549778bf651d48cc8603152617ec7da8ad506b234340fe85b6926b07f465648d7a5a6451a0f7c1ef048121862018e7090bf1b5c882485b8f6649c242cc17d222520d68d0880f194d1e664288911094e1f2c61a8781043e32c2353ce851cf22b0a260c4c11bcd0ad61ad823725490ab61b08275a60e0d02139c90912a1093e13982b504e9092635381ed81922c0c1a58b0707c6345c4f28875239608846e4808503da193447a891d11da25ec868841f07522ad448483a308460bb445287cb114e0684331887d15d6090c124875d150e376c0888043049e170c42c8adb0dee213c2cd82ad15f62bf43a68f7110751d762fe80f9196e0d5c69a85f524fa0ca473782130eb909262cf85c119f6044454341ed81922c0c1a583e31a2e27941108aeb114e434420f83a9106a23a44a38663084622940418d7b0f32167c424884d140a33ec5438ddb049e09240f6479993ca23d448e8063135623b44bd89090f9620342e38859209a1e6242cc66315d60324581884b016e242c06c800703ca078c9328adb095e1c6c1568afc906b193457f8d7b0f2a14f457d87738b8a1b54a2e46a781922c0c1a58875239608845838aeb13ca11143318673122e268c4ce82ef1fba0f8449a897d15fa345c452842300c61f2c0e1864d055a35ec56d85391eb5111643a91cb04422c1c4f28901114e228c4dc8ab507b21f2c486844500c214ac89f8aff14c237c457d8659a456136a222c3d910ea472c58389e516ae2bec57f86d51069048607180f915d614140908a9f0eb638c424e85d682432bac28280e30b36181c2228afb1a02175c3a68663093a13fc28384770242358a222c50515d6038c6308b0313ca2034268810321b212744f585d50cc652ac564834b088a233446b8b0723962c14a4e8dc9229208845368a2d120a26cc45288fd008e)))) (q (q (q (ReplayFast.packedGroup 6 0xd1c0648b0313ca1294543834d15920edc1f6806f17d22bf46368b0111c631c2636c6c929621e2c69f8c031102193c15383b2894b040c6308243068e27944a68aeb0a0a129456486b316020df456d848519da48cc3268b51160e52744768d9e894b318407781d9076e01bc56d9077094931860648b03153e0d3c1a58a87062e2b22626c21906520e8c3894c478d92427c5364c1d861e4a2a60cc75504320de48ef4c17a9763bca470cb07119a2382609c3b1082623b429a881e97f705c41d94bf187320e841e3911296f70b8c1739065073221641a24a3b9de22bfa479c1df19711bae02e81c28ac3207440c82a90a7223b2288c8f3126512a68708b7b12dd12664f282a911ea2474476898911d2329437790f10dce2bfc3758b0103fa293450282430b8a1ad42e4884f0c82034405b835f139e239c57581031f3e114c0268adb0bf2166c2ee8afd0a221274254850723ae1264039856111c643349fd93db08824c5c8c4444188761104198456195923ff446682488a23118461c85610a210d7e0648b03160213c444082a913ca23d448e88ed131223a465287890b4228ec5f886eb0b922bfc42781e3016e293447389cf18e62bf43f08f9f15b61d042cd8837119a238c583835f159128ee1548b3e89e313c451d4bf193ca220415486ef167d2fa643a8e591ace472a5f3c6d111dd2e860648b03068e0d2c4a68a9e972b14f42e247738c9a352455a8ba1160e2e546bd8afb0a7a1dcc57f4ba18c9a226c5f385c701a22e825f3c8450b3e21fc3ca8d1b14552e8644d852b227e193403c85c5145614f4701887f09b639625cac7950c9a35ec58346b58dde1ad2057c3a303fa02ba43dc78b01922c0c2df81fd13ca2ccc87784852062329c1d182a70b8a48cc06886cd0d9629344e483310042034c5648369150d1ace0648b030f162bac8b58ab5172a141403c887510f600846788d3f0b8e33b435987cb239611fc4e48b670cc63c6a43dc78b15d645ac55a8b950a0a01e44f28a9f174223a45f383a306aa21ec6708cf30d6521ee43d8b51160e3fb46e48e6912192f9e54f916b156a221c7028b5120892e868b58ab5293a2d445834b958c9e417484246ff8dda1bfa5a8c09d1136100c1aa9167067a374c19f8689043e295407188bd21be1f2c56d871901561b1ca338a2a9683027444d916b20462bfc3c48a2b04321b5438692d310a611dc068859f0b9121b61d4886d01922c0c010888294ab2c7404e8afc94572bec04e8b12939f172491980d8933b21a45ff914902c125b680691a28d371a6c148494f8672405249fc3d907ee0fd445287cb2409240e04492d48f9319243e448e1a32236ac00e848328d50bfe17f8dc091bb2a7c04e8aac90ef14f459f47c990d6490a3d8c64513ca193447647478e22231c4de88170aae0eea304c0c91606008454f864f0c9a279443a878910fa1e4c3c586091c5e23b457d92e90daa17ec10c870d08ee1a4e10c835525a603442e488490a0a1c644a6821f1e3118263c58afb0f1203245818021153e180e39e89028bf720444638195883a065421245d993ca1f2c3f987fb0ff24ba400e8717031e205c40c8557147113c643a91cb1cb223343f1830089ab386498b88371f9e13c403b85170af910be2fc842e87d71b4c16087e1129d081e68b82f5075e0f843a58424810b21a451688e911da2294539892f139500861a582fb0042180c1038085083a4654211887d10f60ea44768cf11b0e24bc4c487cb0ab616142fd90d10326065c82286451a022ad4575837f8d062d9a042c34b05f6081c30180210c8202147b58e9f19e223a4476857f10ee21f44978989084a06f40ca81c307d6228c822864506fe155c2c08f5f15b62bac34185f90d790dfe1bf890c87d7262450a855906ff0b442358584840f0ec4757408585aa0f641a5860305f600841f58085033e06540d1842510fa21ec1d78d87175223a4482893f1276081c02184d506fe17643228cb715d5081e1a582fb19fe095c75082231a1e081a301c7911ae90086010802504ad0fae16a83d90c8a159c044890d12da291c4748793075e38141f5456790ea159c3e787d30aca4ba48228f5f1c5e37ec3418aea8bf70bec0e185b505a611aa2dac80f0ab6220427dc90d075e23a2235c34f1d990c5e0ec8357076e0fb422588e3062d10be25f874119b616d491580fd0be50dfe3228a8686f32eb4196436b8ff6120a1afc34d10d237247348ced121a28b443e89b91c9629cc20e4359904a48aa12ec3530b32164c94b92b482cf36348528b9682bf1434794890c82b33bbca4a4137a3aa11aa054c6df0dba036ca98406780ce02a446e86db161604dc2fd806711ba0d7c06484fb01f61b6c054825d04d61d1c0ac801f10ea2d44301815e826f019c46e835f019213ec07d86db01520de412e826b0e8e056400f887516a23ed43d8813702bf45ac4ec8ad10f922b1a09bc6dd0db6214460c8c130cf240a2097c2f9206902a603386d3015203246ab83a300ce1b5c36c86d325fe0d640fb8e5702bd019e217836b11c204bc03380a901920974135887517ce50c4820874716a2355c7cb83a305560ca410d813703ae01dc295816715e62bbc4f087cd1e5222941ec809f172a03ea0b3c42f06d6238409780670152032412e826b0cce059a097c42f0e8e04bc1bf860916150dfe8208aed0b42) (ReplayFast.packedGroup 6 0x3245818b0713ca229c3a88aff1086472c4348afd1e1e1b6c10f82370efe2a7c3c48b4d0f4e361c967816315f62f34378853512c900462bd83cd00220ddc58340118f96198c8d287cb0cc60f3c00881a515fd004645683e523962c1c69386a70af62dec00881b317ed0f964568ebf160d0f3e8e488a2879b0ba491043778d121fec57f431385d20c0e0dc857b003907162cd874d106d04961458285024a007428b91b50605045e1f791b6815f0f3c58088e3015e503c58340af879e2c041bb84f104ba02bc18783cd268e1d5c83b81d707c902be1bb8039079e2c0412e84f1153e02bc543804d0d6a2bf443d8afb06262bac2828d1d1cd252dc3008adb0e9a045c0e285c908ee3d4c57f41c581a2041c8a790d9248a12744e184911125045e1a9840f0a22243449681c5022a045c07180d103ee453c6ee92448c03010c2538a510a231f646f288a486270ddc1a980af10f62bec6a086b515fa2a1c54f80c9160600e41e78b0109e2103c4f28601190a2b6c686914708a6010c18981fd01c6094c8e88923022a088c06990d10a22071243dc6b515fa0ddc0578a87153e0f3c58084f11e5e532c43d8601127e2b6a43dc9e515d6141468e94b713391ad61bb80af150e2a7c01c83cf160213c420789e50e2221ec57d893f15b6180457585051a3a39a4a5b914906be0b244ce89b31dbe29c21afc9e506be07fc35a86fb166d24fe0578a87153e27942428313199617249198f9f01a6236e4c38989144223b465382a90de921ee1bb80af150e2a7c0648b0306a60f3c58084f10e6e1b4c49081fd10f62b6c4d5926490f71b4c1a9893f1bba4ad23cac3f725690a561878294879b0d9c1e647578746491444085990f124d1a2e0c79511d90f9670c8afe879f0f3c55a83ed0b810f3e1bb83cf160e00e41f28afd10ea472c3ab8e4b114e1f2c57f887b0ce22bac3008adb11b64a1c65b8a9f24aa2a1a46dc6db07ea4a5c94a8e3b19ba366c659487b879e2c1c1bb887523960f9457e8757180a2794090475786a627941ec83e728662f64090855517fa007407f8aea87cb0ddc43a83cf23962c1c4f28ff5181a1f3457d88a303460d4c43d8ab507ca0484337875690f70edc6ef914f062e1f6e07092a88d270d9c53a43cf9ace2bfa1bbc3771609051646d83cf173a051415e8c8e8c03173c434889b06a61a4c57e86010b821f6c55a8b01181a0f943ab4601a49217e41fa929717aa12ec30085ec8fb709741a9833d17b2170495a80ff00ea395457f8073262e1e8c50b93470a2e0b6400e475786f621a460687cd07b20f9c8d2833d122e087c8e2469386a649242fc842f097e18045a385f317aa1d5ca194601a4560d4c8598d4114b607f40f88afb06820cf495785e9252e2bfc11692b3195e2bf22e0cbd91786444c5a4431381922c0c2e0831307f22c1a189c3d90086211401c83131bb6229a2e0c84506a60cf45ec821f01c649948ac81fd01a2170468283308627010c0648b030b4e16944268845081e00e44f283d907da30147258ab502423e2479a8955146a23bc73681df08d502be05788450b3e21242828d3501f232dc10f8db9187e0f6458388a70cc617dc93d849d0e362bf2057c6010d261804057805101920d4c4f2864117d2076418983171a422c1c55a8aeb1cd2281c0908b0111c6097418c8bdd089518060648039015e2b6c5998a9f00a221d44f283a3076e2ad421c87130c82193c1898d21160e2bac7348a0702422c041af825d06320b2433188f71146344c7c340af8c0202bc3ed83a3076e1c4a300c59f0a0a4b0430084bb16691f6e05786939b1e171a057c9e50c822fa41898317249200d45838ab515d62c047348a070241014e242878b10f61bda01cc34701922c0c5d0805315f600e4081834f153e08645a28d8115fa1fc461f8b01160e1f343498aff08ee4f2a01ccba1068e2a1c0578039129a0cb60288d2080732a1c5d0805315f6103c1968ab5068e279401c8243189a0d443f8864d0c9e257c580836f9eda23b201cc50515d602bc56d8ba103b2014c57d8875065a10e455a89e506262c1c7348b33296e281c0908b0111c6097401c890d11ee23a44da83ab2686190436086631a261f6c4514039819228fc4dc8afd0cc61b4c39b831910b600e2057cba100a62bec43a832d08722ad41a389e5014e49241898aeb0a0a2c1c7348a07015e2c04090cfa5121a291a057c1d9006a04843208cf71e41014e5d08875065a10e455a80c9160602bc1a7836f1602238c12e940f160e2a7c18788e310ea0cb421c8ab5068e27941e68de3107e20f456d87430f12332c0298afc879b1f2c1e6436f953e27943c58d3f0c9a193c7b680530b7e2bf434f9287149a0fdc57f8d23062a2b6a057cba110ea0cb421c8ab513ca2a1c6368313160e0dbc580878b1f4a291c2df8881015e348c56d924915d639a4503890c86df103c471836e98db2a1c5d0840f10ea0cb421c8ab5068e090c4a680ef06a22bac2828adb12be121467692330f621e5c1d58880974321d41968439156a0d1c0648b0313ca2b241a5834d153e2a1c5d08aeb0a0a31b457d86b316020df456d848519da48cc3268aff0d3e415c74082f098db08649698a7d06f2318606884a59d721c32196c34701922c0c63084a515f608646ef832d159203441a68a87129a14142e484771ff62bfa252cc6106f6)) (q (ReplayFast.packedGroup 6 0x15c57585050f9a1bfc40b890d1492418c4c381630b0a2fac6c841058c822f1c67080d126c502860578039160a230c58383cd288902561ec80af002202541e69445014102561ec8011012a028645c8b06812b028404a8b05015e0f0ca2240a1812a0d8c5824095815e2b2402b8aeb07b200444f2809507460ec41d783a908262ad405086090c9a04143e58567117628b458341059032015a050c87507b200446768ce115fe03446f8839b07320494050887f1172472a050c47700ae27943c4878b0f222bec47689050daa25d4383870d0efe4ff40fe87cb153e094440e825705a2285426b8d18812b21d400880950e26220ca7e91ca812b015c57f8875015e2b24304864f0c9a220404a88432396176418040579602015c35a8b0680af015c57f408586b233ea02bcb0100ae2bec3cf86d51792028401c80af1602015c57d808515fa2a7c0f684f115923f7411089e504920f641f182c90f964c5c4518f8306be173c2d091491cd24ed429a8105040e25cc47586010912260a1afcaeb122e03fc5b191c4859302bc580805715f602143cf86d50f021dfc7388859024a09041cd834501c60b2457580fd01fe1cfa164c0af1602015c57d808515fa1b5486c8d0123f6377489f4249814200e40578b0100ae2bec0428afd03da13c45648fdd0f3e1b544528d170f96214c3c0828d24562bac6e4853483db2c0405084f1015e2b241108039156a51141d487b0810b1e7c36a87e10e6e415ca2483eb0b3241aa02bcb01014213c401c80af01922c0c56489e50442015c2e785a100f20b24583949d16ae39a46e48a2d049214d445388a515fa0b4c57f8a73010a415c54f846b03d90b260578b0101421b9c0088ac9119a00ac1648ab5003e45aa164c9a7117109266e48a6c83db2a7c56d80a1015e2c0401c80570b4201e42e784f1159208844f2871105fa2c1c0f6949d1cd214d44dc82c906be021202bc0af1602028456489e515d61dcc4708a8700ae2bf42178adb090a092442485c915fe034c82b89fb207a2a7a124cb0115d6015c57e842f15b602840578ac90ee613c41108b99194e2bfc24c905703fe2a7a02bcaeb11c202840578ac90ee62c04278822100221b24124849d00ae2b6c5cc8ca703fa12640ee81ff24562a7c2fb83551b01015e3648aeb11c22a1c05080af15921dcc58084f1007208844f284d1115a226ca4e8b57213e3f7402b42498d922bac4708a87014202bc5648773160213c401c822113ca30d4308893f15b622b444d949d16ae427c02bca2d121a092445380571bb524fe5cc8ca703be1262470c0111a6a33ec07c85fd043e48ac2fa823d21f62bf2050c0a116091ec620f8e05083a220c6c687b1058922b62cd8b07119a02bc56485f911c235dc6a68ab490f71f345fe84a711e21c743688cb89083129c2f1c90d21da22aa2d6c3df181914465b180aa879f11dc816437789da1af21bac3c308850bf62cd88cd06e900460578ac90cc600441e785e310822c1c28884f105fa2bf41bb8afb15d652746e489b90a6b2bac4f28505044226721bbcaeb18423d7a17ec5ad0bc6144427880af1592210458383cf18c62bac1bb80110cc624046e48c45156a26e457f82fd0486411c43d8afb0e9a1e7c29a487b8cc6178c28884f1015e2b244208b07079e31145758dc9137224344f294bf16ad0bf604489510b5a178c54f875b0a2200e40578ac910822c1c406866313ca0d541be8a8712022ad43f38afb293a0bf48008a6c8b5b21045838663015e2b242f1851109e20f3c5758adb114626e46e4880d06ee16b43889287153e21ec543835702d215542f5487b90822c1c33180af1592178c28884f1079e2bac38888a3137237244068f310bd723dc7c345ad95b63de44f28afd169e372c2538c45109216b4071871b043e237c2f583428a232c140578ac910822c1c2f1866312021442420c5e30d6b23344208afe8bc7178c5838689015e2b2458083cf06ee004435a88c3160a1d5c55a8aff10b21ace3598afa90b30a2c36a8dd68eaf02bc5648b4110da2a7a35acb0722522bfa2f1c5e315fa0f3c575866316021f34a1080af15920ddc2828d251f22352c42184ad01c61c64a068f9911ee087c4c783430d6a000c78d8cb90b8e172474f853b0b091ad625684ab13ca237c2f5c355153d178e2f18b0516020f3c57583770022198c2f588510d6a3d7c680849d01c6351439646b590a202bc56483770d6a0f3c57580110cc62a7c17d8901156a3d7c680849d01c61cd410f8251067e07f43a8c35717ee038485646b581922c0c1a59287153d17ae5b28afe8bc721a40578ac916020f3c575866313ca229c5fe91491afa28b229ac8390d4a20ea222cc6f07cb21641d043cf86ee2f543418b07015e2b241f291c9160a198c45183cf07c649cc54f8535068a08fc57e87d7088914d62f585e30bce2bfc42986e127e114468928ab487cb1ee40578ac90d062c1c331851116021a0c5838bd506ee198c29a834507ca2fc229ac21f047e2bf43e688a310861c621f2c28b15fd0dde1bb84090cc602bc5648b0707ca14464808ab487cb0ffc1bb43cfa392229a1bbc1b907b202bc3448a5f1b7a15cc2bb837716022c1c33188a7224a472a1bbc0af15920dec008866306ee0f360578ac901922c0c1a3803906960d345828a9f150e0f0c1948215178e10d457f4377901a) (ReplayFast.packedGroup 6 0x267a1b1c2d114e109d61db832f06560d9c10e4249816623aa0f4c3530679066e915828d256506360718dd08193063471440af851a452a04ac17d002d015e13a86dd257e130c39a4039847a4bba008c0c9160602bc5648039153e015c04a801103d22c144368021156a2bfc124819b06b2472c682424981922c0c02b80af15922a7c0108aff10da2ad404a801113ca2bf41248b0716ce1f2ca3f911506c6087c1d187191086220a1b1c40316b21dbc6f8877921390926434812f0f9a412411088a511463fb442a8e9e83d302bc5648039153e015c04a801114762c1c12483c30eba07a457d836315fa1f346788789189e197c5e3821b225a45b21b1ca3b0072025454f824907860d8a0f4c039153e28ec12483c3012a07a457e836395fe0d6636d8b65245608f41468e3b18dd07a601c8a9f147609241e18b07015e2b2402b80950f9a30ec678849d0f1207a46278c8715fe31bc1cf92b3014a197c355801927e1092655a80c9160602bc564834b00ae0bec04a85cf160e1a9ca2289a100a743442114039812a004405780530072092410c938706aa4b4c0428cd11b0242cc0c383c3067e45148178c88849300e40298afd15f6092457f8057015e3bc458386a7288a3032124c05315fa1b2401c80a18786028466841e98f12313c57f8147850a2f1a050c1fd042a1bcc5e38cc08073014c57e80af1592015c0088b0500722bec8118ff5156a2c1c1aa8b671a721f2c62c403980722b6c3aa912d06aa477a01cc219015e2b2402b8b05007202843c4860915fe1b54386847721e2173421f8882814302bc5648b0522d607a457f86d5028e02820f4c0af1592015c5828053012a1dcc10c881706b209240f48880849302bc5648057160a09248b58ab50022210c8e582970bb22d9a1acc87f108a134c1dd42498c9e0ec44434147956a02543e58aff10a61ea453d922a814302bc5648b0522d62ad410c89c080a70254008876315b60284582805315f6041610c86d3198a27442a7923880a7014c02b40a1812a00443b18adb01422bec2428aff0db604143208bc70cba085471a410580ae02bc5648aff012a173c8dc88c3160e04146278897156a511435383a312022ce44d0819d0f963cdc1c5410595fe1e243d68d2303fa48e2050c2190e7a1be204ac0a1160a041457d80950a56404c575824915fd04160508b05012a14ac8098aeb015e2b2402b878d090e33b429b8d870dee3a1c54f409581422c140648b0315d602bc5648359012a0d2c1a68a9f150e0d8c57f87ad202610d204ac3590f122bac0578ac9020a2bec050809513ca41842098a9f06aa051c37981fd214a265c65e8ce0828f2bac0578ac900ae04142098a9f093214141ac87890dfe02548308afb01422c144f2884310961b343658aff223e230c5838fed1b92241c4aa89bd147224ac49988ef1496051c211441381922c0c57580af1592015c082850506b21e2437f809520c22bec0508b0513ca0bec9678cf11b0e108c1d183cd1086212c36686cb15fe24944618b070faa37244838955137a24ac49988ef1496051e0e180d301ca051c06043cd8de6329c852873886b303245818aeb015e2b2402b810515f6028458280950a0a2794209834706960d341ac8a9f150e1b1c1b18631079a3dfc23f8ab5160e1a9c8368fa51b921a7c42784a592aa0c74477441395d602bc5648057020a2bec0508b05012a279483084130c822f1c6768ce1053211fc4768905125e246c24c8a9f05f6108c5b980d3021a272412b449981422c144118bc6882702bc5648aeb00ae025483080a1160a27947bf8c4f160e1a9c55a906d1f4a3724624435981922c0c57580af1592015c0828afb01422c1404a850506960d3454f8a87079a2ad41b18f7f06b22c1c3538adb20da3e946e48485121a33b4919942c86c719045e38ce107a60d7e0688c5086b302bc56480c916060d2c54f834d150e316c0258057101a0f3455a834701422c147bf8b0716722bfc3e587cd1c522d6c57e88d506b904160508b0501922c0c28280af159204141a3834b069a2a7c54392d304320de406880df17d61292082c0a1160a4e1c583809515d602bc564805713ca41b48308aff0f4e1b540828a39083a0c061d182499e7e19045e38ced08ee3b1a082cdc91f321a9c3e58c4f23822f1a050c0a100ae025401c80af15922bac8ca8875160e472c6e48fed0a69028657f801100ae1d5c55a8b6728fe100c6fd946901922c0c57580af159202545a88cf519be2a7c120950f1895025602b80af1592041458286b30dce032457580af1592015c04a80a10592203408288e5160a1414008875704922ad404382f305aa0b4440e881916ce418c57f86090fe633b457e93b50e3a134c2448e010b090b260cf81a31a0109261248105160a015c04a880d019202bc472875711362b2457580a10a0a182437f89028493025402b880d019202bc08288e5160a2b2457583d9002227946768aff1bf62bf4124878910fe221c3a383af182509260828b0500ae025440680c9015e23943ab8aeb19da11dc57f86d500220f646fd889b0a0a1c3410c8213213a240c4f189ea840f1f34a13887a83db418c40f4105815e02544618b07288a2b241f183e100ae2bac1ec83c317ee041444b878903da2bf49438a9f19e21f2c57f8e710f4e38a424d817b215907b63c480af1592))) (q (q (ReplayFast.packedGroup 6 0x100c3538d3906ae2df434493a516ce00ac0f882810db2007408085e1012a4a0489f86b50a9a1f14386409596de03844464015873202541d0401380260a5c04e92f68027004c008886b239610e400a947f0fe6101c0dc81b3162211f40ab81af8036101c42f885319be119c3868219213a34e41908c4a82af004c008886b239600543f9843928fe101c0dc81b3162211f43fd8157023e06bc1a2833f0482098412d8708835f004c21c91cb002a51fc2038157023e00f20abc0130872472c00a947f035e055c00991cb002a1fe421c801110d61fcca3f8407037206cc588847d1dea1194906870c8373214437186e102ae1aca0d9c1b30372004c008886b239600543f98b1b087251fc203818b00ce004c8e5801110d60e8c00a87f316362cb43f1836528fe063c3fc87cb13fa21cc8e48845108606dc07a80ff23762a4c57b80ab043e36fc5d88ad5282e24340448903128a107c96782290382023c52941b98026004443591cb002a1fcc58d84390f960d1c62c8d388367004c008886b239600543f98b1b087251fc203839b035e062e3e58510802b004c8e584390372005484b8688802b06e400991cb0d060052092c781024a1dfa00ac067037206cc331818b002a004c008886b0872472c42282bf003a00ac6a386a1080a0a2c00786a50f06396c65184950a0213fc3b0826d04c60baa15fc01303721a1c8e541b98026180421c418b802610e48e58b67002610e400a86d50f020a2c34491ca802b004c8e580150872100c42c8c7c802b019c3c48013002221ac21c91cb16220054a7c840316ce351c63e809b012e0a2c83286830d4a2d646eb844527be0afc36d89d7067e01dc58d83570a9e40b49b88dd481e71a246fd4015802610e422f91ca8027027482981b9002a057414686e300261e1c7708dd68027027482981b9002a057414680f30c56004c5de40f3813a414c0dc815b262e0d94189860f002a0574434818b060603cc37188432182007416b8e6a8317056c0aa885703150c4e0dc809d20a600540ae815b02aa0e742bd818b83163bd431983128af706e41ce809d20a6056c98b801502ba1b8c0aa860f060603cc18987890eda18d494e857b13b6347c58d81fd172d0c4e371948521ae01dc00e91371cd503ce04e90530372056c98b801502ba0a343198c690c1e0c0c04e90530372056c98b8365002a0574371884301e621a437981fd11b239ac10f87ff1aa503ce3078303013a414c0dc815b262e0d943e5801502ba210c59880f315ae33c497288dd03fa0802009c013013a414c0dc815b262e1f2c00a815d073a1bf443482bd11b2087c11e8b80802b027482981b902b6055430788430a4a16e43d88303002a2cc42dd86350c4a1f2c98b836516e21e2c18986f114aa11dc3fb86968c4b1b849768b688b77027400a860f20a606e43d883030a4a1b840aa8625214e4f5c1458a1f0f0e2c743e583138f1216e429286e11086208c03b87170a9e3d6200ac60f013a414c0dc87b1060616e429286e10036056c0aa884310d20e7465d90a70f1238641b286f108ee11d472e849d002a30ec1458a1f16350c0e5888869145506e60dc809d060616e4292863d28b6414a0dcc09d060616e4292863d0c822f2c3709053108a0c4c0dc8787051600546b885c4860702748298303073e0a146d891b1275e259a181c303013a414c2dd88690d5e027407946af877e44fc1e0851d057621222ddc09d0ef20c0c8298845227e0f0428e82bb16ea46c4320863f0ee6171c0db91ae8607027482983030a461ddc3bd876d07424d343574303813a414c181863f0c7646c41468bbd225e36c2181c09d20a60c0c2dd8849a75e2dd22a8c34d15290c0e142900b073e0ba415f878510a20c0c31f439d813a414c2a8839d02b9208e42186f108ee33622a8c62b013a414c0ad815516620a343718b8b177a4c5c2a8912f00262ca403b8f5516220af4645821f183e1ffea828c3316351dce1ce809d20a61dcc0ae862b17151dce32b809d20a61dcc14686e31b291dce8d88773013a40ac829439d813a414c1ce87b10b7214943708641108a210c9d785c508ee375466c939d16350e765e5809d20a60e7497693ae873b4ebc9eb8b71050a0afc174839c8f63056c0aa85b90a4a1b840c584cd277601dc7c5801c8ef3027482983ed013a2d2482947738a4619ec31f476390de187a3aec8cd181d1d5e025875b013a166c30386890d861aec28481850a9a19823a5c5c50b8e035c52b474780ce2c8239fcbaf0ffd1c9e04e801080fb419c2118c050a1a1d2a033c06700f91c4e11c8bd48df307c4a9646cf9b8a487c35ac57b0ade1af2359cd3110a51aae2a885450f051a9e0fa83e51bf91a56236872701960d1207dc0fb157d09ae1358b2e8aeb1e143c0857518dd18261a08a5b228d18065b391ca8bb31b8c53d45bd8f020a349c8441b90a62d9436f86dd0b7a03f493d8344866f03e419b922b1ba249f466e433781f23aac2fb84c524fa3a8c1a28dd102520cdc0ab8ee6858b404c5d98cea85370f7c162841b125223b414d8f2c8b330d5c8098bb32655159e36584b28a6b1b643698bad260e0d5c46b45059b023512278ccb712de03e434a8bc089a70d5c2018bb316de444c19f4499920a295c48d89ce887f18c434f847f0d59104e36d82371c76024a1ddc7190e3a1b3c257438b920e) (ReplayFast.packedGroup 6 0x2b9c6ea94d683731b2472988530dc203f42fb87a1093a2b9c41a871683173dd425486b680af120c4b7801d117a03fc0c5402180ae00844b787fd2575015e01088c304d10086010880504d100861448789004222bc39281b90ad61adc1ab840b115e10244b787271a16180c902863d00ae0ce492980c708e2130c08088b104360c942c587448ad722bc392840b081225bc1fc80150f121c9c35b92050e56180c24e856b0fde0ac456a8a9315562b9c2db8edb1e951fbe301873729761fba49ac89101960d02395cd0b0e6a087c11b8333216607f41588828837310244b784c728fa06e439a46b98dbe1b741ab9307249602a2010c2890d720084392c6d30d6d1ae65d78ff1117a469c5da40218512233401046b7803e2c8a010c935047e1a2449a823d2696342c10f9287002a004c3c488bd0ffa1c943958fe914861c2466f846703fa013401e80cd187e06ec35b86b90a0e20a4010887d1cbd20a64148a92926b1c9c49a863d10a524d619e8357113638f41a280e303d24a1c3c4893b15ee340433188bd0bae1fa492b849d269600f43988d0b02021cec49a493b83d2005434ac7270563191472f42898f121b6c3f98781056245fc2048f4505121a545b242b18f121b6c3f9878102a24b2434480f3003a2d9c2b89443237a381c39a82b106660ca249bc78b15962f8c16f45d5875221f45688d3f159503a62d489371276243453c85d5173603a2460c4bf19b639d2113c4af12f625fc475822711ed157632288d6895323042ae84a88e1f1d5438744278c8a168c213494f90960e3a3e3cc1f12d902a636980a88f6f1d044a68341067a47cc34c81b50da61b746dd801d21620cac1ff8d990f8e1edc9ab494d8dbe08f47d146178ab2418c30b8916927f206429c881c8f8f0d5482b91711b32477403b87c707aa110a051c5f917aa028c00e42e59a6a0b9465b493d83aa195c35e41278ce2049c6e540038e36184465c8003148924be5ea8084924b436c56348b3802622ca0d7c6d5035d016e02e805a91f7004c47d460b86a6182a131c84d04c50fae39b83ea911f01d49f241258bb2049234cc335129d071e1ab81c68a6b1b5c29a44cd80e21332307c60f0d3119863078660802f183c00b40198c1e006231ec60f111d149e3078526802318f400846398c72004248dd40b002105760ae801082a7054c008451f8a3e0042315c62b0021053e0a780108c5f18bc008415582aa00420adc15b002118ce31980108c5b18b400846298c52004228cc51900211a3e34780108cff19fc008467b8cf6004233cc6790021195e32b80108cab195400846538ca60042291c52300211a2e34580108a2b145400845258a4a004228ec51d002123968d880108b6716cc00848e190ea004c44148d790ea004c69f48d590de29720f9c02303e5091632291ec80b7016c12246b1800e1ac2423c875237d098e423826287d71e7c1f548b990de288a2b0c0250ac1163604b858c915b1b7c86348938c8a4232443ca6327b9027e1d5809e82bf21bc0af487b85d22f42040c741010120a641484048c6f282420244d390e218da04ec09d09a521b61a78c808fcf1d343f344ff86ae3982073c89309fd000600080e68a1b21bc286486b8f9a50821bec35706f921a636d8a2690bf214499148578dbe4c7a42ac02714ad21260128a4c90570fd48c342c586ae0b12260c6e10981209e3a48c10856b1d2415a482586aa519a411c6dd25591ffe36d88268fc70d4ca4a47dd8fd645323e2c3551279176e89785da8f631cec63b477b8db2409a3bcc7eb1e9d1dde36d8e3a88d3150c234477386ce26fa3b4c73b12d51d9e36d8a1e8ecb0db460c43978f560e5a3b0c8c310551d7e36c908689c748dc3a3446388c6138a3abc1ab18f10c160258607183608dc0258304849f012c3a4824e8c6b18d4008463b8c760042182c7492496093c18290428c7f18fc008435d845e0d0a127c23706ba093c85f8dd28d6b20947d446b38eb6525c466875689d717dc2b584eb09951abe36b86d901f91a9e0098e9a8d2f0b6c1a2406780ce300232dc067145d189603390088c3b019ca8d460d80ce4dc2300c06726490c6603383188b77019c9ad45b980ce48422bdc0671ee514860338a368a23019c472446580ce2aa222fc06713f111160338ad28873019c593440580ce2cb21f2c06715c90e860338af4873b019c306436580ce2a42190c0670ecd0c4e0338b188607019c3af42df80ce2c3a16bc0670ed10afe0338760852f019c3b2429181fe3192136c02719da2782131c6150c3a06748c242618b523c5430c41b3895606cc9da425b8afa148407e4137826e1cb20dcc4832456433c45e41b38c221f7204ac5930d76339426a4015802a027401580950021062e588818b1635055e2ca8502812b4d2c0098d11164500562018015068a02546fe8b5916de0b7c70886f902ae090436988530e1a119c0664157802a361204ac3a31646004c010c09d1f010056201809d002a0f941cc4015813a100c00a809505c600841cd83a316ce198c591868301c602740088013110639ec8f84021802a027409c8403012a0b8c6a38b670cc62c8c008889b002600ac34188d1280e38f43a386190cb62e1c01089ba82031b5c233870c812b2f14148807122250056201809d002a0a1c04a4015a5d6005204ac09d012a03fc9cb4095813a)) (q (ReplayFast.packedGroup 6 0x4e7a57fcc051fda29dc4de85a3167648cc5254ad3890a30147f685a11b9248cc2e48089137a2434047894b14d7348c6538f1d14bb212c7ab89fa9307195444b496d8cd2064e0c98d008ef7168c33589c50db3191c8d946cf91ca214a0c6c01b047a337490a849d205e063486c41798cf21954094c5b30c6903ae0948b1f13e22c945678ae102f22c2c0758b3b01d621bc286846d189e25b43c48beb27123eac0b188190cd628e20bccae102f2168c5b58ee50c82034462790ad0f1207f46914473912e2f1c32f80a481d719e432a85b301d618e41c98155241d0e562c28e9e81d703ac32a85b30d9e225c31a863924020f1c1ca938302b6145428c8d0b003a25ac36c877b064211ca3e1ccb7037105e609486790caa16cc34586350c72151c0bc87c3111e33ec070496d87864bbc8b9821326da0ca45fb94cf07b20cd45ea88a524fa1ef63e5896c8d9f2fac4458afa88f3342c472865501d62fac4458155027b0e6c905867b288618ea094c747164a04f409493891e464e241e1948f07b20e6c535817995a61a2a094c3c3027a05e434581290f121ef45f58845159e05545708b1f15e24f148af81dd25b2223455280d101be33c42e48a8d0faa11e4000915882f3342c31e817908db2f1c4c1821b2a3905e668586d30786313c5f59005012205340bc8bb326da11b41ce86ce82530f0c32a868b0f7a2fac0aa93c517ee07dc44683d90652229c45281290cc61f2c9368cdd0ae218ea09ec3c314ba365c585813d03fa0ca485680d11306313c605835715f9297652e8641178e19549e1812b130603449b183d90bfd29761e18897181629741ab86b915fe0cac4298a6f0c7a031a52ecc0b0786225c0dc8afd065642b444783550666297257fc3570d720ca442988e5129a082c16b4afd94660384802496b91ca25aa094c129073919de1ed8fba87170e2c33b4a19800a116c50c4afb82aa0e6a36fc2d11701106e42986df10a6106c36e83ff080203f494285f695eb1b8428d877e9447147400883619446056c98b424f86c2093a575cc3d06252b9659c8a9f040e2aca56dd46316492b4e0aa8bea94e729cc5924ac9958e0f7c5594799851a37c463783d9150e43945748b130f322c720ddc40103752afe5488ab5a1ca21bc6068aee95534a6c293476383c621221c1c3830ec5039607288d4953f2cac1ef8abc946f107420f81bf146d128e4d88ae915f2128c3328e0895232cac8728af28f0f149c3c34a87a8863102140c0111d8218e2052c2812a02029400b4a7b92022b3a53acaf127a24392539d38914d529be00d90050032025c70880a494bf3eb45894a5d85ae299c10e426f841609ba52dca83069a2b1252bcad706962ab2448cb6515150b6e117889084df08bc537834104de06d416d840c949b1b243e78bba938f068c4e34a43847a224251dc3a32402107420f852b146f070451c4a3591ea2652517c5230c691e963a7952e815b1b5437180ac88a301dca39832b073a3092149c1d708660a4a1c8c6530fde491418687a507221142138c26f04e21d6c02747858a3a1e12513c3b71376003c08b801d02b60e6a511c155143e399c0ae4a1f8a4a1b843bf4a178dc205741cf4a158da6341a504d19309251fee14587fb0f0127e69dd8ef5003a239433f8634899b148c2668ef5139d19ce04386728c4f1f5431349bb8db61fd44dd49e58efe147403b49db8de21bdc36682a71091275e7ba87468ecf007490c87668b3b239431c454b8a9616724e8c07702aa18e24e7c7ef11ca270e29189c18cf618d24dfc51d0c6926ee291877e9357055400849a7992a2caa4d0ce8d21f1267e32385c48907195424148998692226422249838c8241bc32a4713a866260a2f9c5f3068a17d4389922a9307330c19f497384320d5478c496d8da61cd46cd8cdd1e8a32ca4b5c15d0c71259e5e4859b0e9a305a49dd2b9068a1af407f839c847348ac14382390ebd22f634285df0d7922c68068f0d22fe00742c99393107522be1ab94a0900b449c35647fd80ea01c433044cb8bea11b426547f98da61cdc5f647ef8ca6195c03b472b860e0b9c41e47258e6e41f2171c30705c620f2062c01901891be6471815b0cfe074431c85b30c491ade2c9867b0d811a3e9d8815c8d17195462746298b3635a20a7c14f0c7516de33186388b173774a5d92dc8ad70d5c89e84fe89534bbc6858cdb0bd23742241c8e50c6911c60c58638851316cc4298b7d0512533c5c6818b289e18fc25d808c88131244246924521ba305219cc6af1f4d0c962d98d0a8287342c0a1428982ba18a46d041f7873e533c37c41f5812e1be405241b98786452c5fb80e106560cbc1aa8ba283171a3c345801c81cf18d49f38010810b12ac7af405783161e2402b926f26961a0ca344057831600843c4848301ce4d2c02b8d9d0372021465b835701f234d427f81f7115e3e520dcc0e72696120c6b380130e4e06e45b3917703ea1e2c6c141f595960ea488c41b98906039c9a58d9d00261e2439387f928fe22bc88a80ff067e0d5412081ef00361b8c0fa8c890f0a149c039911b22b5039e3c4926e80af120c010818b0e4e4d2c5888b291636015c3fc8b670b4606e45608b1b16221b2459489fd2696004c3c48851256648ac3bf828303e239540ee850b194615c428b85691a6a01dc859816306aa023c15f80e70d5a) (ReplayFast.packedGroup 6 0x4b3c42185ef114e198c43890e515de285454e48718daa1e9c50f85f311ca054c31c4843978e35e2011c053004621c459c88a511522adc421886f0cc619542628b0324d121c602980c90046277459c88a5115221bc438802c93bb21d459c88a510de4a640168655108a277456c906d1f3228d40b18b4d189d28d65248a390f1e224639c881c908b4a644228843090a2db46538b99246619443c78025146921c63318b04898b195436d827b238203aa13dc7f70fea00740ad863b0a3a1db490140238192014c3e6827b00462c242b384c50a1a204e2d98b648acf0d2c1a6881315411316064862700a609ec0118add0f9a2c244f485cf0faa1f4c3e584b3098a131c2b38ab715f62cec5348be3146e204e35a8a888acf1b6c4f485bd10de229c3318337151228ec637828b051a007420089768047173c3e688750046143458786790b6617bc8688cfb0ba2159c1a688908acf108c4e685668ba32d9456f45678fa61f342b3897b12f217422f7c8710059159e40988112342159c65345d191f214342e8842320ce4344047884516591746242881310220bec2708ca72062011406989fa80471f543e989071266243431385cf0f9a1f2c43a85ef0ba20d2c1a68afb0046296c35a8a9a95f7245c57d8a768ba324342e785d113ba2ac44388a771507168c5338a691496107c0b5c64702d6171a2f7c90712662434541834b069a17bc43788a70cc6008c56f833714b5008e2d1848516763b949198023011e070c51c89db08412a0e47b898f121a173c43a85d113ba2b7c36d85bd10de168c4538663066e2a0c5338a37163205d48d94b19811e2792533c5a31d7927962c28a39103d17464ac848513ca168c5d28b3b246623b404790a51a4509ee02980c90fa61f343e5827b13d22b745848aed0db643942de865516022adc31389010cc612cc24e8fb921b218d492080e325e61742259cb0918be3c3c11b82d684f7014c06487cd0f9609ec0c7850d09662c0457782e116ca4a1c47282d7047a299a580c6711b922bee480802c8967143458085bd0db62b7a13dc7d50fa61f343e588750c4e25544ac88fd12fa2c6413d834b069a011457d848509c213744078583039a329c818827d0d9627ec06a865121ca12ca57dcadf153629769438c23036a0b8213dcafb129224345f985a121ca41840478b2d156221c434f8a4b00c2121c13d85c914ba1bc2596c95912722dac6538d230ca21b348528583164f361c1024b1996320d2c1a685ef0b46439456c8aef153a3b9436d8c2f078603449fe45ef8caa16f436d8a8b0bde2a8a58cc90d10ea2c6457dcafb15b12c665f990e520c216f404786c70db6329c56f4ad390e22b4a580c50d031e21d42428b0117e616846e48ced10864a645cc8b2d194d2c0657786db238203ac2f9867b078e055400e828b073d2bee2428959121a27844f285a3167648cc51c88ed011e107410189da93cb121453b884516da4a644a7d2330ca11dc64fd8ca68be72d344f245bda38203ac33f867b003a0a2c1ff8dd6890719e4075c65509061474292920100ee25ac0aa8db08193014c2de8abd153e03243d3917d0daa2ce43e587810efe4e0c79c82af03e22f1c10c8ef9064214749778a90819316f454f8abd15c6014c586848516721f2c064834706960d345538a8f0d6a0b1499e8a910f5a147431886c70efd032643a80530b7a2af454f887115c6301459c8b0d0192173c0758b010a1a19542d981790a3a3be43b8885281d72ce44388ae3114e2c3443a8a3f05960b3c58b906716ca167c2d98b6b0c26253c07540c990e22b8c6028b39161a1214453887515e64cf4548906119da19c4772865501d6034442586c90bd60b2c1678423083a0e3c0de83a3027203222dec0530b7a0f641f183e1247a2f1c58c8d790be508e60cd922b047220242ec45f395c627d443a8b0d090a2bec2f98b27108621144378b6d25322e64a848b2da4660aa44cb4b2791462f5c2b191a08be723dc4c785f30cf216cc67d81b88be72c3459d8587234212740dc80f90bfa17ca57dc87515e64cf48498ced215648cc48389950ca214ac9008afb00ed2c661ec923d178e21d43e588a11ce235e43e58ae3161a1214a6980890bd626a4364902d1a262e643c482a915e61e6c59d8679143e25aa2dec05316321e9c36a8b2110de229454887cb0b792c665968ae310ea2c342428b2716312cb61a5834d154e2a3c1e18435858a197421a4b2795c62c34a6987cb10ea2c9c2e78b0f16021f2c16187d905960b4c5ea8b17083a0cdc1d18a8f08d62a9c11b8777104600746378401051a25da593cae3161a121443a8af315224184676865501d6210c36488a7162e198c24185251f7233744b544839716120a590c6d50f4e133432a898313f214749004b19914a210c4228b6d246603aa587c50d160f19e4582c655160716cc0bc86390a3a05549008e289603121404485eb135240b40b3879b25322cec53b40eb961a2b8c4fa8b992a122d4c8528a4080a703ac5318747164a2b3c5708b1f15764f4445388a51fda523c6028053174e2a941a582fb259e108c83383a521a253d448384810c2e24cc76281c28ba341842e88fa11495014e3a38acf13e22c2c2428ad316022a941a582fb00a62bfa580caf11616121445287cb159e27c411b8dad09c62bfc8688423102620448d08ca7093a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f462a8d3505ae2ab454a8f4d0e6101060958b1316562ba456b8b4b01a202bc0208ac31c7a21cc34f8a6716d619045a580d124662be436d8a0116ca223c31e812519e2206469182f9109104963c4878f011e217c8e189050162142c4778a21093e1182057cae9162638f45b5864102562d2c068923315f21b6c38887cb29a6010409282c323722d94447863d051e069c3c0872d11164ff416b404196ca239411e8c5505ae010202ac02302562cac0298055027207c4057413996262cac5748a01163a297c36480ab0f121e3c3c68b99045623a40fe81df140a547477240af80aa04ac5898ae91c7a2be45a58b6b122203443208b1d027209ec057405582562c4c57487cb29a601541ec8e71019248ac0f88b1d0d9220d424e8e95037108ae91985a30d15032616a8a011c7a2be491982c9149e2434047902c80ab2ba458994d30f9604ac56b80c903e22c7452f87d10d921e243c7878d1022203c41a85d909c212749158e95152a0d348338423037e01520f8c3c306b103260958b1315d22be40648ae9162638f45b5864102562d2c0688af90f9602bc09cc3c3189e2d94856832b0f320d5424d41258fbe293c4d78f630cd2246416640c9963a297c253880f234102be36d91c1098a17cc33f867b005b0f1c0aa94cf0039008e0298023158a00b406483d9015e17bc8be8aaf024a228c09c879d0a0a2b447d283e70cd625544a18b3b07b22764388911d153232dc9778a8105fe07743bd804304561c8209cc5ef024a228c3318aaf07ce2b447d2917d07b21e9c5628ac7215619544c1813927e60c84121820682731b543d386cf1df20f546e8851d22ea18ea092c6d50f4e1f2c76c877f0f024e0c79c8e0703e2069c7a240af80a6008c562802d01920f6436a8b21024a42ac0578ac6824b0494064c6d50f4e03242f788a5114e1f2c76c86630efe1e049c18f39055e07c45e3887121ca4bbc56340c98f4e2c8443790e5114a2b1c3e58ed90bb24bba016cad113b221d45658485027200b414e8aaf1f4a0f9c15088a3066e0e1453385a30cd648cc48680c913890e165638aaf07ce3e9448b8813149a4fca19bcfa5090a16848af8ced2156134c919890d12b219440478fc085430f9c56883d910ea04e424289d91db21f4c450862704922b1c4098a670b46267c4e28203250e2a62124c5a11ef23404772869f04910a7656589dd0059032604788190542348a016c87515a204e424289d90192229460288a71db21f540168aaf066e299c2d1866d16d648cc486861311d2023c1018ca71a46276c425829d07090cde4098ac6805b2b4443a8139114e198c45287d51db21f2c60280c9158e12144ec84c5066e168c3368a811dca48cc4de890d01a600b209cc86f108903262428ad113b221d42d0915f21ca3b949198845114a229c5038ed90faa189c331890d129213140478a6b155d008e02980c900460f641f183df07c204e42418a3b22fa2ac457286eb0e22141619086b506aa0864282479d8b66136a375c5ef11461b9c43a8ab9223a204c54b8b3b0cd633c44838955011224cc4a189a90dd60aac3ce4ae58daa1e9c3e587cd0efe1e0455c93831e7207c49774a3b8906014c09c86d500460f64057c853015e48aa259c46d189d120e02981390f4e008c1f083df07c6032443a848322fa2acc558915f120e25540448933128626a425990ab13060e8c375871115ca090c19046eb8dce2ae439e8a9706960bec6788ea1127e10943ce80430dd512ce36a87a70f961f343bf878115724e0c7dc87351e720abc72a44838f4e0f6412cd23d04b1049636a87a707b21f2c0928bf68273008c1f083df07c6032402988750272173c24189dd156e2ac424284b31476204c55c49dd87b2227e91e8bc710d517465e386790b6605e431c851d0b7b055403b44b3890a293451d8917108a228a241c0530192008c09c83e107be0f8c3e687d3113e2284313890d1252255c2418ab713aa2ac455c84851026168c259448380a6032401183d907c604e43e587cd0fa6189c450889f1ce248ac2de84830ba116f6738922b16ca2c22241c95712520f841f1890d07be0f64242923d0906168c5d284b394ce3b9491980b5011e187c73f8ca682730f841ef83e307b204e42598ab7156627542de8ab0896712cc56c90ab0caa21ae1e181b9176638a2259c4b3247a2f1c4358aed215609ec5848d3b040d09ee3fb87f50ee209ea435c875090a28ec42288a30cc6131462b85bd122e293457745bd890a16844ee44b39ce212cc56c90ab0b7a48f437080eb139e057433f902a896748f45818aed22be42ac48685bd01d612cc331886a960721d42428a3b108a2f940754a3b90de168c5d28a67114648cc335890d1472023c40c49dda2be48cc4868843811e29223b8c67f003904e63e587cd0fa6227c4508627121a24a44ab84b302722adc55989d515624cbc3b844b38d8e1b6c62b8b0915de2b7c2428ca70b4248cc047413987b216f409c8add15b203965338a5901ca340209cc5a31ce22cec09c877f0a163ee430f84b3016a3b9209ccb4d16ba0e6c09c809124f2187a3b8c4851dca48cc78d802d811e1dc2011c0c900a6008c4218b39114a21bc590802c90871b543d387cb0efe1e049c18f390e0e07c442192ef1153086419048438f4e1b543e587810efe4e0c79c82af178e3cfc1d181f10f9a) (ReplayFast.packedGroup 6 0xbe4102411d8076047409ccacf27122ce455d411d8e8e00ec0118139163e2bc4567878914c62fcc7348a751fda37244c1890d07462c2c04793d120c24b3c08e84e2828f11fc5aa41398076008c58f8a6313e22b3c5858af115764f442d088a71cd21a7c3388fa5137a03dc271834b023b093c55240f7927241845258061090e418c59386f681672ce41278a7e80772c94011803b0bf20f0c05980f70f12313c3458c8708e61a74915813881ef008c01d80b327122c7c6cb85cf09a22c2c58a86f1102e30ec673848708aa16144be898a81670f0c0598dcf028e42b41948afd023a03dc3d08ee91c9a48aa0a3c0b31b9e0f0c0fb82bd03ea01dc99085950a9e05e471680170e92087209cc8530bda11bc37240b38786313c3458c870d3a11cc9158b4680a70b24830403b8076014c539868a80a72c9401d8023159e134458f8af12712373c3c4805307b20f8c1f0914b056601dc29585a1102e1bfc1e84053a712205c40c8f9920da418c17983d08077008c029868b164a0f0c01d80b30bfd014e3a38053164902963318f6080a72b3c6e780a50786008c01d805301670f648a58ba30ea20ca2052c3c3178e19548f180a514de036c57e40538f12008c58f803b15e22fcc83690e516162a94678834b05f6361c3e59061084615fc83181bd079a1b1c42988e5047a3374290849d0d7a198c7af4041930e2c6201dc74906e9008e011844504d610e402083130f9a01540118053088a09ac01d804101660e8436a87a70472214a083c3c3189e051c2ba40b388720c4c3e692291642015659c80fa8083014c01d8023087209ac222805503e245f439e846505f61b543d380b3270601049dd877f0fea007407d83df07460f4c8e18291068e1072059c7a704cd0156029803b0f4e008c135844500aa0f641ef825901f501561d086d50f4e09ac02a90e50caa26ec4c18ef907aa0f4c28e91c30ece19fc31d91751726374202ad0e5164100ee011826b088a014c01d83d907be227c07d403b8076008c16f861d087209ac222805300aa0c4c3e68139167203ec059810682731f3484d41078caa16cc0bc85d10cf218e45178525078a0a140ad801d02ba0e6417493f881671e24816404180821b6c44b8bc70cba214c915801b27ee0a0c55440558076008c21c844500a601545b2922b047a34d41b280910746404c1ea865d1466315423282fb11321072048d22b112e2f1c32f820f22b50156029803b0db61ebc5a687ad178e0f545b2922b00aa08f416b87770e621cbc2a585e50bbe1ffc0e586bc80ab1b6c429922b0462082c3bb81fb065e44ec2a5876f2432060445e857a808319542d981790cf204e498586390a4a054c5a6403b80460b7c21c826b07ca111402983a100760f641ef80fb15d61b6c016805521561f2c3bf8fb9008204da02ac6db169a2d746f8839b07320534048876f05160074261872d008315ec6e982d68077008c1f283a105be10e41358aeb00460e8413590e50046014c13583a1007603ec36d844500820f541e994af0be5010602082d716ca30b4472404199a22d9410588e480774394016c6db0caa131413d867f0cf6470401685f28047014c0118b2b008202cc02a83d9051e063401d83c30a0a45f201dcae9031a0e8c1ec86d515ae041c8be822b0e7a168c52b8aad0b8a0bec3208425037a32dc6858a95245600ec6e8857f0bce178435e428f8166014c02086d50f4e11dc79c8707115211dc133d13125dd015605980530082008c5958ad700aa06341d192cf155a08ac2d1947b0b9108ae3d3813883731ad454a418d8f4e3cfc90d8982820f1e9c59085a30371015602980410daa1e9c0118b2b15d211dc79c8707115211dc79c81fd09021e9c3738ad7140221d402a8a151586295c55682fb259e095c83383a509ae28f440f40b38082008c5958ae915ae28040298e3d15f2063458e8d1321be129c0d08fa104562d2c2e2923309b2137405981070c82160479f8a390746247c47c892d008a070c1a58424845708ac1ec802315f22ba459580530082063458e90df01c61b543d384771e721c1c190826727b108ae0118af916562ba40298041031a2c742538fa121be344c0d08e3d0daa1e9c56b8a01045611dc9c18b4b0b8a48cc26c84dd0efe02cc08386410b021f2c79f8a3911e24ed41d186d1084223bc498422b80462cac0298041031a1b543d38f3911521c1a0c6caf91c7a2ba456b871104560f64164829d22fa2b0c39e83db14ae2ab417d828f1696171491980d10c823cfc1d18425031a128c48689bd149e24b42b08459038506363208af90f4e26ec36a8ef91a161b3c28e818d0426215c89887671cc6357c2a4893a851f0a7411586d50f4e11dc1478f390caa0494789429d845638f43d38b2103720a3e57c8ae905921c443d38ad708ee3ce450a81fd14ae2ab425182fb04a2095c16884d7149e2072115caf915ae08ac8be873d155a0c04967422b9c7a1e9c02a81b98b8a190462740558f4e2b5c23b8a15155a4b3c1d1846d1e7d01060118055158604ac5898b2b15d228040298041163a297c36480af15f208ac61c84a103721e2409c422b815e2be43c486c9140220d425081390373168c4399233100a023a09cc65502f2049628e8ef8815f1b2448884a710690106011805502562c4c57480530082204c2d18ee501a21b6c5748b652456)) (q (ReplayFast.packedGroup 6 0x4740c7808307ba41840c98aad062a2c745c086c9276a059c1aa863108ee121c47688e912822014114887314a619543c4822b1df1064e67882fb04cd047650084d1019248cc83080eb08ee0f641ed82fb12aa2ab447e928700922c747858c39152a127430382c500963422064ca350f1a2922029cac316562be471e8ad71402008c26886ed00a62c743e880c9155a0bec07580e507ba108c0cb819281d70e9c82f842481cb243412c8061008103265618053163a2be471e8a0101920f7483081670d9221d41aa863108fe121c474880510e619544cb8d730ea503261218053163a1f4457c8e3d0dda1f2c50084d1118e255448688fd01ca01240648477090e01040b18f0b169a2a5430382c5009619742ca8af50aa61404060c517099d014e57c8e3d0dda1f2c50088750e221b6c4f98aad05f6014c52787df07ba06544d789ad20c229a404781ec80a72be417d8e3d14020f6c1698f890cee3b74830842320d20e8c0fe81ff06520cbc1ab80d1152a2d2c670810b08fe121c42a8997144a0c74060402d81662b5c135803b005a295c1a683c3086a2a52016c37b01662c4c5958af91c7a2b5c500803b00461344075802d163a2e043648bb100b6077455682fb044a0984029811c83bb1b24050411d9206418412c402d96562b5c500802309a200b408e8a6703ba28d42aa86650dfe27ac7af878901c6155c0078e9f003a2ab4200923e83bb063c07b831528f1047636d8163169a041a075c37b15f238f450084d10dda047458e86c90fa203ac0508a67155a0bec07b890d12064184020411d8f960dec1358a0110ea1c4436d802d13e6299c55682fb01ee293c16a82d320c24b3c834896481ef0b244b6842281670474059844501f603dc59c41258db61d2411b8fa281ef02cc1d0811d007610e43e683130db61f2c22280fb07be008c872865501ee07741ea89f3176611941a4836481ef10e422280fb1202198c1ef90e50f9a1f2c32a803b06261b6c21c8445004627cc2328b6505f609ea072c93920c2023c52580611e8d02ce08e85ef0076008c07280b313b22b445658ac7155e1684734869f2156228c4528fa5140e198c1ec890d01ee2b343648c3914220c7449240f78caa03dc3fb87f5003a2d9466f88e51ba2359431d876d024902ce2f780b327aa2292059c0b30c460a0c2688bf30bde2ce458088a31fda2ff42d08ab9137a022448686c9127225144c38719109e0a3c0f2805f072902ce059828396722aca059c5ef09a22ce458088a3114a2af44ea866f07c2243447c89871086017c2c28e9f103a2a5c02484151e1602ca072c11d0076008c0728aed1a5a2c2436d8b0d0faa2adc9ea8acb0f962c04480862716122b2c4f4828314d24b3c4f98aa085072c245bf8617103e27cc80340e58f9604742f7803b004613440728ad1158e2abc76c85a10f9a1f4c3ea869f140e243447b897f050603de56880f7158d0a0e56385a10cce4394705845d0962249422d838281ef2d9436d89d90caa07740b183d511ca023c5d98cdd1502127486c86fb0001039608e803b0046039491685a117e617bc2688b01238e199c337865501ee1f343ea862712720a0c1a5834d051e2a8c545816324660b145a6847704550a0e31389390cde1f544509061051d03de2d08abd162e1a7c3ec86c9137a213c4ab831d142223ac23f8461106640b2072c7cb023a00ec01186db01ca2bcc07b834b13e62a7207bcab307be1f543e989e10f9617bc07b862715062bea07bcab307be43444f988c881cb2c0438885ef0046134407b866721ca24044dc8a9f0fa6189c4ab80e481ef2c04011803b0506189c49c87d50fa619545f986db0e221f2c26880f7069a2964147816303b90a3e4868987011e27942438617051e1bda0eecb4d0be601d477c40f7804600ec1418b010faa1f4c48689870c4e258c32a8bf300761b6c3e5802309a221d44f98b6511ca077466e823d093a1cbc2908f5f09da198c45086bd20c235cc0de89e501ee107c03083b4851f1bc4366814c8507195458086db0e221f2c2f78abd153e24044d98663059627cc5538b65069609ee472842319ba08f40de872f0a420dda133c78f04c324fc4484259937a2434476808f090e40b211cc86f0faa1f4c313890d1252010424386430a6202d42e5411d807604745638239215603aa11ccad10b420dec76c87d30faa00b443790e5140e29c2115c595041f14742a941e583ca08a208ec11d03eb00ec075886f13ba22920d2c8f714321c2a072c50d21ca199c072411d823a1f3401d80eb034a21bc1078aed1612199c36d8107111207d4453420f823a1f3401d80eb10de008c268820f189e041c5e386db247a2bbc1ec90e2841f1e245a681630faa1f4c286890d0b46073402084870c861bdca8f85ca83eb0f64435411d8076047443380eb8786195434580eb1c521dbc0aa839e823b4cf4586803b0f9603ac437811c81d70f0c32a868b1c521ebc0aa80eb299e386c33d801c823b2bcc37683c313ea372408e8b170fb21b244de895703ea1e245a686f1198e058c2438aa7141e23b20facaf306f6313c34586410cce2a44193826111a90476388802d0bd60f84548403b804600ec0fa811c840b16cc5a341f5964a2b3c5318abb27a22ce453d948f0f96198c0e5c4bf168e3374915418d951e1ad4553411d823a2c920a6c81f1b0e) (ReplayFast.packedGroup 6 0x79e2d385a511d227244bc8a0517321ac205ac5c7016a3f4a0eec3570685072e4a688e483730f8c1f08258834b12fc66e8e74831b1b6c915823d19ba077439785e918460b5a0bccbf313c105962d98852820f271c48182d50dbd03de05d88d481ab06842f1409188fe21544778a250c8e29e47e9405f95e2199c9ac403b890a3e7a016c6dd1855008e0ad867f0c71002e3dc803b005a008c43a800b0182017c23e86d501820354429922b012210dc898405f8076017c011802d01822b6a06ac59909fe1eec2489130801700b4005802280bf00b402f80f7005a00ec01185f901aa03040838ad716562ab44d38cf10f1212ca083c3c3271221bc58f8b15181a228c1ec8663196e2fdc0708e03111a214c35485f081ef00b401d80230bf2035406084d1164a090c2e79389163e2b3c4378b15181a26c41f183e111ee25fc1dd8cb9000e079c257871681ab16cc33c931a81831cec25f8cdb25dd00ee01680230076041c06a80c101ee1114135843901f60c4c2f785ac81ef008c01681070076035406086d50f4e0d1c00582ff0b3201cc32e8595092244c42a9909d0a364c1c1a1887b211103563a38b3d00171d54969821925fa061c9b48beb001500ee016802309a200ec5008ad716562be40838ac302ca030458e80d5175605e455680eb85f6018407580f7030733c474f893f04c236342c283db105d05e636a882480c31f445d582fb01d603dc486892d130e05e403083a513ca109415481c304ae2274085871521b105e647480b316fe361a06ac7a701a903060bc80c082cb00ec5924107807600b402f8b248167418c39c403b805a008c01d80b30bde041c0b28179156a471c3338ac882f31b543d3873b10f23bdc248848d1e264754293416595a22a7c5484107805a00ec3d3802301ab19544c180a12025030632a87a70142260c36a873b10f23bdc4188f1303062d94472862d19b6139423186bc816700b402f803b807629d4016803b0bde008ca1286d30e761b3c1098a1b115900ee567837b0046134458f803b00922bc201dc023005a2c7c01d9389078612cc97e8bb6807711e401d40a18b2a1244107405f8daa1e9c08340498b4621bc3338d251ebe39a46e488a71fda069201dc983221621e2016c049087209ac2228023007600b405e83130f9a015405e85f907861f0c0b286011b861a043d085ed01f20cd49158bbf06550126011803b005a17e42e784d10092017c1a380a113b22b5c56580bd02f22b3476c80d5155e1b242d1886f1a4a1c5c42785630cda0c74318847f044d028602f8049004600b401d834b069a02840dc8a56814302f405087cd01aa2ce454b86b514fd02860e58a8a80bf0124011803b005a17e42e780a113b22b5c56580bd159a3b643648c3b1866016c24e80b3155e17bc7d2941f114a427c33183e70bea245c12c80f900be1dec54040b386f62c1c43789b1114a228c0d183628143008c01d802d009217e426880a101662c4c05e8b1d01822e0461c849d031a07b62d986790bd9063610f805b18721b245618a0110e6168c34f884f063a34d454a874b0c8e299417d8e9f0aae0982060c0b3004600ec01680bd163a02845618b13009217e4268817910e6168c3e886c9158628042e7869f109e0c74060818f031a2a5465b82e5081906361ee81bf14ce059c211841f10220bec1d38849172d05e62d9867902f102f605e818d0fee2f520eec4bf1e1d02ce0508023007600b402485ef01664f544528c0d0f9602f458440b38bde3fb42fc85cf09a202cc59c88a3114a275433183e3031a2ae4694849d0ac617b448b895501ca167c4be864708aa17120c6c0bd05ba3022059c5f90f961f343e980bd1572315c9f9818d0a1a02ca0e5c6b51545063655c941f0cc607b205ec6db031902ce54186268143008c01680bd162602cc58e86c903962e0461c821f093a17e43e180a102ca34d41ff82bf009a20242c7850683971f2c0b2c7c303960ffc5ea40c18f9e168c463838b01ca23ac323847f0c3205942e540bd807600b45838023009221bc05980c1161202f460640c190de030462b89b110de3fb428689bd12ae0dec26887cb0b46077411c805f0c8e186430a81650a1e11fc2e541dd8cc6072e3e1840107fe00743d0858f097603e419a857d0146328c306418d897e33747a2922b17aa2d1a024c02d15a201241a5834d031901265868ad11656008c01d802d009217bc54f8c05157a17bc2fc85cf1202229433187cb03962c5c0ee850d03db16cc0bcc1790be214949f741dd8d9222943ec89f510ea29dc4de85a312b61a7c427831d11d611fc8168d8d023b299c3cd4049805a00ec583886f009219ac05e88a6809301240fa40d5960e21bc060c0bd11490126016803b0046134458780b3162e1f644de895512fa2c1c2d18b0d13ea173c0248aa70d620304919864708fe171c06a88ee809323f458385a304861ad40248a8f1e16030658686c913ea4a344768167017b0f643e140b3807607c40164053884602f420f402d8076008c059826b15ae2c4c71e802d068e295c1a68a950c0e093c02582c5163a19742ca87ad0d9218c423b85530a02146c060402d805a02cc5898b2b15f238f456b803b00a604744f580e303263a7c5568c23163a1b245d841938aae15647af411d807602cc589802d00a62b0c5958af91c7a2b5c500802309a2))) (q (q (ReplayFast.packedGroup 6 0x43923fecac30fef0ef456b452d8cc614b211ac23529dd1f3e21089168377419400e867f039e03d40dd443791c61d342cd86d50f3e10dc38481d10cfe0fdc4e987ef0d811f0e32087bf8b6619e44e18635011a14942fb80ff136e03f23ddc29b0839113e47186b7252e113a21bc79f086d106e0c5841a8f730074261822c8f5f008c1b089c32055113604d87e508991eb61f683988cdb19b47e547a78f961562009c01310c902d600980b48123004c048479b80262012124c01304911e660098afe8017002c3fe46b380161aca3c6c00b1051175600985d4884f004c213477b802634423b5c0131249198600586608d4f002c35347678016232a00ac00b002901f6009807c8537004c14d443f802610fa2dac0130b691d8600594f88577002c15d475d80262d823a9c00b19591d460098b888d3f004c34f473d80164dea0f9c01303e51ce600994b689bf002c26f4031802600c2398c00b11651ca60098ba881e3002c0784721802629da38cc013213d1c560098a068e17004c7ee46fd8016314a37dc0131b911bde0098fec8dd7004c73446e58026471a108c00b042118de00586368dbf002c47d46cf8016523232dc00b0cb51b3600994008d8f002c8f246b180264712356c01313711aa60058dcc8d3b002c603469180163752345c00b275907e600581f88d13004c8244687801630da335c00b280919a600988468ccb002ca28465f80163c0232ec013291d1956005942a8c87002c899462d80165322311c00b0df9187e0058dc68c33002c5c1461780261ab230ac013267518360058e768413002c104408b8026022a2ffc00b14f917ce0098fd08b77002c2dd4495801612522f7c00b269517ae009935c8bd3002c9e945e780164d5a2f2c0131365178e009907e8bc3004c86d4221802608822efc0131af917460098d248b83004c5ff45af80262fd22d6c01321a1169e0098bfc8b4b004c7e9459f80263ffa2ccc01320991656005901a8b0b004c7884581802630122bfc00b193515f60098bd68af7004c6064565801627f22b0c0131145156600988a48a23002c28845578026187a1c4c0130711152600988a6880b002c202454380162b52298c00b152514be0058b288a4f002c58d451780162cc2283c00b15cd14160058af6871f004c1c7438d80260e321c3c013070d0f5e00583d689db002c58844e580161efa270c01310fd13760058aaa89b3002c56044d78f2e1702269c18b0993148c31f44c58806501c84b44bf80262202139c00b0eb9014e009823b297e1b2425984bf21a20f8c045827300a512fe00986c9213e08ec1e6808907622544a6f88828967004c3cb9019110112be00984a1075a4482250c0131dbe1b2484f94bf14da271488b43cf8b3616c44318789079d10de4719317106e20e42c98436893f004c0af912311d10b3616690e48907004c426831d140e284447b89bd1c1626144fb88ea88f34164239d04b01e511be00987910c9221fa236c9bb1c8111863f0837488b7004c2d4866721562ffc50389b90bd5116600589fd148111563f086db06e3166c3a08370886f0c1c00e44358016004c202876b0e4d10860098cbe882b004c4de862717ae3f0a133c0130b46099a203c6d11d3e08a21eacb6511ca37c41468a8724150f4e4688c9906b1021e009808717ea09821e6c013188d0f1e0098f84878b004c2d08e6901663a4c1c143c38bba1d1a1ddc00b00de2b021dac8e303b23484971892f00a10e56009884e86e7378c98b87468477004c11d429f81f20a7c49741278026049a136c64504da05221b0c1551c320d821adc5b30cf217e42cd94a30d7a18e447194a4863f17e42cd94a30d8a47e45ea427191c60c3c1ad82d504e24c5c119831f268d072647185b1061e378c3c48e190f964c5c0e48372870b1bd481682a90ec50e0e0098a0713390dde33c85b319f50dd64dd8a1f099233744728b6486d719e42d985f086c718d4292896a840b19e4102435980162c8a1a4c30f0e86328219bc74111c60c3c11b82b506b6378c16a8729100d004e0058012866b045c00e81d108950b560e883f7089d06961ad8dad193d051673a82d50349002e0058a0b02890cbe8a28c84862b4a5c389430185ca07bc69a42e985d20be694b816885e70f6410f81e885d31b6c5d1929b150e126a16ed22b031a0b56148927e857f16cc0c582be859b3d8c53842c58a4a18fa15fca2f0c72056c00e42bda6262c2a159cab7194e2ac2157c9fb0de10a86168846a833f2bcc333886721ca3d7c68082d50aca067c2f5429d86b608dc9558cd5105608b494b8e97145d0a3e4ac884b063a4a34475847f129e33b20a2c1451b4d0a0e2a1852684f714bc1b585f484cf16bc5f3884e802f1a1c344896f24e5002e0059387002d031e96982190202031a11cc3550432037469a8f18832b1b240a6902d0dea1e3c059884900c23a7a0a6c47f10aa239c17c83a5032a010200bc00b11861a44005926f0f121ee44619179002e298c55d876116161f2c39385a30d3e2c7c56788190e4e299c2d18cf105f22a940a681fd109242f43238b78829b1bcc6918d97104e2b82062c9870b0a053200bd26f11861c9c1e18895178e0acc8f1914b073e101c00b80c484571f848d142278d92281451889a5172e1bd4243879a841f1ac40ff8b98816b168c05a41f584660d020f8c7cb1841) (ReplayFast.packedGroup 6 0x7b403586c918ae12cc0f38af91c7a1a7c1ca94b103fe0c74474885517621264652879b0e96280a0f3c6c90966315c0f6806b1fea18840f381f9267a07fc1c141e78d9212cca5f887506a616f418781ff079a20cc0f38a9c83ff193c1d688e083cf1b24a5f84b311d2079c21f41ed80d62ae44ea8ab315861b242598621265e21920decd5717f642a208ac87306a621c2035c06b09da149c364851709b2159451f8719037a150c2f4860d06b20454816847f0d2204742d182a10d3e12941ca411d86ee07b41ad86571c310456276852706b215ec48086c90e3228fc6c6811502be269408e411589da149c6c687890aca173c1bb891703da1efc29881bf033a06842838641022a197c5b58043109a089c0f0838e837b13b42938517037a1bf405582f30ab106f61a9852709da1b2438c8a3f0aca044c0de85f9102e21cca4f85a30542299c1e789bd009a475c23b86f5205a48cc15488ec837b14c4406852709da1b2438c85650a0e1a4432f8ca703fa1e240de84dd1d8a43ac0ff853910f6161a0dec27106b101ae0de806b16122c4c1f3cacb156e27a49ea836b8af63524045864d101d01ae0de806b163a28045618ad70cca35243c4801f0f1619043228b2b06ee0d6c3df406b837a01ac19dc9ed15722b349f981c987523524045864d1dbe240459c8421196a1072035c1bd0b9e1b24a5f8c570c421c640e484af10ea007c03586cf0dca17543e7406b895e52fc43a87890d9212cc2e7806b03da1efc3208d4911c22a6456283ad03ce2daa0f6c5b30bf216ac0f6836b262e12ec25b93f901f901ae7fa86c904860d54029833b158a1efc2428b990c8217340fe806b11c10cee1aa83770b6617e43ad859b0b560dac92880a2839306f436487190c4212cc62b94bf0b9e2abc437849f145a08841bb85490e42241448481e714fe06fc0d0897d072a044410780b7121506f62e781c916122c4c55b89e9147e06f45868d2d00d215ec2b083d907ce1ab40f441bd96120cec5508a3f13d20d4c406811311c6097454486b109c23e5c25f86410c9a193c33c887307561b040318add037a263c43685c31f3d1ac6584831f1aae3ca42d182a10c8a0eb41d585c50a7a53ca19dca3f13d2173c19d8b0d00d215ec2e883d907ce325c356c917043e1ac219dc82b06a6238c18782d50b7a00742708f970c8216cc4e18b0a8393072455c8b1d13da103c76f833b154621fc58b88d700d23e94344864f06ee21cc4768a8b15be10540218ddb0d5921fe4f68353101a044c545874b10e60c7c56f84e100861214665864f11a51d2e2d1864521521a7c069874a86770cec3c58b17061e16f219dc24309c23e5c25f864d0c9e0ceca3689da83930d4c3648c570966072456186650f162cac18f81130b46191454a869f072a0c743a545bd84ba238c1a982d50b79199636494b110e916f63c4801f262e20f20e4cc570d923fd4a5f81c90b7a12bc1bb8875063e199410888730d8e010c2428b99216a43ac0ff887b8c2e261a439c5b30bf216aca4f81ec863f007c1a988e310e60e4418f45bd8d920d4c3b381130c12343402680ff03fa2e645dc8ab108ee17e4a4f91d6839352fc62b86c906a61ad44158bd5039212bc19d804f10ea007c43983030d8e2e640fe827706121fbc2de933290eb1b2425984bf205a0eb423f88e90b7e1e6a439c8e306a61e2400f887187221efa0e4c6c906a61d9c471825d061e2aec16a81c9262e42bc558486f8ece2ae44ea8ac3156e2034029486b91ca20d2433c22110c71bdc1c145fb8442177c1c1457d8dee21120b7c9930bf605bc4764407945a24142be87190d62250c203426182da4004130484789864c1a40ac3f919a90ee61dc8e148cdb194c36a87a90a3a13344fc43b5a4120ed414287ac8143194c3d480a08c4f16cc33c87ef0b7a27422d7c8150bb514ee33d858f18d50a861f3866c82db218c02182a102da23840b7817310d90a862d380430a76211c4768627137a392c2d782a0908f19c442348658e720e0a431c79305ee12fc1538e6c8f571eac3f7453b8f22160c270853b1d89157e2af82448d5b1ab42b085490fa63c940908a70908f3c942a4425584aa211c196485f8cc61582427c3d90a91211e39d88c0908b26c4237816087f70fec1ac40a78486029c2838843824e28fc103433b8bf20cec0f6483981c64282339c5a30c8a32421f4d16710690b463c98819054612fa043c7cd0ac2068c4b4867307d20b444ef80868ce7068c4b4899b0ce60fa241ac02313860072419c67107ce3f2a418c4db002916f62d989be894315ec29743b58b7a522a117c4a1075a192c9a1411382260ed2106c22f04191fa63cf931710750cee25b84bb252e0cea134c8cd0fd209a427b88b4905f12dc7104829a1ca0f644d041f18a0a42ac0f88e0a8aef439428241858e6e1b4c806926322fe51241ce801d098615dc92e86bb0d8620dc0c287b48e3b43e42824029880200a2342cacd158e01b456245cb8b5603fc20094e5245514ce32285a311c213841d783b10e163ca4286849f137a14f429989290bc6172a112ca51008608947c4871c8997026434285ab01fe132a402c4e1100a238240bc1d111c6166c40b481d8c8a45248728585013e4d0a40bc6850bf21b0a408c5270a0a01b4283480f985245aa404cb3b1f2e355c402c3ab075a2cfa3ffc5050bd2)) (q (ReplayFast.packedGroup 6 0x7fc5688ac70af61a247b685a7138907765578ab3265e2af438585fa8367529436040b980be01ac05c8ac3164a2b5c1d48a01163a2034373879d00b2052c71e8af9155a2ba425f8d49121e14fc32780e3167e363417a82a907b2094469e821f03ba2a520d0c79f0daa1dfc42988e5042644c4384874d270502e602f806b017227b455c8acd27e60ea40d08aef2292107c13888330f7506863ce8b148173089c406805f00d61b9c0bc81a100b2052c0d981030672088c51f8ac7158a161441984a721be3e8439c8a450112243447480bb0172252c1d5876b071a07ac25f433980be2abc2188ab3265e2c0438582210cde2674176c907240e1d720a5c59b0e9a1b543cf80a11ea60e5c4b38709091a01dc10992f511ca273c0a5801d10021fa2113c06b0f3a068602f806b0dce4f440d041b3939a06cc51f8223158e2a645408ac50b0a20cc2538a5084470f7c1b541b3955e2a5c53f8ab115662c043858043094e161445541a1957627c41b58ace80bf01ac02f85270a2e06840d986fd0a5e15ec2b083d90cce0d4c282829f03d22f646a0821f1b020d640fe8219065a1e320d9c05f034201ac28b8469038a20420d0c05f0a2e1364293806b03421bf429785610af6198c1ec835303da14141ac807502f6491460a93330a0e075c5d9844703fa210c29882ed1cd905ee0509245182a4ccc8a7865702f6084c2ce41a180d6017c293825d038a10dc21f8507182a141434581b283271e741ac405f80be055e6ab83a3044d017e0ab805f16562b0c58e8f6d140201ac0ff8689148e23b4482899904462be419c84d1094e344c86f8b2503421b5403a88c70cea49140c992fd0642319a19cc05f00d6055c5958ac303fe28047b68689120a088c4ba833900ea2c92229c6ff01650ce63739245182a4ccc8a7821301a24bd45a584530911088e1a98a01163a21cc1bb8ae9152a35040468aad1a1a321402181fd08a6094c491822301a623ba046c35306ee350433c887304324b4c4158973266636040708cb30ca6023431d415780be01ac58e843f02ae097421b8af91c7a2ba460a81b38ca6409418c405f894a017c19c81b302f201a458b881d15e501d6329807300e9129602f806b06a6129403980710796195c5d9914f1a82200c97a88e5095f12bc29280e6895f16dc2f944a580d606cc19c805f182a14ac329817908f601d636a80750a3a019480e943e80cb026433d80650c7511ee58f865d1eda07fc4e286eb15e111461d184be85d7048458f42e384321c3a02fc339036601ac17188e306a609740e2805f00f701cc03881d70796114202fc1c504ba0d4c47187b5182a017c2a683190cc615843e588370e0601ea02fcc150f6a05e40e287f10dce44c402f852b101a0bac320880485d709741a983190aa6146c2b992970c1e025c01e8914838b09741a987f10e9a0f9c02681c500e60f2c86e92b5091a4a5c25a8502838b1fc41f3804d0e9a097447187b5182a07143148491060e140c7a9847a82af10dc0ab42e3867201ac471825d086e1ed460a81570ca60c64331867b0cfe158494b801d0f960c1c39582e305d510de471835300e6075c32b92b50d6e4a5a0abc7f107ce013421b874d04ba238c3da8c150c5207143298491060e055c2a985711015125e03a8c14890736e498b43e786a61d3429a858a867301ac0d983e709060d4c14f8d412456125c32e885302860f6419c449786a60a7c6a086e7065a2734034880915c50cb636a922b053e0d4c2fc88250b560134642949f091a20bc2f685010982146ca0886a5252e519214fd249053e0cb2241c06b08d31fc41a981131a821824915931087cf01ac23481ed8b660d4c1bb8d4103da0f2c97e814283db0ddc1a98d4110e619e460a865303da19741ec833f07ce03f2234c43f00d5054e2928152887f1fc433c835306ee09743048d0d1a82321410d87ef19ca30541f3d1750a3218ea0f6d01d03d90cee1a980710796457497e90c280eb01d436a901d0a3a470a179c5b30a6a214a0f6c0750b661b5428e93bb2386062c00d9131191a18d20d9c40f00d607b4559914903661dec20b8d5683672acc39c9149081e275455c81b3157a15ec043c1e711da021a0d9cab30e7206cc14c87ef157610dc218866304ba0c620f6c9d5081e07b43228d571f2e168c1558b950379089e8c6914e83db01ac2d984db1575079e3e682d08367275420783b3097e1b9c4068b3e80d701ac0d985650a4e136428b84ed0a0a1b240f641b383ce01ac1138b1d14022be45618b1315ae1b246a48b53204645ac2598e3d0d3e193c5d884d711d226bc0d98616844f079c11383e71611089e0f3833b03ce01ac3648c570966188438c82f3095e089c1e7c83303fe0f32179cab3155e4cbc11086fb133909c61ef808a844f2b1c1d483df08422bea0f3c1e709da149c364806b0a0a145c26c856503db1a2c0a3c3950d3e1b2478f831d0e2a4a3451f81470905079e035835303ce2c245898ab715da27a440e85a10b0a07fc51f88330706048414c83ab161a1fbc25f8b0b04ba1e242de830703da4ad403b92970cf633920f6c8e30fde14749278553262e11a424b867f03a24ac431241e786a601ac0f681e713da2c7457791490b42170476f81ff106627141c1812121ca15241618b170cc62c54471825d07221aec360831919ca074426a801c83cf) (ReplayFast.packedGroup 6 0x2abc559932f0bbe218a188c09706222af2193c09700be08940a2813b22ee17540bc83110f1624dc9ea8b128623025c09d8b2b161a07265688a9f039108961aa8124828b081402f413b828a017c04b813b0e761a4c010835307f249644909261097e0e8c4688448828b025c112813b82760514174c7890ef5051609d809700be051417484e4828b017c0a282e98e760ad61a981cb8396342a0a2c09702761d8402f86db0f120d4c15a84e10c8212fc1d18145040a290c24d88e5066245140738e570a461f8a0a2c35305d20ca209dc05f027605142d186450ea209ee2e2847710f1051602f835304f6017c04b813b028a08144e684d10ea217ac1d182fd15762c7c59283ab02ea2bc41e28aa485fb1d2422142f5a2ee3e5a162c8e5041642ca09dc05f028a0d4c4e68227027609ee39d840910f104ee04b805f0e2202f409d819f833e2caa113c35313764a5c3f181e928661c4c6b2823d03130074472803d036e0b120a2c05f06d21ae46dc82f9028a089c00f877b0311089e39d88791a2a1c220c4c05f06d20be400f84e10c8214ea0a2c09b00be040c04b814524fe48140bc89bb04da04ee3bd91770f1601a4589409780be04ec04b882705f9053e36994ba812f04ec2cd805f0e82060c04b804d03121b4c1f594bb1bba1da403f877900ee14a40a782238b4619142708789192226020a7c7ef0cfe053a0c4c13b00be06240454195a68a2b0a0c4c1830db61f840c2864509c21e241b841858e8235ac11e86db00fe3aec25c803d0306239433f891b08aa18e406781891c31025e02f813b0b361d0435c860706ae01fc4a68097039e337c07a8dbd02621af406d864109721ec475d8750830708dc1aa87b682ef1d04806907d1bc21654183830d00ee00742a78588829b238c0e8867f0c4904ee02f813b027f238c0308353085e1b4c0c28ddd0f2904ee471833701d6007c25f83a30e820d4c4a680611dde0ca43f1849b0fb903fe74b83fc81d71d041a9894d0db63aec3bc807f010312e4035c03d0fc5018635c808080bf017c393806b044e149c29780eb01fe14142d480610a0e02bc1ac849509da198c23e86d5274a214c31e80c706423a9c3a94061844e03ac29880ff0a0a017c39385a900d614bc29384d90aca13441e98543027e2eac09d819509da018426e821925a61d542ff80d11df9018617d8061030503fe113806b00be03fc1888239064245cc915822281ff089c075853100d614bc26c805f0e4e13441fd8543027605341ac87270b461a0c2fc84db08fa1b54915821322621c2423b84e709e617142e4827b0c82034407f86bd2502380a0a6c7270b46149c2b284ed0d92299c34f8057072a40b4673831d029904ee09d8647074e05da075c2270a4e017c39382f50a0a16a40758507121e038c1ac832708fa1b54393835710a618f40639146864f149c343835718b903ae11382f50a0a01ac02f852709b2095c2a1852f0aca1c9c2688bab032a13b43b280eb09b906565d585a90d920c9c34f85e1063a065402e83a7246619dc04842f580d6017c11382f504ce0c4629384ed0d22015c81642d99aae191427082ab0b462abc11085c701b323d4031891d130a224c06c42678d6a0c842b5422780d60b64113805f0e4e226c1888e89067238f40bc86450b8e17146ab86891cbe1864a6284e101ae034c23b8789055623d44828bf91256099c28591510702098a19cc05f05b2089c39386450b46355c72f83a309b62de4701431180be1c9c1ab81a99aae0e8c0d442f589e2017a16cc05f11a21c9c1a983f90c16455c22440dd91a20d4c1fc8d51187e0cec30580dd1b02305465482d5043207bc24891a901360b9c26794111175089e035805f0e4e089c164c6450c2909c6320875084af07641b488d107f2182c654425186aa0b6a113c05f00d60896468835307f232643058449074617aa111c4db06b1077655e8d4915a105be2d188770b8905ae4fa814880d7017c7ba806b06b102e62538bab017101ae02f806b1eea1a5205ccf630449022e00f8b8480d7186c02fc05f0116149c28b85e9094205bc045851700be17a426c806b0a2e439428285a30a86149c2b280b909ba3ca41508a3f16720d6448689bd0f9611f40ee8507167629a420f841d05ea05ac47441dd8daa1d342cd8f53072e1c2441d848d04260c4416c80fd0d2d05be045851700be17a426c806b101a150c28b85270172137451f8b390b020d643e5847d0daa1e7450f877f0a0a1474419814b0a0e1cf424990df14a244c40588a44817301641ac408b80be022c3fe80b9011605bc4f68ab900d22c5a0b7c0b90116017c03586e702de07741ef857b13ea088a0eec9d5157a15ec237812f07c2127a0b7caaf13b201a456840b98116017c05c87fc82830bd415482568173022c02f80b915720ef456641398f42307a05cc80d0116017c03586e701720ef404589d50a6502e655789d90d52168c47084e107560eb459f87c91e520a8451f81410702099c4aa408b80be01ac05c808b163a28045618ad716560ea46a48b2522d63db433b879d0f222be40b793b51c7a193c5238927128e1e6c0f5884b0da20e1c1c688e70592066478a89eb1035022e05c805f00d604e44f68ab9159a4fcc58b8b151eda1e7457785a1011617041c18083024104e605c805f027202e402f806b0dce1e740bc81dd0446)))) (q (q (q (ReplayFast.packedGroup 6 0xd62076c17d0c75025e40680310a2e136402f871109da025c2a185e901da141c59c89010f961a440ca8b3b0542168c5b5923306b2179430986db05a60b2c1678f0d083a0e3c26e8bcd10961164653419580be00c426c80970a86145c2f484ed01da141c4808b39101a06543458ee501a20d6401885170a86141437d84d91672141c2f4805f0e2229742f284dd05de3b747c4841d03fa010c1d1853106ae0cc20cac7cb0a0e173c1bb8531009e065426e874306aa1fb49438c23046a1f140da9284832b010c6ed8f890e4103b60188517012e17a402f80ed21ca14142ee835881db00c404b805f030a0d6204bc0310a2e017c04b80ed0a0e1a442d192330d3a2cec4068711032a0a7c22d8504832b1a4428384ed101a1594298804f01a60d2426e88db1f3d03b64718353043a0e443208730812f00c402f80eb06b100c602f819501da025c6ab8ecb00be00c40e980970c8a138407687890c0607743c88d570556168c5e9806904560b6204bc05f012e00c40e980ed0a220a6c27084bf0c820e8c6db8181864a2d9414888e5203a006c11e888d17661d7c0c0839d0ede1b1435f856d24290a6e02f803103a603b43c486030582397c5928605157621f40ff8acf07be2a9420e8421083e4b3c4fa829a8583017c04b803103a61e24076851105232d943ce837511ca49fc42b801b226219fc95c8a08845703b40348aaf152e1bdc17d90010a1a2112076c05f032a03b43c484e10c8a03b43c481d300be00c43698353020a1c147f787ef097e0e8c8a7822b065203846a0870111ca2d943168643228a18ec72b84f717b107462d0838281db025c018805f0c060d4c0ab813b03a212fc27083a30c82453c19480d103fa03b4115c3530652084c472821b0da60be419b94730e461c0c28a8d0283a3025c0e9815700be2c9455d8b1f0c0a103c3c98fa515c227c455281ff11ea24cc1e381d10b6619e414f827f118a2a320e8caf1266e20cc4ce40e791a2039a035c72503a201aa0e9c22b0ef6017c018822b0e6e1b4c3c486730e0d01ae1a9806b03a5087610e8290845700c404b805f0e6e45cc4728d0a836f06dc3f1406b8e6e1b4c3839245193a123c21e87eb00d640320e4c737029e0b0472a822a81cf0d4c1fc8d510b1a383a018c0e7006217ac6db80e7003e1384322803101ce025c2f5801f09c219040ba83a300be0bac16b8337039103fe1a9894d11ca2f64a198d650c7219fc07f433786a6253447280a905f247544e042eb84860ace00f8b0b15c2332c15942dd85ae253414eceef04ff0d4c1a08bd90bee0fdc77340318062039c045403181ce017c0188645012e09fc073805f00621904148c35304ba0c6433f867b184d09fe073805f0062191402f80e70062190410ec67911c616cc1a9825d0d820744806821d0e264ad428a912a843b4a545cf41c986a64cc48a781fd01a203b65708a8d12462a92073c0e701da0b240768f7501ce025c08487f701ce03b404b8109101a19149d38d491dbe276409bc74b029104265588109156d03b602f8f8f026e025c076805f01ce1c440a282f502f2067c0348144826f025c076805f026e0b5c0b1c6db06a6253416e8ed717b21c4c07e87f5117d04de209805e81db04dc02f8f75101a039c04b87110b46051422d8ad901da2bb20a2c12b04fe2be209bc1370f46491470c805f0db60d4c47181d7256a33341fb882d17d904de02f81370fc20d4c471825d02263f3c41e93e3028a0ca46c0842917b105165d1821d0f060a44a21801c826f1f8434640e7812e1c9c0b180e70c2a04dc3c49227039a12fc0ba8145053a07245618aaf15662adc997949d10c50a7602f809702c61c9c0738615026e29740a2c6410e4e14442d98679138618e42a58144826f058c39380e700be1b6c09b816502f207245618aaf157a2acc55b932f293a219a0e4c1c915ae2cac8118b12839305e430a81c9244e12fc8b58f6d1f4a05d45658ac70b7e0e0a0e4c5d503922c349ea8be3159507263c581c8826f1c9c04b80e700be04dc52e427ba2ee0baa09bc9bb026d051636086bb0bfa529209bc6db250e308c9a68cc281cf058c04b805f028a09ec3c484bf09c20e8c320829d05ae1b6c1a9894d11ca126c19880e70eda04da14ec16304f61e242708641097e0e8c02f8367007e0b1414e42eb89c212fc0ba8abd15622adc34482b3890a276a14ed28707ee0a72113c0e10ee5058e04b880d05d6089c0a28179066e1e2470c84bf0746058c19c8ab1156e0acc54b8bb3199640c469186cb19a629fa19cc3a307520eac5628acb1532121466590311a46018c06881fd131e0cc47cf835715010cde02f87e1028a025c1ba4327996e34d411e8c1f01b64ea2175c27b056310dc70c427b8276017a113d05700bd0516409805e82770d4c11389bb05f1025e02f813b028a025c39382b101831c9c39d86d30fe60e5c70e919f0e5a395425e84b90f0d025e04b813b018209ec59281791cbe193c1938a7b15e24cdc2e0867105d509ee02f8145066e168c32284e10f1209ea060c05f0182051219bc05f06220512193c09715860cdc55e43118e761b4c5b288e5047a084c8cf8e230ebd051602f8145032b1c9c010877a828b051404b813b0591051609d808b0276017c0a28225064e073418881950276138425f817509a20cdc8b583ab15320f1456343378276) (ReplayFast.packedGroup 6 0x1b246558bb10c2203520cec17903c21c2c0ce8aed15ba1bac16c419d8e1600c41a386c9297e1c6416083df0752240416982d915f60884242819d070a0e2216ccb0110810b4ea4e817915b20b2e39c8b0107990b069978ab1090a18c20f0c1e1158908be01a8031068e1ad4117874f25b64bf410c92d31a8225cc36b86af0bce17fc0c38233032232cc03b87a5205e38ac274830a845f00c401a86b5056a063440682c118ae08bc0a442c180621ad40c685cf0486315c1608a5b03c20d342b3870b14fe1b242428ccb12020f7c1d482211aaa0e1448b819d071107865578acb0d922e646658edf03fe35541e682f1138a001c0f08549033a28a2160c11d09c50af6544834d159508be1a68aaf045e2b2a15ac55115ad0636545834d159902562a1834b09b900d60188347012a00d4298834f09ba063415a42b9a62e386441e42b58fe2149c283830f11c60b5412e84ed06b2238c98b883d0f1236d20c6c095006200d4298834f09ba0c3c1a388e305aa378c98b8358806b02542938031068e136401a85070a2e0a7c115817f80da141201ac1030a4e15941f384ed0d924924a5580350456141434586630c8202141ca8ce10b4a0c7418d8bde812b02540c6817f101a00c415a81c30572168c136834f153a199ca3042b98062063415a81c3012a20340e28c5702920d3c5518aa1045e2a5a15ac09502fe040c14dc80d04d90a5e0059245256a1984056929701be4a6c0cacba3066102560c6817f00620d1c12e84370456070c04a828f032a1ed460a93470ca61f2c42f8318832b097447182970b7a065204ac031031a0d1c11581c302fe0714147809505272a841a78a88851f08ac21b88e3060e0c340cb87ef00ee18940a6843b003a14549b7863a812b315c4718031068e16f416a8d7b097e19040ba83a3089216fc32683f5252e065c04a8d9715762a9425983950d3e0d3c18e84988457097447181d925c6065c36086530fde491418682b8832f19ec3b8418d8fe20c3c0bf88e300620d1c2de82d5031a065c58e8b131b6a08ac57441978fe20c3c2de825d11c612fc1d19077052a0f6472590e50f960a4c578418d8fe20c3c2de817f032e06340bf8197061e00c41a388e305aa08ae5f78de2832f00c41a387f1061e16f412e88e3032e35ec25f864107460c641158294832f238c6f185b10f9616bc2d88197058a238c147854705360a544e0929685370e8c7024195897e0e8c0ca428f886e4ef2115c67b252d065e18781d9183a113c329924482ff05fc4718031068e097414f81c3032e11a40f482971f2e1e2407885bd106e0c1c3f2808283d30a7c02685f9102e527c8eb81e90016153492286610eb24e2a0f4c5f9102e527c14f804d23ae238ca518c7517aa4a5c7a192b5091632120e1caad069e2a520cbc43f063e21cc14b8679086e09744718031068e35ec25f864107461b040ca8307061a10cc041807703d214540328240832b20fc4c6844882ff1fc418788e300620d1c14f85bd05aa20ac04180a302fe063658e8b13025640b20bfc30f0fe216f47cb817e8147028c3d0417f9056020c3f8830f0b7a21cc2d98d7b0c82270c096cd970579039e76f83cc812f18fc31a817f1cc9020e66187e280fb0764096805f81a21a72021c5070b521bb426e852f0a860bec29887531ec6010c23581df1f122d7a018c07d0062136402f8727113615943888021031a141c39f85050b5209cc29786ff012e039c2a1819309ba195496782fb1b0e0e9c1d284230b0623d40318933136a1f7c04182d308d6070a0c9c7270b5208dc9438c230816038c92b85d7093a3c3c1ac40e7902a039a04bc0210e7e141439385a904e614bc37f889b0e220f644e3928701ce150c04b8654831b008444d85650e22134441384dd0e7e1414139852f01ce150c32a82fb1b0e156c0c6841d20ce0e94059418d8ab60f7404bc3db149d01f60c68031012e14bc0ca85070a2e136402f8711020a13740c981970a8617a417d8fa50b020a8404489451ade01f20cbc5170456041428b8197252a09f61ec87bd0ab1064e018818d00be041426e80970a5e065428b84d904fa150c2f4851103262ce496787cb06b20e8c1ba87ab030109f60c6803100be0d4c1ac826f8276524c15a419786a62f640f48cb701c6087c31b937d0f190636018851709b2025c29781950a0e3e9402f8711032e26c41ac82a10112251413785430ffe2ce448087cb0cc6063411a8cfb09ba14c417d8d6e84df00c428b84d9012e14bc0ca85071f4a065c4d882a1137a0d64276856500be058c28286670491058e0b1841305ad065e02f8031012e14bc0ca85070a2e13b426c856506b21a440ee85430bd22ce44808ad30f96141411a84dd05f6108c0cb8798846b0d5411b8c231b5a208c027826f01f907761a9813b0f12348c9be9030832b077402f819500620c441ac41dd8062145c0ee805e8457074c282419580be0654018851703bb0d6405e85050ffe074e28990e4832b00c404b852f09da145c1ac84d91f4a159402f822509ba06542a185e912020bec96785810846419c0cb89bd121a29a404784871b0e14dc13e41958a5e13b428b83590db63e94268871106a60814282868b0b4e20cc34f88f7137a25fc0ca80e306821f8c11e81c98fea148c50989ce832b1a2c282856521b20a3c22e85e0812f00c402f80970392)) (q (ReplayFast.packedGroup 6 0x13c054802d05f2027c28b8b1316561e2c3bd80651649027e0278031068e0be42aa829f007a02a43888103005a027c2b284d909da14bc28283591f4a20cc032866702322962032c13b0a4602cc3b0862300ca273a04fc04f00620d1c17c8555053e040c0168179013e0bd40588148813f0a7c016803d02f2013c018834705f2155404f82d7129a23940918131024220cc56c8aed03ba2bc2098cb651575048e0168ae3161a077458f409f81360764303858f013d02ce3fa8523142502c61508120813f065c35e86410ea235ec3c4813a809f00f401680310ece013c14f81f8809f2fcc2d0804f0a2e2c745568b13165607fc0578c030d923cbc3c5824d176201f6059881e809f168402784ed0262149a027c1ff013d01160b08123069e233a01ec07d005a041494383d9028e00f428b84ed0a0e0d640b1857703b900f6016807d020a01140a38237009e091c049928700620d1c01e82db237a02c459281450a463102058c04500620d1c03e802d028e041401e82db250e0fdc95591a9016208dc49a8179048609ec07183d901261524331819100d2025c3a885eb0c9e0baa0c8c17915c62c3499e8af31dbe332c34f81ff1fca2d0a01ed28707b24aac209803d02d31e9c5924147a50e0f64082882b012608dc11282fd0e9212f42c78dbf08561ccc3e593f50d820d643208e4b1626235c595404580fa024c2aa928707b208dc0828243081e00b4018810301de0a7c35c835112ba257c4b088ff008a05a426c81470a2d05a6016817904f6051c57c8b1315d22cac39c8ccb06dd051e2ac87cb0e6a12740a38fa5121a20cc56c8f0515d9051e5718f051619029e58b8b090d1212143c589db097d02363638ae880fb00b4018834700fa086404681470a4e136428b852f0a0a1b7c05383d91b023e9a0a3c08d00fa4bf492280998a5600b40ab807502f22c9423d8aba811b01f497e83c9248a0f2c969821900620d1c35a808d10563c6451991451b0242cc5ea80831caa06442758cb3085a10ac2bc86c10d56055c1ac407d848600b401883470ece01f462b809903f2039e2d080e70a4e145c27681318d92051a073c5a10e72027c58e8b131656300c364807909661a7c424409f98ae1bac4198121162e039c5864099848620ac5ea8083013215540518303009e1f14915809f0a4e145c27685070dfa1a9c32f86df147e02ac0d188f2813f09e42aa8c570d8e04c404b86690cba17ac326809e826319142d1806916d62c3204bc9c30a46195c32982270c7d01f6121840f020603bc14f835103f225845f9809700fa149c37e873d0cd5025e58e8b1315d202bc595407d8dd620cc0448121147e2c5a01ed2951b3500d61188e8e805b00d40188347005a00f403e82ff0d72025c39b814f227a04c4028819902d21f1c34c81cf038e3c843da807701b6123c4c041998e6e44f43f5902f2892211c19f41318e6e44f435c859b0c0e01fc3d881cf01ea3ef204bc031005a0d1c01a803d00fa0bfc04a86b90206295c09880510536022c3f0809702d20b840e780f5038e0d047908e19047a287c06d4097a05e19ec291833d2482025a098c6b9068e1d04303877900fe25340b481cf01ea0f6409880db09724e6c396407d8e86060c11b9287184640bc80a81b522d21ae48d5403d805a00d40188347007a0bfc030cea305ca34d48178dbd047a48ac07c8be1064d00f60c19287184608d4817885c805b00d4018834711c60974089802d0da61cdc0a7813f00f601dc3da885b106e0c643f581b7201900b601a8031068e044c016803d0a2e070c0308145045500f601a8031068e044c016807d148601340b08293007a05e40cc829b02123b7c3a54199843a0664138403d81d605dc04c83f70fc64ad401e848b097227ba03ec03500620d1c089810304560a6c030869100620d1c08985050456168c17c87eb013600b4028825d00fa172467680d10c820c6474b8cdd26e504662a4824913cd044e0898119062a02643f584c70d021fe466e922b05390666158813a805b1d0c11b92a7061e024c20887ed088647cc6df802c82331d0c08c830f0349058626e834f0a610356a448aa4806b00d4018834701aa0bfc52b818d23fa0254018834705fe058433e81ab020620345f9858503320d2c38582d90292078454d4199806206ac2c28bf3068e0bfc0b0867d020620345578a99147e20cc0a485a10e72022448389bd129624ac0f08ac5094e437c59988ab148a0664476824b063a0eac38d8e0503d60e320f0c74d0b36181c6ee814b2976221c03b86631279058601881ab17e605820d5caa306962b320b0c0310b0a05841a586fb0e162a5c55089bd22d61ce426b41618b0a2abc5658edf147e20cca5f873902c1063618082e5196e03e42fe8e6306522f5420681ab268217c42fa80df0bce132c277857f1179035601a8031068e090c06a85270a2e150c1a6853106fa1ad40ce85070a0a1cf42768585024e4364364800281ab00d4018822f01aa063415a803103c2016427141e182f200c40f0834d155e2b2c5638edf079d07860bc8a7f150a2a045448edf059503561178243006a2034018834702060df406a819d8a6a4b6a06ac19d04da03520cec17915722c745848adf15de2b349f983a916723b7c66585a10dd61ce45808ead0d3e1264167831d070d03560ce8af916262ba471e84a721be) (ReplayFast.packedGroup 6 0x137c67680b708fe237c48981e304a5038e016864101320d6206ec3570266038c07c871c818b2034062806182060182062c357018a00b41bb80a7025638f459285c50c820262053c02d014e190404c801f097e2c2c1d193b703fa0cc4068903115c1004e05380dd0025029e053802c81bb00b43208099003e2c2c6cb8ca6818b0314406802d01aa040c13640d586ae34d475180f9005204e2062c02d09a20ddc03f8013164a0d8401f81bb11ca19ec2644013805a004c053c8e10ea20e8c1b0803f20ca239401e4013805a190404c801f097e05d43268b0b003e12fc6cb8c57005a0dec37985bf0de212cc009847f076624140f1897d116e02ec57886eb0df643641e684b0813f1e2422a801e813300fc47287ae80ff1d0435c807f0117100466f407180e2026428b837d0b461ad404585050cce125204cc09900e1018632280608133203408186b504d901862d1806080e300b40388359011b165c008c361007e1fbc4728011106a14745c740738cf204a2038c02d06fa01c4039808b86da1d0c6e98c230d721a62039c01f025901c62cb83610096273c0dd403f86c200fa025c20b040100fe1468db10dc644fc3d18784807b00b41b0839b07b210042a4801d0cc6132201bc641144500c601683b7006254ac18b4031805a0c5c01683b7009600b4077803f0a0e00c41b483b706f60d6401b869d01a20cc40fe83bb0cbd00de28b80ef0a0e13b401b83030a4e1bf401e8911041100fe01683b7007e012e1f988d1035900fe01880ef081e040c01f816b0c8a168c016837b11ae171458989e915ba12040de87931f2d00fe01880ef048600fc3a885eb0c9e0aca01fc0ef006200b412180370606023401e81f90e72029c41c90de807b0da41db85fd0cf2189c03883b9050a08541848c5107e20e7c13b811b1be900de1db803f144d00c60168317005a0edc1b48c1c805b00c41a3803d006e0bfc016821925a64bf42ff818707ae0adc10680c7008b136c271402d80e600c401e8037005a1c9c15e80451d121e2c0254073806e00f40188543069a14c2025c04b005901160168f75006200f427180378062022c01e8347005a011439380950c8a238403983a30436084c3a28723006e36da048cbf30291022e022803d005a1c9c018834704320de496985ff0b463182039c02d0e4e1914018834711c20e8c8c68330808b00f401687270062011404a82c9006200f4022802d1eea03c404a804b8ef61c9a022c02d0d6a0114025807309da14bc2838505015e064c2934073807a00b439381090c2a0ef4354404b808a00b439385a300620d1c7ba825f1b2e012c27686910c61012e01e808a808b00b439386b50b46005c081803d00620d1c268882700961acc3038c1b008a159426c854309da14bc28285270d92299c34f8bb100e640b45cb82c708fe03a43cd80c480e71b241ca831d0e4e299c2f7878f28d2126400e92330b1e11dc0488501093a1842022c03d005a1acc1648726807b00b40188347008a00f46a8807311a2186c35180dd064244f412082e71b4501ce0168045006200f41fc8161068e23446b3860b01e2114422440618b8a009c0a44045805a00c41a38c3f007a517c01683d3005a186c1fc88d11ace182c2f7845123c100f612b802d80620d1c016803d008a0bfc52b809500d201cc04c806123fa16845f986eb0e2a048204cc045007a00c4557834b152d01ce018803d008a00b4034809514ae06ac3e6807323fa17445f986710cde048434481e70ab228b45574073806200f402282ff068e0632034cad106962a9a022c03d00620d1c022806925a64bf42f38187228a01cc2498ffb09c501ce018803d008a01a497e92d3030e0f5c15b8347043236042ff802d0a221d54171833f042e09dc27c8757046613d46de86c280d300c401e8045005a0d1c0398237250e308c817885d036a103404c823500d246b41168358813300c401e8045005a01cc1a3812509c501ce15a86cf069a0842022c03d005a00c41a380451b5a0994127928707b205e403484d90a8613b428385050a2e2b4c297406980620d1c132803d14ba022a022c03d005a011410c92d30eca4bf429a85ff01a2179c38684772706124c08086b516961b942e685c90cc619042d18634808b090c01687670d6a07e45f980e6807b00b40188347007a011403981c30232350404f8099024605840bc806911ca2d9406a4123807a00c40398099008a0d1c6a08161062a48ac26386810bee360407e81570436147c3f7863b01c245d40be914e813301cc04c8031007a027c1a380451a8200b408c8161038605e47b681ff0d1201a409180750cba27142d38af08247239460a924500e2195c8a78803095e4bd204fc03114fe0d3c54b4099808a00c401e807302c2070c016815703d901ce022803d00620d1c02780730132145c09182f91b72076412a809f0a0a074c0544123805a026428b8045009e0a7c28286a70cce01d41ac4099808a013c039803d00620d1c04c82f91b72076404f81570153194c33d85150c75027e97d91751e410266022804f053e0262027cc1500e251ca022c03d005a00c41a3804f0386058414980450152027c52188e50262046446b864102b205e42aa81211066270c5784119951e0d3c55340a9805a0bd47cb8edf174a1e2c09b409f862a1a0410285b305b9013e0188347007a))) (q (q (ReplayFast.packedGroup 6 0x1f435a817f0a2d011e010801700720414293802b0a5e00c42a187650a0e2ddc121872706ee145c2828127040d00e61ab8017005a00e403e851700be01a201cc01709da0084015852f0062150c08187270a2e0ddc282868b0b820d6437b86fb12aa241c47e8943132a00e404a84dd0caa0bec6c3861f20c63a840238b6b206205cc328403986ae00b4121804b007208dc04591670f720ab201cc021002e00ac37e852701562e5c0ef822880430d5c00b802d007201f428b802100d320a42824021802e00b4015803900fa145c01083570a5e34d4751802907b215ec2938ee704f900e6010802d115e005c016866d06b1008601580170a5e00c42a18565005a0dec276803900fa168c28b8021012a13744d882fb0dee1434486808f0c8e419c5b583d9009232dc2824021802e00b4015807d0a2e1ad4282866700421a9a01cc017005613b429780310a86159408187270a2e00e404a84dd05f61bdc1bb85050d161bac37d8955121a23f40479233090a1bbc4104039802e1c9c28b802b09da14bc01885430aca090c01c85050d161bac37d86f712aa24344a1808f24661a44374824f072a1bf429381e5015500e63938357002e00ac01680e71d46149c1ec86de802f01a400b877a8043213c94340178f12005c015802d00421ae40458039164a53ec04e88ae807301a401c85a3005a005c04586b900e21e24081807f012222bc04e8af10cce19142e385491a0226c41f183e113450276007927f1c250246016801701161ae4038878b00d200e401585ef15da49fc333842680ff01c43c88069007200c4016837b0d522b1c20b88e080e30314034c02d002e0d5c35c808b00d2342c45788e50426496c11e9447065250741c980a880d300b400b808b06ae01c43938039006200ac06c806900fe28ac56b88dd15f2280471e82fb103e12fc37f859f074633f4818407f80d201c403f8bf30b4212fc375905d0d121c5408d807f0062168438a8689097e4174375802d06f62b2c54c83b304060bdc7b5881f0faa0f4203fc03900622bb456389e123fa2a7446b82fb0c9a193ca4e8cf11b0e1bdc3e985b5145a16b4211406980e21c9c01c80310056040c5958ad1154e01a44fa8af309c2452425f864f075e1bac0e888f5145a1bec17780e880e3005c016836d04ca090c018802b060a4a1c1ff840101b212fc270864102ea0acc025886a802f041c0168071002e00e41ab8535115e19b43298af1097e0e8c194832b0426036c472848f0a3211d4052863480fb0d5c00a8403067e337ca3f886118fa4c1c832809d02fa0062038c10700fa005c01c803100561c9c0fc8bf300fe02445158ad714aa2374057807080ff005c018802b007207e425f905d0b422fcc5958ad1162e2c343758715075e29b203ec07f00fa041e00b877a80ff005c084407d8e4e01fc1218017007200c401581f917e612fc82e8107012228ac56b8a55015e339c1d7841900f9046e37b84fa820f00c40158727007207e43448017097e41742d0802d06f61bfc0488a2b15ae295408386c91806059c3b185e08123005c018802b097e41742d093ff0e2a1bdc1d7899c80ff005c01c803100562cac56889f5162e2bcc25f83a3075e0ec4a9586fb079a2c3200bc017005a22bc2958091018a1e4c32280390b4623840bc807e818b00ac081816a812300b400b88af012200e4393866d018a2c92048c0170f1200e4016836d04321d94a50837919de1c340688477091e4e0c06d8ef52671005e3c4802b005a17bc00b809106ae34e4201833f19be51fc2ec909d0dc24c1a048c091007200c4015872703f253ec5f985a127fe1bac11086fb02321e4c37b899c82332c3458b879714d903a649989ca802f00ac01685ef007203a40488403098a005c93a808b003902460158039020607e4a7d866701221e2c2e88b0881d30db401c802b005a1c9c0fc80e90c82194c3f78ce1227e0d7a074c04b11ca0fa201cc05f007200b401580e900bd0426228952a807300e469a40ef8a1a15f2074c0d504cd017e1bb85fd005a0d5c35a80d501f2014402f813281bb1e242f78627050a0efc030857481b31e2423685ee80ff040c2e3817101b101c6673872880c31b8c50b402b805a00ac018802d00e203bc08480610a2e01fc4088061005a01c4074807f0212168c2fe80510a2e22bc06e84ff0f66034475c913082130184016807106b219b44574061901a040c0308a01029201c4030802d115e19b459240ef8e6e1b4c1ab88af12421ecc04588b080c303bc406806081df01fc016807101de1b4c39b94bb02123b0c4c082130fde23949c18099050226ac34741098f3e1ed41e0815501be2234802410186ae072a077c07101d203bc062c03102f2040c01688af0cda2b3c0628559154a08841a58d17162a1f640e88af0818b2a941a583e307c205e411080c515e103c601f88e509b503be179807081d30db40ce40e38f3e1b5482883972719031637582ed03a101fe038802d0a6a3774457407180e2031428b807f00a2141c27680310a86040c071850d0d3a034406e85fd0a0a1bac872866721f20f8478d8a4481c70ddc34580e316d5039e2d982e5083501fe062803109da01c404a84dd0a2e13440188543020600b41bd807f01aa149c34585050e161b242e08715121a25541ca88f9008e039c07190f901762912073c5050aca) (ReplayFast.packedGroup 6 0x168c00280b7017602fc28785c70d3a04442ab86410bf2166c2964029805a0dec87280f721f1009e121802d06aa459c02581e500522f549158c35262e007424e859304b617da008c027002100ae00385a3002e14c427685650d221a7491980d3011e0aba013c02d076e01bc02940238db6011c01c8a27106a356c3f780b3022d00462078011000e13b429386c90a2e00b41bd86a70dfa1b7c38b81a30ac608ec538401191c60042010c8e3008e0edc1b3805e802300b41db805307da0a52003c02700421d44322800700421d4400885eb074600ac034802d0c82005c01a851100462144472823d027a359431794a51ba2018435f920b0ade1482011c02d006a190400b802300e6359403c8197047e0ffc1a24079a94a144431a80610d7e3c9c2a0856909fa51342944073a99e065c31c40698c82005c2d982050cf201cc793863900a6018628881b280a7005c01692a90f5a0d4c070819480430084008802d000e014c25f83a307a9014e01680070f120364007815b08020e6c08f83a311ca014c4704039876e23941468db11be218cc6208116806b00b41db801706a627fa015c035000e004401585110071014e320883480771b6c1058231188500e600b802d06aa308c94382511aca10048d48e57007217ac1d181f7066100e611b802d002e0d54943840122ce007436d8225045a39441ce81da806b001c037802c8057001c0168355046e308c943916700520f6400e84c70eee05a46cd401f87b24a1a008c0110ea21914008801f097e1d440ba81cd0056203401a864d159e0ebc4768989007200ec0088017005600d456782ff164a007c25f87510c9a05d40e680071616134425f83af11da25ec38885bf002e2a345528af103a21bac1f082ef0ab2108c7c4810b021a436482d85c88077004400f8007039a1d4425f864d02ea00ac01a8acf075e23b44c4880d040a00e65858017151a2a9401d8ae0806b004401a8b2506aa029a01ac02b0306001a017c64b012900ae2078039002e0044015804d000e007c25f875102ea19040e6840f005a0dec37c864d07660a8c1538177276e2a245508e6d15b900ae003801f097e1d440ba81cd005a0edc207837b0e860d9c01a80390c9a0ecc14c93c502b6057480686dd1b8a1a6c39784c3183e41e2008c007005a1b6c3f091f700420042012c3530225004e0ad874123e6201c72684b902b9001e013800680130ee46f88274800f00b41bd8007003e365c0048b0b0bd613840ba8c5709662d4c47683b3164a19741f183e1082a2c7a004c013000e365c00f802b1616002427084bf0de6192c1d78025164a014c58a402b8026103c0038d97003e00b41bd84bf18ae1d44324864b00d1004e0038b250026001c00f8017161613843208d9706b64c4a004cacb18ae365c00f802d06f6138425f84b316a605d41d940078042005c0458211000e00240fc8c570b421ce401582ff011a01845568b13163a53ec5958f2f005e114c6c34061802e0844003873918ae018458b8aa30bbe05b41e240618e721c2c030949d03a100ae045800903f2001c39c85a118ae00b41bd840f00562ab45898b1d29f63cbc03c83b3097d00ae045800903f200b402383b70056190441a88e51be236c41ec86330ab21f2c5c5409587622382030c58515422c3469682fb025e0982004c08b005a16cc313867901ba0efc14284e100c219042ba82bf00e600241b1408b804200b403fc36101321fbc1df908280e30a941548d3c80c7005c5568a9515f202e457440538a1a0f32003c007004f1c9c010c5a30c8a00b41bd803911c217141d883af004e42a4270853d00c623d44c2892b0bc6115c2af4007848601c4003801f1b2e00844068b0b011a17ac27086f307620ebc326884903c616fc1ca4021800e365c00f80710486005c01084bf0ea205d403f864d075e022c2718052811738f40458b1280a7001c1218c5700fe2c2c0298b1481171bcc3b183948043001c00f8017005a0d540149167003a12fc1d187510c8219142d9818b0c6a18e428f80e126120572003c08b000e07e40158645004102363678ad680571ce42d08c57005a0dec27088e129f62dfc50e82ab0df6170451681d102321f547254021805a012c47283550c820d8c33188351a020ffc1198dd8800f01c4045880d0042315c016837b0056168c32290a91aae00c40a48221075e171427080d30a7a07cc59f806311ea001c3668599130a24ac122856301190246003850f0bc5022e00b808b18ae084401683550052459c00e8555012219142d180391aae13847bd91d1055653ec29e850d11d2046437b890c81230d548b382bf0c820374270408b81160d540d4408d8a1e098a045c02d06c216cc1aa802920ca134c00e4071881e01c403fcd97003e00b41bd84bf18ae1d44327864d00d101c60168047002e0d9c2078039058a20d40cb87ef012e045c1dc40398c8a00e42704069876612cc585405f979e0c3c19a81d71c321132023c3ef051641e201cc5a30c8a00b41bd88e10b8a0aac013853d037900c6577845b163900ae00b802d06f62b5c5408acb158e2b34794823b05990086046802c802f005c018802b005a008401c88af0a6a011c32a805f00fa1bf41ac808b0f52027202fc7cb005a22bc00b802b0e4e0ddc37e810106b21cec3d48374808f005c01c802d020a1d942938507008e)) (q (ReplayFast.packedGroup 6 0x14202400781460072002c007005a00540038005005a004c00bc4030fe6216407940098e4e20c431e8008802700b40038015000e1c9c0028017005a20c400d863d001b00243d4913f25fa312c5308b58801320c420186d50ff6031c84e8c7d068a51fc0d780ca800f00240038517000a00d400683590a5e150c00b810502c21c44016837b003600c4282804921561344021400d8a2e00b400981f10e6e1fe420084a88013001c2938005001214bc36f83d906b2145c016801b0a0a48a4336802a8013001c00283590a2e003401680590036141403f90ab10221f2c3a6859b01c5001e0038005002e003417f8347043242cc0224007801200bc0038b25002e273401b8026800f00bc0028223000d00de01b8b1e804f005c016837b163e2a342378d57004e3e5a01ac02d076e005c1a98bc3229e35043e08c30806745cc977402f805e001c00480050066144401683250da6005c68588e5042608f464581fb050e030c39d839d0fde065c35d86bf1e4e529431d4033800a00b4009c7370da6342c4728213047a45cc66d8b9100261cbc1e08dc3073500be0038005064a00d2004c017000a001c4e686e7005a0dec00d803d152a2be401985a900122b5c01786451aae1dec8548f7b075e1e245bf80d308ee23a459f81f310f2249c65284a30121009e0138a1c806700140198006807b0014003801b0e220024019803d0072067a01ec02d06f611bc01b8ac71aae105c7cb4037802e273401780368073041436987370fc20fac7a984630e5900de2ef80ee806700b4018cd0b11ca007e11e94c08013001400d8034800f002400f800715e22c940bc865d0dd645240068acf145a177c58f4007803e005c0bc8009000a00b41bd800700622c7454a8af91c7a2cac56b88850d12177c47488ed124e3294019864521522eac7bd871f0bc500ce00b8a95000a00b4336913f25fa2ab417d802b07b20ffc2008423003a06fc26688c70f1200ca015d13f005500c6002801f000e05e4004802d06f600dc0188f290c8a355c7cb90a9157e3dec15581710a7a28b41d94037802e2a2c5778acd162e221437591490df61bdc2ef8eac806305e401882210e1600dc34481e70f9a101c2bd40378e1608840168179000a2bcc0e8866d05320ebc89f8077097e05548088d8c806305e4016837b1db22b1c5688e4b0e724524043402b87360e640aa8efe803f0024002801b164a001400f801b0cba17cc9c48acf162a0f84110800500362c7c4f8868905a203bc5068d3302c9007e00b802d076e377c1a98bc3229e3504197401b802e00b400884db0f5248ac89f8d4129820ccc6f840098012006c0068b25159e088400b8179000a1b9c5468b1515e21c2c2c285a122921c541c1890d075e1d744b884bf1b1a0f6400f8aa500e20504086810b0b9243642558488803f005c10c83551b020cfa004c009000a016400d880d005a2c7403f80630c8a1d348b08f7a8013006c0bc880d0012088400f86451aae3e5c0188f290a1a3dec155870b121a14f4474401f800a1e7c01686d520a200fc472803d074644fc01b88e08013006c006880d000a007c004814a8037001400d8b25101a0014016802b000a1b9c32285a31aae3e5c5e982ab001208840b7402b8b6605945be86d70d5e057406792f50f6a00ac0a183230512533c238402b8fce1e94646828080531e7c008401f805a2b5c342807e80371e7c01680118daa1e74429922b0336006c89882831de9003601683b7002e1f6c8a74009802e2734016837b0c8a168c6ab814909c23dec8e8853d1439001e0168ddf005a011c1db801726620d4c1f692a903de35941a14005800a005c003853100120d341e985428013001c1ac8009000a00b43f986db001a155423c400d800e0014006852f002e14c439384ed14ce002401686a30a8600443888027113615941bd8a39003e1e3c40c8a4f0586100c079401f8a8614bc2b288e912ca243451b82c307b203ca008c0170a621c9c7b1873f0a0900260038359000e0014006852f002e14c429380090a861c9c27680270aca007c0088505175602bc06487d101c9009e2d186d8803f001c2768005001a14bc2938011003e015c673401f800e0014006852f004e173c00485430e4e226c2768565005a0dec48689bd003e00ac02e84d101c9009e2768057058d007e483838b04b224ac32380b480231c9c00b8531005a063c7b1947f06fe1412004c017005a2f6c07083f3076e00241ac400d800e09cc002c00706b2001c00b85310022150c28b84ed0aca001429786f7001a14342d189b114ce24344de802b09a21b64020400d800e005c29884ed0022150c1a68005001a145c29786f70aca007c26e82fb1026141434586eb0df624344c88027011e361c831865116d60102013c1c120ba109200fc6db005a145c00f803b0ab2152447287cb0cc60d8c3f783bf050a284c315839e801b14bc2a185170aca149c37e86c918661c6436f821f00b60f640dc81c101ae278c0884005800e005c29880110a860d3428b84ed0aca00b4406807f0b46299c002845b0a4e141436d87e10bba141c3489233004e13747a58f9f093a262439a800d11d9009e003800520ae149a002c007002e14c4008854309da00b403f8a670b46145c286834d06f61b2411d8719011223dc4de8395128a25fc4c280290a0a009c26e820f12a6) (q (ReplayFast.packedGroup 6 0x940038005001a008c22280110c02001c3fa85231716002a008c0050006004c004846505f60b7c00887cb1bd10046003802b0ca61b6c6eb8e71051621aa006c0050026000c13582df0f163e5c0008003000a004c16f800d00120b5c07d878b0022235c320801522d6111200ac001000e1b6c1a98065252e0be407f40119026001a006c0050006004c13582df002234ac00640118006001400980fb00420b7a006c00d0002001c36d835300ca4a5c17c87e32866290c6b28188801b08140034009800e00243f992d1000a0b7c0018005086a00260038105000a004c00482df0c8a000c46b80128013001c004803b0016001c0028601250d002e00386db03910026003800918464a1c0da927f001608d452e400b8002001c36d8065012500261128007805200240058727000e0054418807d002200b400640078026001407d800b0e4e001c1de8444805b00040058009005208e4915832122e5002e0028747000a000c005826b001200a418986d500224e441d092290ba200bc4728663203a195c1b140118002084c8b985b911b1002e001800504d60c4c00384450f9a0152004c01300161c9c32284e1000a002c01487890e8e00b407d8011001100b60098005000e111400583bd0e4d002e00280030052001c222831304d61f340058b3901f600b46788464805b004c1aa821925a6519c3b28755227a450406880e10daa459c5c690a90151002e0028003062609ac3e68029000e1e243a3800b074200b4855802f800a19b42668601005500b6002844500aa09aa005c013000a1d1c3c4879d0022002a014c001000a004c00185bb0e4e00962ae82de8043408c2224007800a1d1c6b38006803b03f4041922b0981001e0028747000200140018353003a001c2dd826b062600840129229074100960008321227a1962010c01322ae4bf200ec0050e8e000400280030b76001c00e8321072e09ac1898353227a23943f785d10cc60d8c31c863502a6125a00ec001000a16ec10c8ddf00ea4cca003c0050e8e00040028003000e0c4c13587cd0b76007485583a0803b0d4c14f8d410659001e0028747000200142dd8001014249143be817b182a013c99980070676013438087050d421a942844007a48a1b541a9914f182a013c99983b51a823c4c29292f48007000400284388003000401086d30e6e09a40028013003a111401080010e6e053c369826b000e0e842d080030c8a199c6a480fb004a45cc2a483d900721a6ca044025800a1d1c00e802100021e7c02c8454800f00040108737000e00ca00ec01d11c600040108737027e0d4c12e917300f61ed403540218042000c3bd80128043004c002802100021d1c82b809f0c3a004c88480028043004c00280010e8e03ac30e80030c8a007467683a0803b00940004003800a1d1c00280130006111400e800100fe061407d80210f1245aa010c4610001007600285b30e8e2d940004007800a0f0c0004003800a00041a988e3086e044c12e828f05aa00d2000c00513ae0014189826b0002000c00e800700520e843a380050042004c02c874d0b36038c3e58cd6805300143a3801d0052000200ec0050026000c322865b000f0014001826b000e0e84189801d004301b41f2401d838a0002003c4690001000e0028747000203c4002826b01f600bc22294af004e0684000c005000600740008313000a0e8413590ab000a0b7c1358445002652743eb87d9000e138447083b10041001e009801b0c9619244768005000e0e82010c0050026006c1d084d7000f1bec4de4003800a0004222831305be09ac00e800308ca006c00986c90c8a52c4a658f2f007a0082001c01d005a000c0038036807b025400940078bf20d542e59167000d00de00280130c8a168c01e82de805b000c00086b5000a17f406a835705ca03e465b84ff060201445ea81350bea370c19481d505761d1a00ec003000a00b2001c005006e000c2328001003a0b7a010c15f11d10076002844501f6196c002801300360c4c364826b29620e84a658f2f0c9e23b402086710cde26f2001c0050002000c010844501f6009c01b80410cc6001401f8355058a270c31a86390a4a359402181f50039010e1aa81b106ba246a020c005120209aa01fc6410cb500de00280130002008422280fb004e04748b58d490f121f0a010c013000a002e22283bd01f5000e002826b0002111407d83130d6a0e8400285a10206090c1be83e5094e16144808671000a0b7c36480030bad0006000800b11c60edc1a983ed062e1eb4954844908962e8c070844080170014010874680030014017831304d603ec01b8465007e0e843338d1307ca009c005800504d60e84333831305be168c1b280850082174c25694cb21f23e0c0004041800a0c4c1d0826b0cce0b7c04285a30d921f5c3ec83950636000487c400b8b36238ca0194ab0016120c1a988e3008238642ed912f01be4a5c05683310ae631fa020c8e306a6076497182970a8a493a01fc037005e001400982df0b4619141a981e9007900de002802f11c60c4c1358367061e00dc1d086671a260f9416a8372807b00145b583e4806f004c002830f06ce238c16f85bd05aa0a7c41580071b6a0f9201ac2b90e8d00be002874706a608ac12e843711c60e4470c8115029a0a3c15c402d80fe1d1a013c0050e8d006e002845e8027) (ReplayFast.packedGroup 4 0x27000e0004006801700150006009801905d200140018013000e006c00c800b1a16005431e83a104d6199c0088445001e169c00e83af0762000429588ed1171000600380050002000c1f2800d0016342c0048465115e007c1b2901700cd007e2338492803b004c6ab8018801f001c006800f00161cec43c886909221234200913f12ed0066003800d0062002a00ac007001a002c00f92ee8023001c008800d076e002c0188d0b06a62f0c1f692a9186237c4066801901ea3592006c007003a0054005800d01821fcc39386db10a618f40d38ecf1e8a1cb407983332925007600380150016003406087f30db605443c08fb91e1e39549c18ec6802b001c39f800d8002004c002826b01f6003400a84450a220f7c1de80050026001c135800b0db62d9414888e5203a084c11e810f0cae07ec33181810eea03b200ac005000609ac00883a10b4e001400a80fb0006004c00d80b0802b001c1a9826f00150046003835300160a7c18a8d4101361fd434084c7245609fc2c8801d0e063602006c0050026001c135800b0db61cec18880bd0c8a0e846a4844506a644f400687cb21550036003872d24c612f4040400b80160044201800c8023001c005800d0fe61b6c239400d800e004c002800301f6002c16f8f8f0041002e0018013000a))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h42 h44 h52 h53 h58 h59 h64 h90 h91 h106 h112 h122 h123 h125 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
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
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2853,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z852,Z3937,Z852,Z852⟩,(R u91 Z1572 91),Z2258⟩,⟨⟨(R u7 Z294 7),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1035,Z4019,Z1035,Z1035⟩,(R u42 Z1704 42),(R u112 Z2413 112)⟩,⟨⟨Z522,Z3372,Z522,Z522⟩,⟨Z1191,Z4136,Z1191,Z1191⟩,Z1847,Z2580⟩,⟨⟨(R u70 Z670 70),Z3661,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1434,Z2017,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2886,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z899,Z3959,Z899,Z899⟩,(R (R Z1611 u64 64) u160 160),Z2303⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3231,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4041,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1749,(R u112 Z2467 112)⟩,⟨⟨Z558,Z3424,Z558,Z558⟩,⟨(R u90 Z1306 90),(R Z4159 u53 53),(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1890,Z2624⟩,⟨⟨(R u7 Z704 7),Z3756,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1480 u89 89) u125 125),(R u57 (R u42 Z2067 42) 57),Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z3977,Z947,Z947⟩,Z1630,Z2329⟩,⟨⟨(R Z391 u137 137),Z3292,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1105,Z4088,Z1105,Z1105⟩,Z1783,(R u112 Z2485 112)⟩,⟨⟨Z599,Z3500,Z599,Z599⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u70 Z1935 70),Z2679⟩,⟨⟨Z751,Z3897,Z751,Z751⟩,(R u90 Z1513 90),(R u42 Z2124 42),Z2801⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3101 u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z4001,Z986,Z986⟩,(R Z1661 u161 161),(R Z2380 u106 106)⟩,⟨⟨(R Z469 u106 106),(R u112 Z3309 112),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1150 71),(R Z4108 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u121 Z2531 121)⟩,⟨⟨(R Z628 u69 69),Z3586,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1409 91),(R u7 Z1974 7),Z2695⟩,⟨⟨(R u1 Z798 1),Z3919,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1543,Z2200,Z2833⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2857,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3941,Z872,Z872⟩,(R u91 Z1578 91),(R u112 Z2268 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3198,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z4025,Z1043,Z1043⟩,Z1716,(R u112 Z2418 112)⟩,⟨⟨Z530,Z3378,Z530,Z530⟩,⟨Z1200,Z4147,Z1200,Z1200⟩,Z1851,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3690,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u157 157),Z2038,Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2896,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z919 u27 27),Z3965,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1615,Z2309⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z4045,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1758,(R u112 Z2471 112)⟩,⟨⟨Z569,Z3443,Z569,Z569⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4163,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,(R Z1901 u69 69),Z2632⟩,⟨⟨(R u71 Z717 71),Z3816,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1485,(R u57 Z2076 57),Z2785⟩⟩,⟨⟨⟨Z164,(R u57 Z2926 57),Z164,Z164⟩,⟨Z957,Z3981,Z957,Z957⟩,Z1635,Z2337⟩,⟨⟨(R u65 Z405 65),(R u112 Z3296 112),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4093,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1794,(R u57 Z2490 57)⟩,⟨⟨(R Z605 u5 5),Z3519,(R Z605 u5 5),(R Z605 u5 5)⟩,Z1392,(R u70 Z1944 70),Z2683⟩,⟨⟨Z768,Z3901,Z768,Z768⟩,(R u90 Z1518 90),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2805⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3106 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z994,(R Z4005 u53 53),Z994,Z994⟩,(R u65 Z1676 65),Z2395⟩,⟨⟨Z487,Z3318,Z487,Z487⟩,⟨(R u71 Z1156 71),Z4112,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1829,Z2547⟩,⟨⟨(R u6 Z642 6),Z3608,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u90 Z1413 90),(R u71 Z1988 71),Z2699⟩,⟨⟨(R u1 Z809 1),Z3925,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1555 u27 27),Z2211,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3945,Z878,Z878⟩,Z1588,Z2277⟩,⟨⟨(R u71 Z308 71),(R (R Z3205 u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z4029,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2422⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3385,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1210,Z4151,Z1210,Z1210⟩,(R (R Z1876 u5 5) u53 53),Z2594⟩,⟨⟨(R u7 Z688 7),Z3742,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1456,Z2043,Z2767⟩⟩,⟨⟨⟨Z88,Z2902,Z88,Z88⟩,⟨Z928,(R Z3969 u53 53),Z928,Z928⟩,Z1620,Z2317⟩,⟨⟨Z368,Z3247,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4078,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1769,(R u112 Z2476 112)⟩,⟨⟨Z576,Z3471,Z576,Z576⟩,⟨(R (R u90 Z1321 90) u122 122),Z4167,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u6 Z1914 6),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1497,(R u57 Z2083 57),Z2790⟩⟩,⟨⟨⟨Z190,(R u121 Z2942 121),Z190,Z190⟩,⟨(R (R Z973 u52 52) u148 148),Z3989,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1639,(R Z2353 u48 48)⟩,⟨⟨Z421,(R u112 Z3300 112),Z421,Z421⟩,⟨(R u7 Z1127 7),Z4098,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,(R u57 Z2503 57)⟩,⟨⟨Z612,Z3550,Z612,Z612⟩,(R (R Z1396 u26 26) u27 27),(R u70 Z1951 70),Z2687⟩,⟨⟨(R u112 Z775 112),Z3905,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1523,Z2188,Z2813⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3118 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4009,Z999,Z999⟩,(R u65 Z1684 65),Z2401⟩,⟨⟨(R u91 Z503 91),Z3322,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1170,(R Z4127 u53 53),Z1170,Z1170⟩,Z1833,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3632,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1417 90),(R u71 Z1997 71),Z2732⟩,⟨⟨(R u65 Z824 65),(R Z3929 u53 53),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1563,(R Z2219 u123 123),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z886 90),Z3953,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1598,(R Z2299 u173 173)⟩,⟨⟨(R u71 Z312 71),(R Z3210 u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4035,Z1057,Z1057⟩,(R Z1744 u106 106),Z2434⟩,⟨⟨Z554,Z3413,Z554,Z554⟩,⟨Z1215,Z4155,Z1215,Z1215⟩,Z1883,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3750,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1476 u89 89) u125 125),(R u112 Z2051 112),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z935 91),Z3973,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1626,(R Z2325 u125 125)⟩,⟨⟨(R u1 Z379 1),(R (R Z3260 u123 123) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z4084,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,(R u112 Z2481 112)⟩,⟨⟨Z580,Z3489,Z580,Z580⟩,(R u91 Z1365 91),(R u6 Z1921 6),Z2675⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1509,(R u121 Z2107 121),Z2794⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3096,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z978,Z3995,Z978,Z978⟩,(R u1 Z1650 1),Z2363⟩,⟨⟨(R Z442 u26 26),Z3305,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u71 Z1142 71),Z4103,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u121 Z2523 121)⟩,⟨⟨Z619,Z3559,Z619,Z619⟩,(R u91 (R u90 Z1405 90) 91),(R u7 Z1967 7),Z2691⟩,⟨⟨(R u112 Z784 112),Z3913,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1534,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2824⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3167,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4013,Z1004,Z1004⟩,(R u42 Z1695 42),(R u112 Z2409 112)⟩,⟨⟨(R u91 Z510 91),Z3351,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1178,Z4131,Z1178,Z1178⟩,Z1840,Z2568⟩,⟨⟨(R u70 Z661 70),Z3642,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R u71 Z2003 71),Z2739⟩,⟨⟨(R u65 Z837 65),Z3933,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u91 Z1567 91),(R u112 Z2254 112),Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3938,Z858,Z858⟩,(R u91 Z1573 91),Z2259⟩,⟨⟨(R u7 Z295 7),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4020,Z1037,Z1037⟩,Z1705,(R u112 Z2414 112)⟩,⟨⟨Z527,Z3373,Z527,Z527⟩,⟨Z1194,Z4137,Z1194,Z1194⟩,Z1848,Z2583⟩,⟨⟨(R u70 Z673 70),Z3663,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1440,Z2023,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2890,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3960,Z902,Z902⟩,(R (R Z1612 u64 64) u160 160),Z2304⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4042,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1751,(R u112 Z2468 112)⟩,⟨⟨Z559,Z3425,Z559,Z559⟩,⟨(R u90 Z1307 90),(R Z4160 u53 53),(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1892,Z2626⟩,⟨⟨(R u7 Z706 7),Z3757,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R u57 (R u42 Z2070 42) 57),Z2782⟩⟩,⟨⟨⟨Z161,(R u57 Z2923 57),Z161,Z161⟩,⟨Z951,Z3978,Z951,Z951⟩,Z1632,(R u42 Z2334 42)⟩,⟨⟨(R u65 Z396 65),(R u112 Z3293 112),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4089,Z1110,Z1110⟩,Z1784,(R u112 Z2486 112)⟩,⟨⟨(R Z601 u5 5),Z3501,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1373 91) u123 123),(R u70 Z1938 70),Z2680⟩,⟨⟨(R Z761 u48 48),Z3898,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u90 Z1514 90),(R u42 Z2135 42),Z2802⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3102 u122 122) u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z987,Z4002,Z987,Z987⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z474,(R u112 Z3310 112),Z474,Z474⟩,⟨(R u71 Z1152 71),Z4109,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1826,(R u121 Z2532 121)⟩,⟨⟨Z633,Z3599,Z633,Z633⟩,(R u91 Z1410 91),(R u7 Z1976 7),Z2696⟩,⟨⟨(R u1 Z800 1),Z3920,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1544,Z2203,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z873 90),Z3942,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u91 Z1579 91),Z2269⟩,⟨⟨(R u71 Z301 71),Z3199,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z4026,Z1045,Z1045⟩,Z1720,Z2419⟩,⟨⟨Z532,Z3380,Z532,Z532⟩,⟨Z1202,(R Z4148 u53 53),Z1202,Z1202⟩,Z1852,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3691,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1452 u157 157),(R u112 Z2039 112),Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2897,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z924 u27 27),Z3966,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1616,Z2311⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3237 u59 59) u191 191),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),Z4046,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1760,(R u112 Z2473 112)⟩,⟨⟨Z572,Z3446,Z572,Z572⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4164,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,Z1905,Z2639⟩,⟨⟨(R u71 Z720 71),Z3817,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R u57 Z2078 57),Z2786⟩⟩,⟨⟨⟨Z187,(R u57 Z2927 57),Z187,Z187⟩,⟨Z959,Z3982,Z959,Z959⟩,Z1636,Z2339⟩,⟨⟨(R u65 Z409 65),Z3297,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z4095,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1795,(R u57 Z2496 57)⟩,⟨⟨Z607,Z3524,Z607,Z607⟩,Z1393,(R u70 Z1947 70),Z2684⟩,⟨⟨(R u112 Z769 112),Z3902,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u90 Z1519 90),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2806⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3111 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z995,(R Z4006 u53 53),Z995,Z995⟩,(R u65 Z1679 65),Z2396⟩,⟨⟨(R Z495 u27 27),Z3319,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1158,Z4123,Z1158,Z1158⟩,Z1830,Z2548⟩,⟨⟨(R u6 Z644 6),Z3610,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u90 Z1414 90),(R u71 Z1991 71),Z2727⟩,⟨⟨(R u1 Z811 1),Z3926,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1560 u27 27),Z2214,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2869,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z880 90),Z3946,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1589,Z2280⟩,⟨⟨(R u71 Z309 71),(R (R Z3206 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),Z4030,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1741 u106 106),Z2424⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3386,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1212,Z4152,Z1212,Z1212⟩,Z1879,Z2606⟩,⟨⟨(R u7 Z691 7),Z3743,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,(R u112 Z2045 112),Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z929 91),(R Z3970 u53 53),(R u91 Z929 91),(R u91 Z929 91)⟩,Z1621,Z2320⟩,⟨⟨(R u1 Z370 1),Z3257,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4080,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1772,(R u112 Z2477 112)⟩,⟨⟨Z577,Z3472,Z577,Z577⟩,(R u91 Z1353 91),(R u6 Z1915 6),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3824,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1502 u26 26),(R u121 Z2102 121),Z2791⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z3990,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1640,(R u112 Z2357 112)⟩,⟨⟨(R u42 Z425 42),(R u112 Z3302 112),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u7 Z1129 7),Z4099,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,(R u121 Z2516 121)⟩,⟨⟨Z613,Z3553,Z613,Z613⟩,(R u91 (R u90 Z1402 90) 91),Z1952,Z2688⟩,⟨⟨Z777,Z3906,Z777,Z777⟩,(R u90 Z1525 90),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2814⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3124 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4010,Z1001,Z1001⟩,(R u65 Z1685 65),(R Z2404 u48 48)⟩,⟨⟨Z504,Z3323,Z504,Z504⟩,⟨Z1172,Z4128,Z1172,Z1172⟩,Z1837,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),Z3633,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,(R u71 Z1999 71),Z2733⟩,⟨⟨(R u65 Z828 65),(R Z3930 u53 53),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1564,(R Z2220 u123 123),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2883 u64 64) u184 184),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z889 90),Z3954,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1601,(R Z2300 u173 173)⟩,⟨⟨(R u71 Z313 71),Z3211,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z4036,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1745 u106 106),(R u112 Z2462 112)⟩,⟨⟨Z555,Z3415,Z555,Z555⟩,⟨(R u57 Z1234 57),Z4156,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1884,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3752,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1477 u89 89) u125 125),(R u112 Z2054 112),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z3974,Z937,Z937⟩,Z1627,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z382 1),(R Z3261 u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1100 70),(R Z4085 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,(R u112 Z2482 112)⟩,⟨⟨Z590,Z3491,Z590,Z590⟩,(R u91 (R Z1369 u89 89) 91),(R u6 Z1923 6),Z2676⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,Z1510,(R u121 Z2109 121),Z2796⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3098,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z979,Z3996,Z979,Z979⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨(R u90 Z450 90),(R u112 Z3306 112),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u71 Z1144 71),Z4104,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1821 u44 44) u164 164),(R u121 Z2525 121)⟩,⟨⟨Z622,Z3560,Z622,Z622⟩,(R u91 Z1406 91),(R u7 Z1968 7),Z2692⟩,⟨⟨Z786,Z3914,Z786,Z786⟩,Z1536,(R (R Z2196 u59 59) u171 171),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3168,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4014,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1696,(R u112 Z2410 112)⟩,⟨⟨(R u91 Z512 91),Z3352,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1181,Z4133,Z1181,Z1181⟩,Z1841,Z2570⟩,⟨⟨(R u70 Z664 70),Z3644,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,(R u71 Z2004 71),Z2742⟩,⟨⟨(R Z840 u89 89),Z3934,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1569,(R u112 Z2255 112),Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2855,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z866 u26 26),Z3939,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1575,(R u112 Z2266 112)⟩,⟨⟨(R u7 Z296 7),(R (R Z3183 u58 58) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z4022,Z1039,Z1039⟩,(R u42 Z1707 42),(R u112 Z2415 112)⟩,⟨⟨Z528,Z3375,Z528,Z528⟩,⟨Z1196,Z4138,Z1196,Z1196⟩,Z1849,Z2586⟩,⟨⟨(R u70 Z674 70),Z3670,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1449 u157 157),(R Z2033 u48 48),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2891,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3961,Z905,Z905⟩,(R (R Z1613 u64 64) u160 160),Z2306⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),(R Z4043 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1752,(R u112 Z2469 112)⟩,⟨⟨Z563,Z3427,Z563,Z563⟩,⟨(R u90 Z1312 90),(R Z4161 u53 53),(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1895,Z2627⟩,⟨⟨(R Z709 u143 143),Z3810,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1483,(R u57 (R u42 Z2072 42) 57),Z2783⟩⟩,⟨⟨⟨Z162,(R u57 Z2924 57),Z162,Z162⟩,⟨Z952,Z3979,Z952,Z952⟩,Z1633,(R u42 Z2335 42)⟩,⟨⟨(R u65 Z399 65),Z3294,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4090,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1786,(R u112 Z2487 112)⟩,⟨⟨(R Z602 u5 5),Z3505,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u70 Z1940 70),Z2681⟩,⟨⟨(R Z763 u48 48),Z3899,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1516,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2803⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3103 u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z4003,Z990,Z990⟩,(R u65 Z1673 65),Z2393⟩,⟨⟨Z478,Z3312,Z478,Z478⟩,⟨(R u71 Z1153 71),Z4110,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1827,Z2537⟩,⟨⟨(R u6 Z638 6),Z3602,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1411 91),(R u7 Z1977 7),Z2697⟩,⟨⟨(R u1 Z806 1),Z3921,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1549,Z2207,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3943,Z875,Z875⟩,Z1584,(R Z2273 u106 106)⟩,⟨⟨(R u71 Z302 71),Z3200,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,(R Z4027 u53 53),Z1048,Z1048⟩,Z1722,Z2420⟩,⟨⟨Z538,Z3382,Z538,Z538⟩,⟨Z1204,Z4149,Z1204,Z1204⟩,Z1863,(R Z2592 u122 122)⟩,⟨⟨Z682,Z3692,Z682,Z682⟩,(R Z1453 u157 157),Z2040,Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2898,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z3967,Z925,Z925⟩,Z1617,Z2313⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3245,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4047,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,(R u112 Z2474 112)⟩,⟨⟨Z574,Z3469,Z574,Z574⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4165,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,(R u6 Z1909 6),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3818,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R u57 Z2080 57),Z2787⟩⟩,⟨⟨⟨Z188,(R u57 Z2928 57),Z188,Z188⟩,⟨Z962,Z3987,Z962,Z962⟩,Z1637,(R u42 Z2346 42)⟩,⟨⟨(R u65 Z412 65),(R u112 Z3298 112),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1124 7),Z4096,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1796,(R u57 Z2497 57)⟩,⟨⟨Z609,Z3545,Z609,Z609⟩,Z1394,(R u70 Z1949 70),Z2685⟩,⟨⟨Z771,Z3903,Z771,Z771⟩,(R u90 Z1520 90),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2811⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z3112 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z996,Z4007,Z996,Z996⟩,(R u65 Z1681 65),Z2398⟩,⟨⟨(R Z500 u27 27),Z3320,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1163,Z4125,Z1163,Z1163⟩,Z1831,Z2551⟩,⟨⟨(R u6 Z647 6),Z3611,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1415 90),(R u71 Z1993 71),Z2729⟩,⟨⟨(R Z814 u145 145),Z3927,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u91 Z1561 91),(R Z2217 u123 123),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z882 90),Z3951,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1592,(R Z2297 u173 173)⟩,⟨⟨(R u71 Z310 71),(R (R Z3207 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1055 u69 69),Z4031,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1742,Z2425⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3388,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1213,(R Z4153 u53 53),Z1213,Z1213⟩,Z1880,Z2613⟩,⟨⟨(R u7 Z694 7),Z3746,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R u112 Z2048 112),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z3971,Z931,Z931⟩,Z1623,(R Z2323 u125 125)⟩,⟨⟨(R u1 Z373 1),(R (R Z3258 u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4081,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,(R u112 Z2478 112)⟩,⟨⟨Z578,Z3475,Z578,Z578⟩,(R u91 Z1354 91),(R u6 Z1918 6),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3825,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1506 u26 26),(R u121 Z2104 121),Z2792⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3052,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z3991,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1644 1),(R u112 Z2358 112)⟩,⟨⟨(R u42 Z428 42),Z3303,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u7 Z1130 7),Z4100,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1806,(R u121 Z2519 121)⟩,⟨⟨Z616,Z3555,Z616,Z616⟩,(R u91 (R u90 Z1403 90) 91),Z1958,Z2689⟩,⟨⟨(R u112 Z778 112),Z3911,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u90 Z1526 90),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2815⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3158,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4011,Z1002,Z1002⟩,Z1687,(R Z2406 u48 48)⟩,⟨⟨(R u91 Z506 91),Z3327,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1174,Z4129,Z1174,Z1174⟩,Z1838,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),Z3635,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1419,(R u71 Z2000 71),Z2736⟩,⟨⟨(R u65 Z830 65),Z3931,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1565 91),(R Z2221 u123 123),Z2844⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3955,Z894,Z894⟩,(R (R Z1609 u64 64) u160 160),(R Z2301 u173 173)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3225,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z4038,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,(R u112 Z2464 112)⟩,⟨⟨Z556,Z3417,Z556,Z556⟩,⟨(R u57 Z1235 57),Z4157,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1886,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z3753,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2060,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z939 91),Z3975,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1628,(R Z2327 u125 125)⟩,⟨⟨(R u1 Z383 1),(R (R Z3263 u123 123) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z4086,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,(R u112 Z2483 112)⟩,⟨⟨Z592,Z3495,Z592,Z592⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u6 Z1924 6),Z2677⟩,⟨⟨Z739,Z3895,Z739,Z739⟩,Z1511,(R Z2112 u106 106),Z2797⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3099 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3997,Z981,Z981⟩,(R u1 Z1656 1),(R u112 Z2369 112)⟩,⟨⟨(R u90 Z453 90),(R u112 Z3307 112),(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u71 Z1146 71),Z4106,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u121 Z2528 121)⟩,⟨⟨Z625,Z3581,Z625,Z625⟩,(R u91 Z1407 91),(R u7 Z1971 7),Z2693⟩,⟨⟨Z792,Z3915,Z792,Z792⟩,Z1537,Z2197,(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3178,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4015,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u42 Z1698 42),(R u112 Z2411 112)⟩,⟨⟨(R u91 Z516 91),Z3353,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1186,Z4134,Z1186,Z1186⟩,Z1842,Z2571⟩,⟨⟨(R u70 Z667 70),Z3645,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1429,Z2005,Z2745⟩,⟨⟨Z845,Z3935,Z845,Z845⟩,Z1570,(R u112 Z2256 112),Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2856,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z870 u26 26),Z3940,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1576,(R u112 Z2267 112)⟩,⟨⟨(R u7 Z297 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1041,Z4023,Z1041,Z1041⟩,(R u42 Z1710 42),(R u112 Z2416 112)⟩,⟨⟨Z529,Z3376,Z529,Z529⟩,⟨Z1198,Z4139,Z1198,Z1198⟩,Z1850,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3689,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u157 157),(R Z2035 u48 48),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2892,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3962,Z911,Z911⟩,Z1614,Z2307⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z4044,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,(R u112 Z2470 112)⟩,⟨⟨Z566,Z3441,Z566,Z566⟩,⟨(R u90 (R Z1316 u89 89) 90),Z4162,(R u90 (R Z1316 u89 89) 90),(R u90 (R Z1316 u89 89) 90)⟩,(R Z1900 u69 69),Z2630⟩,⟨⟨(R u71 Z714 71),Z3811,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1484,(R u57 (R u42 Z2074 42) 57),Z2784⟩⟩,⟨⟨⟨Z163,(R u57 Z2925 57),Z163,Z163⟩,⟨Z954,Z3980,Z954,Z954⟩,Z1634,(R u42 Z2336 42)⟩,⟨⟨(R u65 Z403 65),Z3295,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z4092,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,Z2488⟩,⟨⟨(R Z604 u5 5),Z3517,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1375,(R u70 Z1941 70),Z2682⟩,⟨⟨Z766,Z3900,Z766,Z766⟩,Z1517,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2804⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3104 u122 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z4004,Z992,Z992⟩,(R u65 Z1675 65),Z2394⟩,⟨⟨Z481,Z3317,Z481,Z481⟩,⟨(R u71 Z1155 71),Z4111,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1828,Z2541⟩,⟨⟨(R u6 Z641 6),Z3606,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1412 90),(R u7 Z1978 7),Z2698⟩,⟨⟨(R u1 Z808 1),Z3922,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1550,Z2209,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z876 90),Z3944,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1587,Z2276⟩,⟨⟨(R u71 Z303 71),Z3204,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4028,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,Z2421⟩,⟨⟨Z539,Z3384,Z539,Z539⟩,⟨Z1207,Z4150,Z1207,Z1207⟩,(R (R Z1875 u5 5) u53 53),(R Z2593 u122 122)⟩,⟨⟨Z686,Z3696,Z686,Z686⟩,(R Z1454 u157 157),(R u112 Z2042 112),Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2900,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z926 91),Z3968,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1619,Z2315⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3246,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4077,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1768,(R u112 Z2475 112)⟩,⟨⟨Z575,Z3470,Z575,Z575⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4166,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,(R u6 Z1912 6),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3820,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1496,(R u57 Z2081 57),Z2788⟩⟩,⟨⟨⟨Z189,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z189,Z189⟩,⟨Z963,Z3988,Z963,Z963⟩,Z1638,(R u42 Z2348 42)⟩,⟨⟨(R Z417 u89 89),Z3299,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u7 Z1126 7),(R Z4097 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1798,(R u57 Z2502 57)⟩,⟨⟨Z610,Z3546,Z610,Z610⟩,Z1395,(R u70 Z1950 70),Z2686⟩,⟨⟨(R u112 Z772 112),Z3904,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1522,Z2170,Z2812⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z3117 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z4008,Z998,Z998⟩,(R u65 Z1682 65),Z2399⟩,⟨⟨Z501,Z3321,Z501,Z501⟩,⟨Z1168,Z4126,Z1168,Z1168⟩,Z1832,Z2560⟩,⟨⟨(R u6 Z648 6),Z3613,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1416 90),(R u71 Z1994 71),Z2730⟩,⟨⟨(R u65 Z821 65),Z3928,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1562,Z2218,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3952,Z884,Z884⟩,Z1595,(R Z2298 u173 173)⟩,⟨⟨(R u71 Z311 71),(R (R Z3209 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),Z4034,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1743 u106 106),Z2427⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3390,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1214,Z4154,Z1214,Z1214⟩,Z1881,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3749,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,Z2049,Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z933 91),Z3972,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1625,Z2324⟩,⟨⟨(R u1 Z376 1),(R (R Z3259 u123 123) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4083,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,(R u112 Z2480 112)⟩,⟨⟨Z579,Z3488,Z579,Z579⟩,(R u91 Z1356 91),(R u6 Z1920 6),Z2674⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u90 Z1508 90),(R u121 Z2106 121),Z2793⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3095,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z977 u52 52) u148 148),Z3992,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u1 Z1647 1),(R u112 Z2359 112)⟩,⟨⟨(R u42 Z434 42),(R u112 Z3304 112),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u71 Z1139 71),Z4101,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1812,(R u121 Z2522 121)⟩,⟨⟨Z618,Z3557,Z618,Z618⟩,(R u91 (R u90 Z1404 90) 91),(R u7 Z1965 7),Z2690⟩,⟨⟨(R u112 Z781 112),Z3912,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1531,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2823⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3166,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4012,Z1003,Z1003⟩,Z1693,(R Z2407 u48 48)⟩,⟨⟨Z507,Z3328,Z507,Z507⟩,⟨Z1176,Z4130,Z1176,Z1176⟩,Z1839,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z656 u142 142),Z3641,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1420,(R u71 Z2002 71),Z2738⟩,⟨⟨(R u65 Z834 65),Z3932,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1566 91),(R Z2222 u123 123),Z2845⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z2885 u52 52) u64 64) u184 184),Z35,Z35⟩,⟨Z898,Z3956,Z898,Z898⟩,(R (R Z1610 u64 64) u160 160),(R Z2302 u173 173)⟩,⟨⟨Z315,Z3226,Z315,Z315⟩,⟨(R u6 Z1067 6),Z4039,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1748,(R u112 Z2466 112)⟩,⟨⟨Z557,Z3422,Z557,Z557⟩,⟨(R (R Z1237 u26 26) u27 27),(R Z4158 u53 53),(R (R Z1237 u26 26) u27 27),(R (R Z1237 u26 26) u27 27)⟩,Z1889,Z2623⟩,⟨⟨(R u7 Z703 7),Z3754,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1479 u89 89) u125 125),Z2064,Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z942 91),Z3976,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1629,(R Z2328 u125 125)⟩,⟨⟨(R u1 Z385 1),Z3291,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z4087,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,(R u112 Z2484 112)⟩,⟨⟨Z596,Z3498,Z596,Z596⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u6 Z1925 6),Z2678⟩,⟨⟨Z745,Z3896,Z745,Z745⟩,(R u90 Z1512 90),(R u42 Z2122 42),Z2800⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3100 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z3998,Z984,Z984⟩,(R u1 Z1658 1),(R u112 Z2371 112)⟩,⟨⟨(R u90 Z459 90),Z3308,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u71 Z1148 71),Z4107,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u121 Z2529 121)⟩,⟨⟨(R Z627 u69 69),Z3582,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1408 91),(R u7 Z1973 7),Z2694⟩,⟨⟨(R u1 Z795 1),Z3916,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1538,Z2198,(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1034,Z4018,Z1034,Z1034⟩,(R u42 Z1701 42),(R u112 Z2412 112)⟩,⟨⟨(R u91 Z519 91),Z3357,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1187,(R Z4135 u53 53),Z1187,Z1187⟩,Z1846,Z2579⟩,⟨⟨(R u70 Z668 70),Z3651,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1431,Z2011,(R Z2747 u125 125)⟩,⟨⟨Z849,Z3936,Z849,Z849⟩,(R u91 Z1571 91),Z2257,Z2850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
