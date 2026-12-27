import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2458773 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 811059) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 3309935) (lf 11476967587) (lf 11476967587)) (lf 1135011022429847708) (lf 122610379350171)) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 101716705222793) (lf 16643981317) (lf 101716705222793) (lf 101716705222793)) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 47830836387863) (lf 3309861) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 16643981329) (lf 11879702695) (lf 11879702695)) (lf 129207314784459) (lf 1612349146651181126)) (node (node (lf 6241361941) (lf 3375433) (lf 6241361941) (lf 6241361941)) (node (lf 8120639529) (lf 138551887888456) (lf 8120639529) (lf 8120639529)) (lf 1794261) (lf 15906726117))) (node (node (node (lf 873787397950718084) (lf 1153058409375531192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 3187075) (lf 125905424130211) (lf 125905424130211)) (lf 17114325167) (lf 12839366271999003951132)) (node (node (lf 927837191354318982) (lf 3178761) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 12482723847) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 1585320401457250336)) (node (node (lf 31338296188951) (lf 3457325) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879686313) (lf 128653061865496) (lf 11879686313) (lf 11879686313)) (lf 14027432139) (lf 128108608659657)) (node (node (lf 2214846487) (lf 3473749) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399019) (lf 136353804124246) (lf 34638710399019) (lf 34638710399019)) (lf 14832836821) (lf 9298226494919463764140))) (node (node (node (lf 1237127) (lf 140754468700348) (lf 1237127) (lf 1237127)) (node (lf 10846892702916925472774) (lf 57349) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1597507) (lf 139103322218653)) (node (node (lf 10109040946669330530323) (lf 3178773) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 4094009387) (lf 15704342535) (lf 4094009387) (lf 4094009387)) (lf 1646665) (lf 6913040483)) (node (node (lf 6789122479188201341064) (lf 3506485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93089501971846011145191444) (lf 139649252048936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6375989323) (lf 15638012073)) (node (node (lf 14966579355) (lf 3277151) (lf 14966579355) (lf 14966579355)) (node (lf 104466222637210) (lf 126459138850916) (lf 104466222637210) (lf 104466222637210)) (lf 122610110881943) (lf 16040911055))) (node (node (node (lf 368669) (lf 140754603065534) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 13422362629) (lf 26940786663461) (lf 26940786663461)) (lf 46734412128323) (lf 69825364418591)) (node (node (lf 83417800140907063963435012) (lf 3244315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 13422362641) (lf 12684992677) (lf 12684992677)) (lf 119310502109321) (lf 1603340847750594596)) (node (node (lf 120409073885339) (lf 3473729) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416508055) (lf 14631256122) (lf 12416508055) (lf 12416508055)) (lf 1712209) (lf 130857723322570)) (node (node (lf 123705863938201) (lf 3408231) (lf 123705863938201) (lf 123705863938201)) (lf 8389107765) (lf 136904298930389) (lf 17248936169)))) (node (node (node (node (lf 548883) (lf 25233924152) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 3391859) (lf 29139809902627) (lf 29139809902627)) (lf 4228341791) (lf 14967070875)) (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 17046683653) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670170696942895236) (lf 8265145767599913156766)) (node (node (lf 10268893331) (lf 3309863) (lf 10268893331) (lf 10268893331)) (node (lf 12819226795) (lf 17046683665) (lf 12819226795) (lf 12819226795)) (lf 981897982156300482) (lf 1612349146650951718)) (node (node (lf 10537361557) (lf 3490121) (lf 10537361557) (lf 10537361557)) (node (lf 12416622745) (lf 123159530176596) (lf 12416622745) (lf 12416622745)) (lf 1761475) (lf 139104127639781))) (node (node (node (lf 303109) (lf 208915598770268) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (lf 4228358193) (lf 123709890977997)) (node (node (lf 401425) (lf 3195149) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 14227767303) (lf 129205167038635) (lf 129205167038635)) (lf 113812943986883) (lf 123710025179297)) (node (node (lf 10330428900450345598984) (lf 3260721) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3557187603) (lf 98967321215016) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 15638257833)) (node (node (lf 4228112411) (lf 3408215) (lf 4228112411) (lf 4228112411)) (node (lf 34638576115739) (lf 15302606948) (lf 34638576115739) (lf 34638576115739)) (lf 14295802005) (lf 61030076833839))) (node (node (node (lf 79790579942186610048679940) (lf 69826438225983) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 139269) (lf 96218610196643) (lf 96218610196643)) (lf 5033746499) (lf 8265136760400524181660)) (node (node (lf 10403111059) (lf 3162391) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 16912449543) (lf 7315267629) (lf 7315267629)) (lf 12101424440460528091144) (lf 7181492323)) (node (node (lf 7969822190145161576584) (lf 3440955) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 117659824472116) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 61030211084387)) (node (node (lf 8191210140627843104918) (lf 3408225) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 139653278580836) (lf 1548349) (lf 1548349)) (lf 999917878962077846) (lf 140203773485287))) (node (node (node (lf 1286289) (lf 141304359002361) (lf 1286289) (lf 1286289)) (node (lf 31339370061861) (lf 14362001413) (lf 31339370061861) (lf 31339370061861)) (lf 55530505183301) (lf 123710025195727)) (node (node (lf 99516071190675) (lf 3490077) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 14362001425) (lf 1433647) (lf 1433647)) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 120409073868947) (lf 3391811) (lf 120409073868947) (lf 120409073868947)) (node (lf 12752191638) (lf 128655343566906) (lf 12752191638) (lf 12752191638)) (lf 12396644407632502292496) (lf 130857655943338)) (node (node (lf 1008894837687255184) (lf 3539303) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 68723570810909) (lf 136903762026649) (lf 17248919785)))) (node (node (node (node (lf 1335429) (lf 141303956185305) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 3252619) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 1810525)) (node (node (lf 1433745) (lf 3326211) (lf 1433745) (lf 1433745)) (node (lf 25841543503907) (lf 1105937) (lf 25841543503907) (lf 25841543503907)) (lf 47833655337027) (lf 1843297)) (node (node (lf 14429642899) (lf 3457321) (lf 14429642899) (lf 14429642899)) (node (lf 16040583343) (lf 102264782405656) (lf 16040583343) (lf 16040583343)) (lf 6241755211) (lf 131407143297191)) (node (node (lf 12684894365) (lf 3293515) (lf 12684894365) (lf 12684894365)) (node (lf 16711622809) (lf 136353669906516) (lf 16711622809) (lf 16711622809)) (lf 981902380739608722) (lf 139104127639725))) (node (node (node (lf 1351813) (lf 1711436585126035516) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 3539325) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4094107681) (lf 139103053766869)) (node (node (lf 1450129) (lf 3326221) (lf 1450129) (lf 1450129)) (node (lf 129205167022243) (lf 1785863) (lf 129205167022243) (lf 129205167022243)) (lf 127008023060679) (lf 141302345474209)) (node (node (lf 101715631349911) (lf 3227955) (lf 101715631349911) (lf 101715631349911)) (node (lf 1482805) (lf 117659019165736) (lf 1482805) (lf 1482805)) (lf 15906480325) (lf 16712016101)) (node (node (lf 6375858207) (lf 3539287) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455803985946) (lf 16913219708) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 52232641372183) (lf 69826438291503))) (node (node (node (lf 6198790635083801870468) (lf 1720444884026638398) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 10200743941) (lf 127005338443943) (lf 127005338443943)) (lf 13624713411) (lf 9298167940976408625308)) (node (node (lf 29138736029715) (lf 3375385) (lf 29138736029715) (lf 29138736029715)) (node (lf 90673421238059478307651620) (lf 10200743953) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 114912455614661) (lf 7181459491)) (node (node (lf 1270031589472165906) (lf 3309885) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 846777897163456660) (lf 126455917625396) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040730831) (lf 61030076801067)) (node (node (lf 6509830175) (lf 3309923) (lf 6509830175) (lf 6509830175)) (node (lf 8389107771) (lf 139653412798566) (lf 8389107771) (lf 8389107771)) (lf 119311441764505) (lf 140203773485231))) (node (node (node (lf 1417349) (lf 141304358969569) (lf 1417349) (lf 1417349)) (node (lf 10920688686960707141640) (lf 15033171973) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97926681079912863791333380) (lf 140202833862871)) (node (node (lf 117108525703317) (lf 3211553) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 15033171985) (lf 7449485359) (lf 7449485359)) (lf 1663051) (lf 129757943210180)) (node (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 116561655005256) (lf 1515577) (lf 1515577)) (lf 14027448521) (lf 59930565189677)) (node (node (lf 3422855203) (lf 3457387) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 136903761928345) (lf 17248886993)))) (node (node (node (node (lf 1597575) (lf 140754200363224) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 3449251) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325087) (lf 68725987057741)) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 11274616839) (lf 58827831861283) (lf 58827831861283)) (lf 56630687899719) (lf 53332555735073)) (node (node (lf 18143619768341) (lf 3195179) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288703017) (lf 14630977560) (lf 3288703017) (lf 3288703017)) (lf 7315529805) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 3342673) (lf 14832607389) (lf 14832607389)) (node (lf 136901614182553) (lf 123159664394326) (lf 136901614182553) (lf 136901614182553)) (lf 186923151433748) (lf 16980484301))) (node (node (node (lf 188423) (lf 141304224522429) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3441023) (lf 1368103) (lf 1368103)) (lf 1441185969646010400) (lf 123709890928845)) (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 15301640199) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7896134315035445444742) (lf 9445746397716005191840)) (node (node (lf 119307817394325) (lf 3375413) (lf 119307817394325) (lf 119307817394325)) (node (lf 29140480991253) (lf 126455112319016) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 136904835899561)) (node (node (lf 12819112095) (lf 3277149) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559963) (lf 128657893703776) (lf 105016045559963) (lf 105016045559963)) (lf 1540282755446259734) (lf 17114718443))) (node (node (node (lf 368657) (lf 141304358887615) (lf 368657) (lf 368657)) (node (lf 15503515811) (lf 12080021509) (lf 15503515811) (lf 15503515811)) (lf 1663171) (lf 53332690001951)) (node (node (lf 29139004497941) (lf 3490073) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 12080021521) (lf 15906218155) (lf 15906218155)) (lf 114912455614601) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366241058964) (lf 139650057355316) (lf 103366241058964) (lf 103366241058964)) (lf 14966972615) (lf 13355929156955920744490)) (node (node (lf 87046200935750735069642768) (lf 3457381) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723570860077) (lf 138555109113976) (lf 68723570860077) (lf 68723570860077)) (lf 136903762043081) (lf 16040960233))) (node (node (node (lf 1679533) (lf 17249050849) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 15435874309) (lf 97318121824421) (lf 97318121824421)) (lf 125907571876035) (lf 122610245099727)) (node (node (lf 7822230218758660702340) (lf 3391779) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243495) (lf 15435874321) (lf 4228243495) (lf 4228243495)) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3162439) (lf 2214830101) (lf 2214830101)) (node (lf 31339638497305) (lf 125357748158536) (lf 31339638497305) (lf 31339638497305)) (lf 15101206733) (lf 68726792429613)) (node (node (lf 3422904355) (lf 3342701) (lf 3422904355) (lf 3422904355)) (lf 139100905971869) (lf 9150562459341049888920) (lf 1071986469257216176))))) (node (node (node (node (node (lf 286725) (lf 24831082546) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 3342703) (lf 11476983971) (lf 11476983971)) (lf 1135011022027194524) (lf 14832853195)) (node (node (lf 385031) (lf 3195139) (lf 385031) (lf 385031)) (node (lf 128105521225897) (lf 16644087928) (lf 128105521225897) (lf 128105521225897)) (lf 125908377215173) (lf 140202699579599)) (node (node (lf 47830836371475) (lf 3162407) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819243183) (lf 16644186232) (lf 12819243183) (lf 12819243183)) (lf 129206509461699) (lf 1612349146651181094)) (node (node (lf 6241624093) (lf 3408201) (lf 6241624093) (lf 6241624093)) (node (lf 8120639513) (lf 139651399532616) (lf 8120639513) (lf 8120639513)) (lf 1745091) (lf 16980484331))) (node (node (node (lf 1089541) (lf 1153058409375531192) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 3219847) (lf 99517413499043) (lf 99517413499043)) (lf 17114325151) (lf 12839492374438441746460)) (node (node (lf 1187857) (lf 3211529) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 12483354682) (lf 129204361732267) (lf 129204361732267)) (lf 98530627489893313900199942) (lf 1585320401323032608)) (node (node (lf 18143619751945) (lf 3522861) (lf 18143619751945) (lf 18143619751945)) (node (lf 797232803100295312) (lf 136349643374616) (lf 797232803100295312) (lf 797232803100295312)) (lf 13758980293) (lf 128108608659625)) (node (node (lf 4228128799) (lf 3490133) (lf 4228128799) (lf 4228128799)) (node (lf 34638710399003) (lf 138552827412566) (lf 34638710399003) (lf 34638710399003)) (lf 14564368581) (lf 1957999))) (node (node (node (lf 1368199) (lf 139104060407996) (lf 1368199) (lf 1368199)) (node (lf 10847144904496058220550) (lf 1105925) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 4765294659) (lf 139103053717709)) (node (node (lf 10134659219) (lf 3195157) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 15704580202) (lf 7315234859) (lf 7315234859)) (lf 44535120453701) (lf 7181475939)) (node (node (lf 7969714099905612644488) (lf 3522869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782372) (lf 102266661453876) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731147) (lf 136904835670185)) (node (node (lf 12819095703) (lf 3318163) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 128658162139236) (lf 855787295844155546) (lf 855787295844155546)) (lf 14967038103) (lf 16040911023))) (node (node (node (lf 630813) (lf 140754602934462) (lf 630813) (lf 630813)) (node (lf 31338833174565) (lf 13422862408) (lf 31338833174565) (lf 31338833174565)) (lf 55530505150531) (lf 12913153249393488019486)) (node (node (lf 83418980732527781374738436) (lf 3277083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 13422960712) (lf 15906218149) (lf 15906218149)) (lf 128107668971721) (lf 1603336999258325028)) (node (node (lf 102815008776339) (lf 3522881) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819161239) (lf 123157785346106) (lf 12819161239) (lf 12819161239)) (lf 53331750412361) (lf 130857723322538)) (node (node (lf 725166411895472272) (lf 3424615) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107757) (lf 123709622493337) (lf 16040927441)))) (node (node (node (node (lf 548899) (lf 25233924152) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 3424627) (lf 55528088969251) (lf 55528088969251)) (lf 8523341883) (lf 122610245001371)) (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 17046741118) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670172895966150788) (lf 9371954918371161194654)) (node (node (lf 10671562903) (lf 3375401) (lf 10671562903) (lf 10671562903)) (node (lf 16040452267) (lf 17046839422) (lf 16040452267) (lf 16040452267)) (lf 1053955576194228418) (lf 13208364209366475784230)) (node (node (lf 12684861595) (lf 3162443) (lf 12684861595) (lf 12684861595)) (node (lf 16711622837) (lf 125358553464916) (lf 16711622837) (lf 16711622837)) (lf 1761427) (lf 130307900350669))) (node (node (node (lf 565253) (lf 208915598770236) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 3441021) (lf 125905692598437) (lf 125905692598437)) (lf 4228358177) (lf 139103322218715)) (node (node (lf 663569) (lf 3244301) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 14228185172) (lf 102816082649251) (lf 102816082649251)) (lf 127007083520195) (lf 141302345490641)) (node (node (lf 10330428900450345582600) (lf 3309873) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840803) (lf 102265856147496) (lf 3959840803) (lf 3959840803)) (lf 14832771277) (lf 136904835915977)) (node (node (lf 6375596059) (lf 3424599) (lf 6375596059) (lf 6375596059)) (node (lf 32439015923739) (lf 15436824678) (lf 32439015923739) (lf 32439015923739)) (lf 121510599237781) (lf 69826438324303))) (node (node (node (lf 79791760533807327459983364) (lf 210015244632158) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11342766243) (lf 1187845) (lf 11342766243) (lf 11342766243)) (lf 6644359235) (lf 9298167940976811344028)) (node (node (lf 1237139) (lf 3211543) (lf 1237139) (lf 1237139)) (node (lf 4094009381) (lf 16912539772) (lf 4094009381) (lf 4094009381)) (lf 1477220814650114056) (lf 6913024067)) (node (node (lf 7969822190145161560200) (lf 3522875) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 14631206964) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448523) (lf 61030211084363)) (node (node (lf 1318945) (lf 3440993) (lf 1318945) (lf 1318945)) (node (lf 4094124085) (lf 128658296356966) (lf 4094124085) (lf 4094124085)) (lf 123709622509781) (lf 131407411994831))) (node (node (node (lf 1417361) (lf 17249067261) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 14362386518) (lf 26940786647049) (lf 26940786647049)) (lf 55531042054213) (lf 140202833862875)) (node (node (lf 117108257235091) (lf 3522845) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 14362484822) (lf 3288719403) (lf 3288719403)) (lf 8560262138234951729288) (lf 130307766132901)) (node (node (lf 837756402579759250) (lf 3424579) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12349390998) (lf 136351925076026) (lf 12349390998) (lf 12349390998)) (lf 114912858317001) (lf 1941613)) (node (node (lf 1335331) (lf 3359083) (lf 1335331) (lf 1335331)) (lf 95509714816837451367415836) (lf 136904298930377) (lf 15906709713)))) (node (node (node (node (lf 1597573) (lf 141303956185273) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 3375481) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 53332555767885)) (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 32438747504683) (lf 1187975) (lf 32438747504683) (lf 32438747504683)) (lf 56629748359235) (lf 53332690051153)) (node (node (lf 14429708439) (lf 3506473) (lf 14429708439) (lf 14429708439)) (node (lf 8781505959783715651750) (lf 109961363914776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497035) (lf 130857454854342)) (node (node (lf 14832378013) (lf 3342667) (lf 14832378013) (lf 14832378013)) (node (lf 101716973658265) (lf 138552693194836) (lf 101716973658265) (lf 101716973658265)) (lf 1744981) (lf 16980484325))) (node (node (node (lf 1613957) (lf 1711436585126035516) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 3359103) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4094042145) (lf 121510733455517)) (node (node (lf 1712273) (lf 3162383) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 1785991) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486173379) (lf 141302345441441)) (node (node (lf 119307817394327) (lf 3277107) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339638579221) (lf 14631108648) (lf 31339638579221) (lf 31339638579221)) (lf 15906611405) (lf 15638241481)) (node (node (lf 86441664369572614550798358) (lf 3178845) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11584825526706189451290) (lf 17047437438) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 188022797295686) (lf 13503516619794991923246))) (node (node (node (lf 7379382255801213173892) (lf 1720444884026638398) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503532199) (lf 10201636888) (lf 15503532199) (lf 15503532199)) (lf 1614019) (lf 1826911)) (node (node (lf 46730922074131) (lf 3408153) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 10201735192) (lf 11879686315) (lf 11879686315)) (lf 119310502125765) (lf 106993846205060452603936802)) (node (node (lf 1270046982769180699) (lf 3162431) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 103366442524836) (lf 128654940913716) (lf 103366442524836) (lf 103366442524836)) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 2214830105) (lf 3375461) (lf 2214830105) (lf 2214830105)) (node (lf 33539064504365) (lf 136355146301546) (lf 33539064504365) (lf 33539064504365)) (lf 123709622509769) (lf 140203773452495))) (node (node (node (lf 1679493) (lf 17249067233) (lf 1679493) (lf 1679493)) (node (lf 10920724715757726105608) (lf 15033475168) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 97926681115943859833552900) (lf 123710025162911)) (node (node (lf 117110136316053) (lf 3277089) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 15033573472) (lf 3154468903) (lf 3154468903)) (lf 58829174300739) (lf 129757943210148)) (node (node (lf 2214830107) (lf 3195205) (lf 2214830107) (lf 2214830107)) (node (lf 3825639465) (lf 117661166649416) (lf 3825639465) (lf 3825639465)) (lf 15101206735) (lf 68726792478797)) (node (node (lf 6644080675) (lf 3178861) (lf 6644080675) (lf 6644080675)) (lf 139100906021037) (lf 9150593986187843240136) (lf 17248886961)))) (node (node (node (node (lf 1335443) (lf 140754200363192) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 3473785) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17114325179) (lf 68725987057693)) (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 11275395112) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 47834057990211) (lf 1585320401457348688)) (node (node (lf 13745439023113) (lf 3244331) (lf 13745439023113) (lf 13745439023113)) (node (lf 11215841098488869093392) (lf 123155503644696) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755205) (lf 130857387475110)) (node (node (lf 8117414157133615939732) (lf 3375445) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116994424494424216) (lf 125358687682646) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 186922681532436) (lf 16980484269))) (node (node (node (lf 319495) (lf 139104127525053) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 3473791) (lf 56627600613411) (lf 56627600613411)) (lf 1441185969645944864) (lf 139103322218709)) (node (node (lf 3422724115) (lf 3293455) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 15301927012) (lf 1417261) (lf 1417261)) (lf 8486430125394151096454) (lf 9445746397716005126304)) (node (node (lf 101715094446217) (lf 3391797) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538930286629) (lf 128654135607336) (lf 33538930286629) (lf 33538930286629)) (lf 6376005711) (lf 128108474212521)) (node (node (lf 14966595743) (lf 3342685) (lf 14966595743) (lf 14966595743)) (node (lf 103916399583387) (lf 136354475212896) (lf 103916399583387) (lf 103916399583387)) (lf 1540282755446259734) (lf 16040943823))) (node (node (node (lf 630801) (lf 141304358756543) (lf 630801) (lf 630801)) (node (lf 15503581351) (lf 12080685108) (lf 15503581351) (lf 15503581351)) (lf 1613893) (lf 69825498701903)) (node (node (lf 46731190542357) (lf 3522841) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 12080783412) (lf 11879686309) (lf 11879686309)) (lf 119311039013061) (lf 55531981545509)) (node (node (lf 120407194837147) (lf 3375425) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 109963645616186) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714439) (lf 13355938164155175485482)) (node (node (lf 88521357631641) (lf 3506533) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570860061) (lf 139654620758136) (lf 68723570860061) (lf 68723570860061)) (lf 119311441666201) (lf 17248936173))) (node (node (node (lf 918828892453732484) (lf 17249018081) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 15436128358) (lf 128104447402149) (lf 128104447402149)) (lf 117111747289283) (lf 140202699612375)) (node (node (lf 7822230220957683957892) (lf 3178789) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 15436226662) (lf 7449468967) (lf 7449468967)) (lf 129206509478091) (lf 1892455)) (node (node (lf 4093911069) (lf 3211591) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 126457259802696) (lf 66524279119913) (lf 66524279119913)) (lf 15101206729) (lf 13429720636300764741676)) (node (node (lf 6644129827) (lf 3162479) (lf 6644129827) (lf 6644129827)) (lf 851282596235411612) (lf 9150593986187843141784) (lf 1153052362329948336))))) (node (node (node (node (node (lf 155655) (lf 2039929) (lf 155655) (lf 155655)) (node (lf 93469629776035) (lf 3482023) (lf 93469629776035) (lf 93469629776035)) (lf 1564735) (lf 14832853147)) (node (node (lf 647175) (lf 3219847) (lf 647175) (lf 647175)) (node (lf 6789194545579406164104) (lf 16912449541) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377247941) (lf 140202699579551)) (node (node (lf 10256524826167014998022) (lf 3211559) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040468655) (lf 16912449553) (lf 16040468655) (lf 16040468655)) (lf 129207314800843) (lf 13208364209366475784230)) (node (node (lf 85837127663781805736280084) (lf 3424585) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279021593) (lf 117661971955796) (lf 66524279021593) (lf 66524279021593)) (lf 1745043) (lf 15906726093))) (node (node (node (lf 73733) (lf 2072701) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 3375485) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196232862) (lf 12839492372788570325020)) (node (node (lf 139273) (lf 3227913) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 13422362631) (lf 102815948431523) (lf 102815948431523)) (lf 98531217785703672605851654) (lf 123710025179345)) (node (node (lf 10330428900450345598996) (lf 3178801) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959857203) (lf 138548666662936) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 16712016103)) (node (node (lf 6375612447) (lf 3539285) (lf 6375612447) (lf 6375612447)) (node (lf 33539064487979) (lf 139652339056726) (lf 33539064487979) (lf 33539064487979)) (lf 14564368533) (lf 69826438324327))) (node (node (node (lf 1630343) (lf 1153060608667254972) (lf 1630343) (lf 1630343)) (node (lf 10847144907794660253702) (lf 1089543) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 5033730115) (lf 139103053717661)) (node (node (lf 10403094675) (lf 3227925) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 16643981319) (lf 3288703013) (lf 3288703013)) (lf 44535120437257) (lf 6778806339)) (node (node (lf 7969822190145161576596) (lf 3359035) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782356) (lf 109963242962996) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989319) (lf 9150634525732254580904)) (node (node (lf 14966579351) (lf 3342687) (lf 14966579351) (lf 14966579351)) (node (lf 103366643761306) (lf 136354743648356) (lf 103366643761306) (lf 103366643761306)) (lf 14430036119) (lf 17114718415))) (node (node (node (lf 630829) (lf 1153061708313116862) (lf 630829) (lf 630829)) (node (lf 22542605918217) (lf 14227767301) (lf 22542605918217) (lf 22542605918217)) (lf 55531042021443) (lf 12913288357932668928030)) (node (node (lf 83418980840616371454885892) (lf 3391773) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906349229) (lf 14227767313) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443769540) (lf 13134568224772871192612)) (node (node (lf 120407194820755) (lf 3547567) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954029718) (lf 125356808634426) (lf 104465954029718) (lf 104465954029718)) (lf 53331750395977) (lf 1071986469458493610)) (node (node (lf 1008894837821505680) (lf 3457383) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8389107741) (lf 136903762026697) (lf 16040927409)))) (node (node (node (node (lf 9518817198302440767492) (lf 25233924152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 3473779) (lf 55528894275619) (lf 55528894275619)) (lf 8523341871) (lf 14698504347)) (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 139271) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412670172896167501956) (lf 9371954918370892693662)) (node (node (lf 14429659287) (lf 3408169) (lf 14429659287) (lf 14429659287)) (node (lf 12819226791) (lf 92369177608216) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 131407277777063)) (node (node (lf 14832345243) (lf 3195211) (lf 14832345243) (lf 14832345243)) (node (lf 12416524441) (lf 126458065109076) (lf 12416524441) (lf 12416524441)) (lf 1794243) (lf 130307900350637))) (node (node (node (lf 1122437) (lf 208915598639164) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 3473789) (lf 125906229469349) (lf 125906229469349)) (lf 4228325409) (lf 123709890977949)) (node (node (lf 1187977) (lf 3260685) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 14362001415) (lf 129204361715875) (lf 129204361715875)) (lf 118211393167559) (lf 123709890961617)) (node (node (lf 88520954929301) (lf 3162419) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840787) (lf 109962437656616) (lf 3959840787) (lf 3959840787)) (lf 15906513101) (lf 136904835915945)) (node (node (lf 4228112407) (lf 3473751) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455804051498) (lf 15705260138) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 990910679573102740) (lf 69826438324271))) (node (node (node (lf 79791760605864921497911300) (lf 210015244632126) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 1089553) (lf 127004935774371) (lf 127004935774371)) (lf 11880144576919061954627) (lf 9298167940976811278492)) (node (node (lf 1269907) (lf 3227927) (lf 1269907) (lf 1269907)) (node (lf 7315234853) (lf 17046683655) (lf 7315234853) (lf 7315234853)) (lf 1477224663142154248) (lf 6913024035)) (node (node (lf 1269787) (lf 3178813) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 123157382692916) (lf 103916265447589) (lf 103916265447589)) (lf 14027448519) (lf 61030211084331)) (node (node (lf 2214846489) (lf 3490145) (lf 2214846489) (lf 2214846489)) (node (lf 4094124077) (lf 136354877866086) (lf 4094124077) (lf 4094124077)) (lf 119311441764553) (lf 131407411994799))) (node (node (node (lf 1679505) (lf 141304359002337) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 1785861) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042086981) (lf 123710025195679)) (node (node (lf 117110136283283) (lf 3522847) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 1785873) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769480) (lf 128108474179749)) (node (node (lf 981871590655615122) (lf 3457347) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954029718) (lf 138550948364346) (lf 104465954029718) (lf 104465954029718)) (lf 14027448525) (lf 68726792478821)) (node (node (lf 2617548835) (lf 3391851) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 123709622395033) (lf 17248919761)))) (node (node (node (node (lf 1204359) (lf 141303956054201) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 3408249) (lf 55528894341157) (lf 55528894341157)) (lf 11732696719070832476190) (lf 68725987057749)) (node (node (lf 1302663) (lf 3416479) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 10200743943) (lf 58827831877675) (lf 58827831877675)) (lf 47834058006599) (lf 53332690051105)) (node (node (lf 7895918115861830975622) (lf 3522857) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 116558433779736) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 130857454854310)) (node (node (lf 12684861589) (lf 3178833) (lf 12684861589) (lf 12684861589)) (node (lf 136901614280873) (lf 139652204838996) (lf 136901614280873) (lf 136901614280873)) (lf 51132995510293) (lf 15906676941))) (node (node (node (lf 1105927) (lf 141304224653533) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 3383707) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806195463340117327904) (lf 139103053766861)) (node (node (lf 1204243) (lf 3211535) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 15033171975) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023044291) (lf 9445746397716005191888)) (node (node (lf 101715094462601) (lf 3309875) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538661834789) (lf 123156577386536) (lf 33538661834789) (lf 33538661834789)) (lf 8707854109071898132676) (lf 15638241449)) (node (node (lf 10805829787) (lf 3195229) (lf 10805829787) (lf 10805829787)) (node (lf 11584834533905444192282) (lf 125359358771296) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 188022797295638) (lf 13503584176538449985582))) (node (node (node (lf 7379454313395251101828) (lf 1720444884026638398) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745419427) (lf 11274616837) (lf 11745419427) (lf 11745419427)) (lf 13624729795) (lf 53332690001999)) (node (node (lf 46731190509587) (lf 3424537) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 11274616849) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 1876069)) (node (node (lf 1270046982634954770) (lf 3244351) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 103366442524820) (lf 136351522422836) (lf 103366442524820) (lf 103366442524820)) (lf 14966972619) (lf 13355938164705535475754)) (node (node (lf 6509830173) (lf 3391845) (lf 6509830173) (lf 6509830173)) (node (lf 33539064504349) (lf 138554169589866) (lf 33539064504349) (lf 33539064504349)) (lf 136904298930391) (lf 140203773452463))) (node (node (node (lf 1417373) (lf 17249050873) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145800) (lf 15301640197) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 112713432342723) (lf 140202833862863)) (node (node (lf 117110136348821) (lf 3326241) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 15301640209) (lf 4228243499) (lf 4228243499)) (lf 1486230763086635074) (lf 127558718357668)) (node (node (lf 1946378261) (lf 3227973) (lf 1946378261) (lf 1946378261)) (node (lf 3825639449) (lf 14631370824) (lf 3825639449) (lf 3825639449)) (lf 123709085556937) (lf 68726792478765)) (node (node (lf 2886000675) (lf 3195245) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 8265118743802991411352) (lf 1153052362330144976)))) (node (node (node (node (lf 1597587) (lf 140754200232120) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 3506553) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 68725718556749)) (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 12080021511) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630151012419) (lf 1585320401457348640)) (node (node (lf 31337759301653) (lf 3260715) (lf 31337759301653) (lf 31337759301653)) (node (lf 11879702701) (lf 125354526933016) (lf 11879702701) (lf 11879702701)) (lf 7315497029) (lf 15638257893)) (node (node (lf 1302559) (lf 3391829) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 126458199326806) (lf 1531963) (lf 1531963)) (lf 1531274456545656852) (lf 139104127590605))) (node (node (node (lf 581639) (lf 140754468831452) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 3506559) (lf 56628003282983) (lf 56628003282983)) (lf 1441185969377509408) (lf 123709890928797)) (node (node (lf 1812127763) (lf 3326223) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 15435874311) (lf 3288703019) (lf 3288703019)) (lf 8486466154191170060422) (lf 9445746397715736690848)) (node (node (lf 101715631349897) (lf 3424565) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339638464533) (lf 136350717116456) (lf 31339638464533) (lf 31339638464533)) (lf 7449747535) (lf 16712016073)) (node (node (lf 10671579287) (lf 3162463) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 138553498501216) (lf 105015911211163) (lf 105015911211163)) (lf 14564384967) (lf 16040943791))) (node (node (node (lf 237573) (lf 140203773386943) (lf 237573) (lf 237573)) (node (lf 8486285992611741450374) (lf 12482723845) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734143692867) (lf 69825498701855)) (node (node (lf 46732801155093) (lf 3162395) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 12482723857) (lf 12685025453) (lf 12685025453)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 102814874558611) (lf 3408193) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819308711) (lf 116560715481146) (lf 12819308711) (lf 12819308711)) (lf 16040845519) (lf 131407546245291)) (node (node (lf 123705863954589) (lf 3539301) (lf 123705863954589) (lf 123705863954589)) (node (lf 4094074925) (lf 139654889193596) (lf 4094074925) (lf 4094074925)) (lf 136903762043033) (lf 16040960209))) (node (node (node (lf 253969) (lf 1157564759124410592) (lf 253969) (lf 253969)) (node (lf 101716705222821) (lf 15704342533) (lf 101716705222821) (lf 101716705222821)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 1237015) (lf 3195173) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 15704342545) (lf 7449600047) (lf 7449600047)) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 6241394717) (lf 3227975) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119897) (lf 128656283091016) (lf 66524279119897) (lf 66524279119897)) (lf 8265082710607389065360) (lf 13429788191944845393964)) (node (node (lf 87650737709102135901454371) (lf 3211631) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022429913260) (lf 14967087323) (lf 1153052362061512880))))) (node (node (node (node (node (lf 286739) (lf 3080313) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 3359091) (lf 1351717) (lf 1351717)) (lf 4228341807) (lf 121510733373595)) (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 16912523388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7822338331541218279556) (lf 9371954918371161194702)) (node (node (lf 10256777031044682629126) (lf 3227943) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11745452199) (lf 16912621692) (lf 11745452199) (lf 11745452199)) (lf 129207314768067) (lf 1612345298024710182)) (node (node (lf 10805813403) (lf 3457353) (lf 10805813403) (lf 10805813403)) (node (lf 12416622761) (lf 14631469140) (lf 12416622761) (lf 12416622761)) (lf 1794263) (lf 15906726061))) (node (node (node (lf 172037) (lf 68726792364093) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 3391869) (lf 125906229436579) (lf 125906229436579)) (lf 4228358201) (lf 123709890978005)) (node (node (lf 270353) (lf 3178765) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 13422878792) (lf 129204227498147) (lf 129204227498147)) (lf 98531217821735768159698950) (lf 141302345490649)) (node (node (lf 10330428896601853558792) (lf 3211569) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187619) (lf 139648178307096) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 15638257865)) (node (node (lf 2080595991) (lf 3359063) (lf 2080595991) (lf 2080595991)) (node (lf 33539064422427) (lf 15034171488) (lf 33539064422427) (lf 33539064422427)) (lf 14832803989) (lf 61030076833871))) (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 10847144907794593103878) (lf 1106053) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6644342851) (lf 9298167940976811344076)) (node (node (lf 1220755) (lf 3277077) (lf 1220755) (lf 1220755)) (node (lf 4094042157) (lf 16644104312) (lf 4094042157) (lf 4094042157)) (lf 1477224663142154308) (lf 6778806307)) (node (node (lf 7969822186296669536392) (lf 3391803) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363446580124630417428) (lf 116560312827956) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731143) (lf 1925227)) (node (node (lf 14966841503) (lf 3375457) (lf 14966841503) (lf 14966841503)) (node (lf 104466155389082) (lf 138553766936676) (lf 104466155389082) (lf 104466155389082)) (lf 122609976533143) (lf 17114718383))) (node (node (node (lf 9887797121271134814212) (lf 140203706269886) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 14228168788) (lf 26940786663433) (lf 26940786663433)) (lf 46734412161093) (lf 123710025195735)) (node (node (lf 86321931657363) (lf 3440925) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 14228267092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7969930299079227113608) (lf 1603340847750348836)) (node (node (lf 120409073901723) (lf 3359043) (lf 120409073901723) (lf 120409073901723)) (node (lf 12752191654) (lf 126456320278586) (lf 12752191654) (lf 12752191654)) (lf 12396576851988690042896) (lf 129758144315562)) (node (node (lf 1008894837821472912) (lf 3506535) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 68723570810925) (lf 119311307448473) (lf 17248936145)))) (node (node (node (node (lf 1204357) (lf 25233924152) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 3506547) (lf 29140078370853) (lf 29140078370853)) (lf 8523341855) (lf 999920078253801626)) (node (node (lf 1302673) (lf 3293443) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 1187847) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 9371950412022486253726)) (node (node (lf 10671546515) (lf 3424553) (lf 10671546515) (lf 10671546515)) (node (lf 16040452263) (lf 98966247473176) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 128108608413863)) (node (node (lf 10805813397) (lf 3244363) (lf 10805813397) (lf 10805813397)) (node (lf 16711622825) (lf 128657088397396) (lf 16711622825) (lf 16711622825)) (lf 1794195) (lf 139104127639757))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 3506557) (lf 125906229502117) (lf 125906229502117)) (lf 4228259873) (lf 121510733455565)) (node (node (lf 1319057) (lf 3293453) (lf 1319057) (lf 1319057)) (node (lf 129205167055019) (lf 14362402902) (lf 129205167055019) (lf 129205167055019)) (lf 127007486189767) (lf 141302345474265)) (node (node (lf 119307280507029) (lf 3195187) (lf 119307280507029) (lf 119307280507029)) (node (lf 11289668610479358230546) (lf 116559507521576) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 14832738501) (lf 128108608430249)) (node (node (lf 6375596055) (lf 3490135) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455804051482) (lf 16644784248) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1761367) (lf 69826438291535))) (node (node (node (lf 110512261243017) (lf 210015244501054) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745435815) (lf 1187973) (lf 11745435815) (lf 11745435815)) (lf 13356277955) (lf 9298154428528259072156)) (node (node (lf 1220629) (lf 3277079) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 17046757502) (lf 7315365933) (lf 7315365933)) (lf 1477224663142137864) (lf 7181459523)) (node (node (lf 10404224882845128286226) (lf 3277117) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996881045) (lf 125356405981236) (lf 103915996881045) (lf 103915996881045)) (lf 14966989007) (lf 59930565173291)) (node (node (lf 53328528793625) (lf 3514795) (lf 53328528793625) (lf 53328528793625)) (node (lf 4094124061) (lf 138553901154406) (lf 4094124061) (lf 4094124061)) (lf 136903762043093) (lf 140203773485263))) (node (node (node (lf 1286277) (lf 17249067257) (lf 1286277) (lf 1286277)) (node (lf 10920724719606218145828) (lf 1785989) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 97926090784102505085681668) (lf 123710025162959)) (node (node (lf 99516339658901) (lf 3178785) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 1786001) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443753096) (lf 130307497435301)) (node (node (lf 981886983952621714) (lf 3490115) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12752044182) (lf 139650460008506) (lf 12752044182) (lf 12752044182)) (lf 123709085573321) (lf 59930565189709)) (node (node (lf 2885984291) (lf 3441003) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 136904298930329) (lf 17248919729)))) (node (node (node (node (lf 1335431) (lf 136904835801273) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 3424633) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819325103) (lf 53332555767837)) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 10201653272) (lf 58827831894059) (lf 58827831894059)) (lf 56630151028807) (lf 53332689952801)) (node (node (lf 1253401) (lf 3162411) (lf 1253401) (lf 1253401)) (node (lf 3288719401) (lf 117657945423896) (lf 3288719401) (lf 3288719401)) (lf 6241787981) (lf 127558852591782)) (node (node (lf 14832345237) (lf 3211601) (lf 14832345237) (lf 14832345237)) (node (lf 136901614280857) (lf 14631485526) (lf 136901614280857) (lf 136901614280857)) (lf 186923151433796) (lf 15906676909))) (node (node (node (lf 73735) (lf 141304224653501) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 3408255) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1441185969646010416) (lf 139103053766813)) (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 15033491552) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 119309428007063) (lf 3326259) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661834773) (lf 125355600674856) (lf 33538661834773) (lf 33538661834773)) (lf 1695823) (lf 136904835899593)) (node (node (lf 10805829783) (lf 3244381) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559979) (lf 126458870415456) (lf 105016045559979) (lf 105016045559979)) (lf 188022327394326) (lf 16040943847))) (node (node (node (lf 237585) (lf 141304358887647) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 11275378728) (lf 127005338427555) (lf 127005338427555)) (lf 1630403) (lf 69825498701911)) (node (node (lf 46732801122323) (lf 3473689) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 11275477032) (lf 12684992683) (lf 12684992683)) (lf 119311039013063) (lf 59930162520133)) (node (node (lf 1270046982769172498) (lf 3309887) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 101167217803412) (lf 138550545711156) (lf 101167217803412) (lf 101167217803412)) (lf 16040714443) (lf 13355938164705535279146)) (node (node (lf 6509830169) (lf 3424613) (lf 6509830169) (lf 6509830169)) (node (lf 68723570860085) (lf 139653681234026) (lf 68723570860085) (lf 68723570860085)) (lf 123709622509721) (lf 9372022478413690945710))) (node (node (node (lf 1679517) (lf 141304224751841) (lf 1679517) (lf 1679517)) (node (lf 10920724719606218129416) (lf 15301910628) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 117111478853827) (lf 140202833862815)) (node (node (lf 7822122132367603810436) (lf 3359011) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 15302008932) (lf 7449468971) (lf 7449468971)) (lf 1486246156383649867) (lf 129757741613220)) (node (node (lf 6241361947) (lf 3342661) (lf 6241361947) (lf 6241361947)) (node (lf 8120639541) (lf 123158724870216) (lf 8120639541) (lf 8120639541)) (lf 14027432137) (lf 68726792429645)) (node (node (lf 3422871587) (lf 3309933) (lf 3422871587) (lf 3422871587)) (lf 139100905971885) (lf 9150593986187843240088) (lf 1153052362330144944)))) (node (node (node (node (lf 1597603) (lf 136904768684216) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 3539321) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 68725718556701)) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 10994736881380318609451) (lf 12080701492) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56630687883331) (lf 12986944728738600452128)) (node (node (lf 18143619768329) (lf 3309867) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702697) (lf 126454038577176) (lf 11879702697) (lf 11879702697)) (lf 7315628109) (lf 136904835916005)) (node (node (lf 2214846491) (lf 3424597) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399027) (lf 128657222615126) (lf 34638710399027) (lf 34638710399027)) (lf 1531274456545656852) (lf 139104127590573))) (node (node (node (lf 1122439) (lf 140754468831420) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 3539327) (lf 56628003266595) (lf 56628003266595)) (lf 1441184869865881632) (lf 139103322218701)) (node (node (lf 3422740499) (lf 3522835) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 15436144742) (lf 3020251173) (lf 3020251173)) (lf 8486466157489704943750) (lf 9445746396616225063072)) (node (node (lf 119309428072601) (lf 3473717) (lf 119309428072601) (lf 119309428072601)) (node (lf 33538661720085) (lf 138549740404776) (lf 33538661720085) (lf 33538661720085)) (lf 5302214727) (lf 16712016041)) (node (node (lf 12819095707) (lf 3244383) (lf 12819095707) (lf 12819095707)) (node (lf 104466222637226) (lf 139653010145376) (lf 104466222637226) (lf 104466222637226)) (lf 14564384919) (lf 17114718439))) (node (node (node (lf 368645) (lf 140754603065566) (lf 368645) (lf 368645)) (node (lf 1384489) (lf 12483338298) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 69825364418639)) (node (node (lf 46732801187861) (lf 3195163) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 12483436602) (lf 15906250925) (lf 15906250925)) (lf 128107668906181) (lf 1603340847750594628)) (node (node (lf 120407060603027) (lf 3440961) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819308695) (lf 117660227125306) (lf 12819308695) (lf 12819308695)) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 123705863954585) (lf 3359079) (lf 123705863954585) (lf 123705863954585)) (lf 4094074909) (lf 123709622493385) (lf 16040960177))) (node (node (node (lf 385041) (lf 3162371) (lf 385041) (lf 385041)) (node (lf 128104984289445) (lf 15704563818) (lf 128104984289445) (lf 128104984289445)) (lf 117111747322053) (lf 140202699612367)) (node (node (lf 47830433718291) (lf 3227941) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 15704662122) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 61029808136231)) (node (node (lf 4093878293) (lf 3342663) (lf 4093878293) (lf 4093878293)) (node (lf 3825541145) (lf 136352864600136) (lf 3825541145) (lf 3825541145)) (lf 1761493) (lf 13429788191944442740780)) (node (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (lf 1135011022429913244) (lf 122610379350219) (lf 1153051262549885104))))))
set_option maxRecDepth 524288 in
private def p2458773 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c5364d1b912e285c4044cc98e86332268cc84f0a92213268bc4391a2b18441e488409a270f241e88d0091bf288c46f4d1198fa24e2687c72504b934364058cff9982213a67dc5b30a8e212a63ec89f1466213a090c3f10781000e0eb8a71191e000c090814d01fa00a40138cfb150233fc5428d0b1a0e296463e83e10695342e43d8a709a1300ac013859a99ff03f4014802710ee33fc6848a59068e0d2c19283c914ba313652580231899342643b8d07805600a40138025190a0e2c40e85e10bd62994530859b133a2254486898304e634162658a550932094c53c4d038ae61fea680c3c114b933fe43b8c7d8056009c4a0889b134631f452a838f103a178467f4c7d927622544868c7c99ff166c5324cfd87160da267dc12119f300ac013880b142a22544ce859b14da16045324cf787a220b267ac899122133ce4018939146a281a678c79f00f533be1398a5499db18542cf4ceb8f7e2182674ca1519cf28a45134cdd8b9e207a64bc25306d531f6014802504e50ea644a89e086cb3234139405f992e2442001c121034e03f402f8003191d090e63d83428007295411c80031502053e1c7836a8007090c52a823900ba000c0008a41080a0be41208905110a237c0a783a9074631f452c838706c9090e52a823900ba000c0008a4119ba339c1218905110a336446f8a59064a053a673ccdd101a284c44f8a3313be269c4008c9100ba29240008a4119b20dbc52c832514ba053c20d88df1512221442688b50f6202324a1c89d1285337666e8cd914b133962ea8c7e99c70fd44214ce18d0a1f1c0504cdf942a202a66ec029004e336e4068a15145224ec1a34cd9870e0daa66bc89b134533562cd8cd393b228144d04cd1868e333e4d18ccd939e2502665ca29133933261ca881e998f30c449f4c999932132a662c80f19872134660ca13197f28d45194cb78d8232da65ec80f19771c0465ccc6f142532de01580290dc632d6620880c9967125c3804cb18d821b8a656c987192f281450d4c4d90820f1441f86410a66313263cccad1465242e52480031482023412388b706832844483405f80be08e409081a701fa01745248029004a00045208c7915020d0413b890b121a227c44a8a33127632c452e814f192e237c1b78537110a101420d88b51512023417d884c996332146548a58868308e402e8a49000229041768341194132be1d68ca5913e25121a0c537192e0d0452e4c97995e0dba1a0c433085e321452c8325068228d46524c79824200a40128c7904ee323664b891098f304840e581a7029a03f45258a4300ba29240008a4105da323452e814f11be221445a88cb120a203c0468a130a6e227c4ef8c7903ae29b453e8a71195e0f1c15780a10cda0722657ca4b1486106420b80a0991b0bb4647805f0242069c02e8a490002290465081a7191a10bc219880f1426227c4a289a713be0eb44008c90995b227c655ca13101932361768c8c991f069c02e80011482323a654c325194f00a40138346994b251421983ac9947120c2774ca1811a322c45a4c9f8e3e206264ec4cb1937226c4c44c99930e325e44c8a1b101d32563c4883e9927179440c4c91894216cc2a48700991f041c64588ca991b017400180011482091c4828c8b910a237c0a84c758b6621544bec9ab143228e21d5c4b10e2d0e9e508897c80bf069c1798c75074e0eac02e800100be0542643ca610932132a1a0c029004e24e45098341190e2962644c7bf0ff931f60148027068231ee4068c3f987e24ea48ec02b004a31ea02fc2f30472048407e805f1492000c52088df11c6221444688b51196241448e808d053a31f452c8c7913be227c5098c87990a203c5404c8587160daa641c5d519031c9463fc87b103131f60908029004e0d0449c889f13be31e263dc4cb0a72133a63cc00300022904083824718ef128436487a70e0131d602f805d000600040a7829b11c631ce4ff891c98e30c941eb834298df28d44ef4c6d8a5e01ea635c46b0dc531a636086e098cf21c42f7881c988f14946234c6585d60a6a631c4450a1e13d4238898b144225c2630c6f50de614c43cb807a98bf1bd43798531090d31562ad8c5498bb0ac43b44c5b8f6e1da262cc6c30eda1d4a62bc6c30eda2fd43a989eb944a28d44f54c5586220282629c86f10bd3146361875a989f149c626c2d900f5312e20d886698930aac1e34c478a4e20f2622c2a10785310e3e2886b10bd31064ea8c3f9452285261ec809177530ee50289e497e32fc40064c3988360f0261bc0cf0b3130d610386f69867119436f4c3191322762617c46b0b2d30b658d85f116ed30ae61189a69853220c0064c27912a26742cc4c258b2e308e44f899a9843003410a8c04983f163c2c68020983b18d403d4c1b883a0f1a60cc3f50f1d305e3b1876905ca149c03d4c1580ce07644548a2311e1304e45a8c1180ce22144544c0f9102035c606c87f0019302e28387669813037c603c00d180b019c43f8a21114d300e434885e97f32fe44594c018b662ffe4d38bfd913e2fee509880697f328844ca4bf7891e16ca3c8c41b077d1e3e3c8878f00f52fd61f0882a97e711ac5bb4bf1811a220c51188b497df22d40464bed90522fae44b8a2a97d3281c51a8a1297cf11443b04be584a61c5a5f1c5830b0a03cc0108be1843e0d5a5efc0f306ad) (ReplayFast.packedGroup 6 0x1c4a6d1c76b0de133e667c827a9b4309641b54d9f890616b26ceca7d0eda29d26cdcccb1429363e170807a9a170e4440e491d872e20721d1c397103509ee540827b074600045288d0b123a363a6ccc89f134e16ca685c37110350e8e13d8a811a160e8c1b9873f14a935366cb882887470dc40008a51103e17a42f78a6514e20e8c1f08d4c9b2f32fc5124d738bba207a685ca5904f62a041b88d0b01fa33f439f8d729afb33bc3834d739022000452880fd1496290c011887b0e7a01540a48147031e06e40f24d0b8002294440f85dd1afa29a213dca8104f6000452883911036207448ecd0b123a2682685c5e90b5532763dc8c5284f72a04685827b14b232746b94d95913e28cc5204d7394ca21d454283e10c2a35ca6c6c23906d535ce01480271ae5360632b8a411adb25f42d94ced943226aa485ca35134d09ee6b6800114a20e5c07e890b103a17a45328d091342226413d490b9ada0004528839701fa292c52180231afa20446c08a8918ce33f464284230472242c67680550292051c0c781e49b0335b46be80fd1b1a21ec5388a411466227c4e98d649afb35f40008a51072e03f46c6881f0bd217bc5328a711a12308c5204d7d90de2a226b6ca69000229441cb85dd103e03f464282391ad933be63789d299db1cdc3958ced19dd35b601480250e7e2954139890d112a27546b2c7250e6236426aac1cb029133b653c8d7d14e900060008a81070633b269fc22d1a3b1cd43794d078d92341624c870099db000467c8a80993b16045364c878c62210a626c22d0e6a26f63c086f2931314ec69f4913944226f245ec02b004e33b2449c08d112622f2446c8b9111a2704331427b9222261c68240019a3a000407e827b122635924a2c3d7075d244e4c4891319fa321411c837f14aa094c53c8d0b074610146268a5d07a2353453285e514c21264643889f128a277c1d788010e0d321e01580251b013136202802b004a106c5448a411466227c4c0899b1a12321c5324913922626261ba8a5892270dc440f8c8512160dfc52a490b80560094664872d14c2327453c48d793be28d44c0427b81fa3474080827b121600a401388d703ae29c42f08a651a0e296468489a11346226444d89d912820d2c1a383c907c20f2c4008a8514ba292c01580290046313441f8841031a1dac299807b0dca1e7c53a48d78056009c012812b11a6235c44a8899133a24444c38d0514b235546ca83c9150a2104308859f1ada2992485c90b03ae29c40e58d4714b200ac0148027004a207440c8d27071e298452a8d9704ee24344898895113624ec4ce89890696133c1f08561150a1afc308863b0b3e29926cbc029004e10cc1a5893f123b1c94398889914f229d44ec8d3292170094013812b11ae22644c38911005600a440e8d27071e298452a891d099609cc13b83170932242a13dc27b1a1536561f08d5484f709ec40a81d7004a009c09588d5112e257c468889f14660da4202843914822a24434841b150a0f4452e427b83ae0094013812b11ae226448888d5112e257c13d8a591aaa0f841d1427b8052009467e8c850716101411c881f08720f24139835304f629526c9c1d70255364653c8d3314e9363e1b8881c9b1b101467e4d519aa2167a6c5c99d145227226c4c895133a166a6c3c699099d347668e8a689b0b0e2c40f4d838afe29a26c0c981099535fe1f888429afb35846994d7b8f2a01ea48ac89d122935e63c087f89aef1ebc425490f9432243a6baccbf13a535ce1a58d71991e20b26b7cd45069535b63188a6c9ad728cc44f89d30dc50e8e43a8a84800733546354001800600041d18a809a6700ac0148cb09a63120c3784d018f3234ca1d1c027004a0e0c6984001800603f4000840519fa0e8c52c4c8f97d624f21d1c405029a0dd46aa83c907463402000cc8f0006069c07e80009acb0dc4015802506ea0dfc52c8a55190a094c40d8a790e86298464ecd65093232744f340018002290c011837506fe296452a8c850496307c5364d4d8c2a35346844d6997d6267a6b3c6c10e01359611c82530e861ce453c8a6114ea12646b1c6c10e0d321e2f28c868b573424532405d893216ca000c117004e009409588d111aa235c44f8897113228cc4af8911130e01746828a591aaa00042d58a889a27094c38a4d05805600a40128c85071608e440d8cef04e6341453045ab8b5e05341e48c3914ba0f441e58a8514b232141c58d471a0e210411c881b06aa16ac67785f480030094013812b11a2227c51988d5112e257c0004d07990a08e46834001800210f2520c657109d01760a68439087a00045448869150a344c1e8841b14b9000602e8a4900022904427884d0cbe0bc46504d619a6a24326afc6831abb1f4c42f4d5b89621c4a6acc25319b1355e65f89c69aab00a4013802502560d2c69e88d299c3218467088629aa70c340504d51933e1a8c6a7c897139535364d1882d113628ba611cc231465352e39288189a93123c3804d47871620726a2cd3d12b9350e46c889b143a202a6a0c65b0d4234fe29e884a99df00a4012874319dd34f6514893a9a77194c69ccc79109534de4c18d3594522752699c79b00f534c64058d2f825634b650e8d2b939e2362694c67110c5349e39e88189a4b0f241e04d238f4a1c2a690c897142d237651088dc9a3f285c50c895e9a3b)) (q (ReplayFast.packedGroup 6 0x1b0c5478a4b0146185430b8b0700ce229c440887f071239841a9846507e2003456f85cd865a200a2e5c28715ae084c56d8aeb0ba20e2457585d11c9e0a1c56b8213144e27541038aff0d86172c57385cd160e1db470a8ae30ba639c65798e6d8c2a20a22e6c207050e2b5c1098e4f15d617442e58069149e1734733c0c701ed392e43c88449113184442145cd93aa393c1438ad7040e084c57585d10b962b9c56d899d111217345794e1f8b0e2bba444caff0d861b5405980b1015e024404785d315c63854235876b0b2e184443c86bb06b2396c3fd85c10ce20fc43a284250e1a0dba2e6caff13aa393c581828715ae081c109821115d617442e58ae71cd22b4c1b88adb151e292c0518e1f142e287444b889b12be23641ac83c91cc60fc406980db15be075c0338439087e229c204826b110204a446481068b972b4c5758ad71606164c2e685cb15c62bcc70f8a17143a225c44d895f13962364023837115b62a3c52580a303ae04ac09480cf016e0d641e48439087e06b418b8107119223344408889118222dc072808d0302158c35145d1850e2b5c1098adb144e081c57f85d1160e1db4725882a8ba326747338ad30bb617445718ae708d639b4737c0cf0b3539b605780ad021a0502733c28715ae393c581821315b626741038e670b962bcc1a98e6b9cbe398e1e48e629ccf084c56d820715ce0d4c1e48e5f1ccd39a6361876f08da1b7a733c0b3015e398c57988790ba62b8c235859f0c22380c35d4e63870a075c4078a17143a225c44d895f11b2397621f826b0255393e1438ad704262b6c4ea899d040e393c72e8e611cc62b9a732c72510ea206a731caff0d861b7c3b5876d160e38cc7264e618b36397e06783569cbb2bfc3618815102e1b7c72dc0b3016239663b587fe9caf2c1c72ac76d1055393e1438ad704262b6c1058211133a081c5478a4b014601a45278e4f15c617942f585f115ce2bcc569846d08ca39442cc861700ce229c440887f001a02d407b8e5387160d5a728ca8f1496028c06980db180d393e1438ad704262b6c103846b15ce0e2c2d283569c9b21d441e4e4b87920d4a724c091011e0fc4212886910791c1641e8b06850f1c1457d8207016202b439482869c8f074c06c81249c8b10141b74e419446220a614c88508ca30a271ec1d51827304c046428784a60a1a71dc0b3016201b403587bf19121e843fc490785960b1421f4705944e081c57f86c30e0a38ec40a8b03100e284c44f89df146638f456d820d1c822c2c3d2825f151e02c405680a30e061c0411c82870e822b8c24b884b109a0be40d8808d116e222448382409c871d6c3aa851309e939064358b071c7f1db45fa4e3d95fe0e1c71dc9d50d8602c40568285051a08e4408874116062b8c4038a13113e277c38187a5161621ac583876d1c73385471bcaef1c6b16045734e31872a0a32382caff0e0a1dac3b686dd160e20f44ce8e311c6718c45774e318c22165c5734e2f81ba166a382c9d5040e2bfc36186df08b61c14571846b15ce38bc5818e331c612ff65fe89de9c670dc41bb838315b62f7c5694e3195fe1b0c103845b0e0a2b8c2358ae71c5e2c0c05880ad101a284c50b889f112e277c4e58e31050a08e438187070f461e9424c84c316162bac2e585d115e62b4c42f865303ae1a82718caff0d86081c22d870515c611ac5738e2f1606203450b889712be284c44f89df08be38c43d187a5161638cc383849915d6172c2e88af315a62184202838708362b6c56f81d7079610e2719c7a516161ea43d181ed04be251c49d8a8f14960e1c120886115b62414202841b110a2b7c441832507960ebc00680b9068938c638084990afe2baa717c0b1015a1cfc716c38f05191c1605980b1015a1d043fe828709d20a343d18239091e0dc438289df113e284c406838f160538ae3158aee9c530ddc713c32507960d0a712c5b515d5322605980b110d63222711c25306dd388645380669c3f0dc44064e1d9c2a2b8a70dc3e106ee386668d882c97db2fb450b4e1781ba166270ac46b0dbd384e2358dc10dbd38461be880a9c1f0bdc14d4e0d86523032705ccd50dbd38262d9859b1c0f123c22d84e89c0b2c2c3358aee981b22046064e038cce2bba700ca1d19ae166268dcd1b145537fe1f0882c9bfb03741a24dfb905237e66d48a269bef11ac36f8df599a6165a500c08d0f6622ec4e18a009be7331c3704df1881621424c5ca2113150ffe228852309150ff61ff807507f937be0ff836106ad37b6420883f0c8a34026f5c253051537a629685290de1379e2c3857f0c9d37963e182570e29378e62385089b4b12dc6d24de18a6601ec32087a09bbf14bc2434ddd976a17545cd4ddb9bb62ddc2ea8b729bb717642f58b989bb314bc2454dd78f861ff26eac06b00da02cc3d087fe9ba70de46e8c0470255307631b8c1c9b9f155c2a587fc9b9b1f142b887fc9b9717b435e4dc9895e1c4a6e3c7270e29371650a8dc386ee202a6e0cc41100d36fe18f87fc9b7b1ffc18287f49b77092c1b54be384f62f8c6dcca650056009c6dbc59b1b6b26746d4c89519f328544034be399f209ec5f18da89b67213c6d8ca391b5f34844034da7940a261a5f1c27b19f22f8c6d34dad9986201a5f1c37100022944521802317c536ae33784ad0b9136a61c08a549b4f0ddc52c4da58f82) (ReplayFast.packedGroup 6 0x195c74986e113a6227c5198e5b0ffa1e8c4404e5b816602c4036806b10ea212c3d08c058f461fe244bc28715fe1b0c44b8b0b0e7a3a6457186e119de3012719c6111079225e1438aff0d8638cc583876d0dc2275c44b8a2b1cb62b8c2f285eb1ce22b9a72dce331cb53a1e33586ba9cb7204457f86c3050e2c1c3b686e113a6227c4ef8e869c6720441438aff0d8638cc370876b107a1cf45718c6b0b422b9a719c9d3113e1cf43928ae31d2e2bea4d5c5fd10bd10d6719873d15fe26ac72d8869160e1db421a4e5b935638cc2f28ae7050e2bfc36186d5016602c40568e5b0dc2274c4ec889f1132277c4d0859b08b613a42478e3b0ffa2bec3d187009d0b02c40568e07871e37aa4d5ce330bd62bcc5858657050e2bfc36180b3015a3a4c4d5899b1342227c44c89a713b216cc70386e4935717945738b0b0bd62bcc32b89ab016602c42cc8615160e21d43fe8e098f46212a4d5c0b3015a28cc51c889f112e266c4d58e089c672b8c57f82871d222b9c2f08af3050e2bfc3618e851c662c2c32b8e990dc2274c44f89a7146616d407e8369080a213a74ccaff016602c404980910ed63a4c40887250fae1fea719c5e115e63a141438aff10de206c3928afb1d2e227c4e98c690ed61db45838e331cc13a5e24c886f15fe1b0c4d389df0b661c043298e958f46217a742c6d5050e2bfc36180b30162205440b8e5b0ffa1b843d189d3113e277c5198881161638ec7424e938eda396c43a8b069d231b0c23580029d1f37046354e8d8792210a745c897133e16624c3c395103510d657f86c3050e10d45798b0700da01ac36a87a1016602c437089d313ae227c44b89df146628ac414861515ce17942e78ae315d63a1c40887f910de261a744c1cf0d413a1e036806b0daa1e8457f86c3016602c46ea87fb0e4a1e8c742cd0515f53a0e05880ad06e237aa740c6c31cff37043704e7d901e31043704be990062fa44064c058e4a301457d4e7b84b21c6a73bc2590e2d39ae31588409ccf1b0c3704e6390d620fa730c86b1079397663d834a9caf0e0c4064e4f9c2a11ac66a4e49947e258e21c889d913a258a687ca33113e274c3704c0589322fae3d28700930f1e8c58588818cae212a21ac5eb0bc22b8c573846b19aa1b92143caff0daa02cc058806d00d6081c143889511a625744f08a3711022c0c5f5898715ae084c56d8d0f06ae0d4c06783c907e22c1c3d0876d1c922b4c1bf8c0501fa0da4202841b086a2c2c0eb884d15e61e8c43d87fa9c9317a42f785f115ce2bcc571846b0c2a166c6b488309a1f1b0c103898715ae084c56d80b3016201ac0348e2d019e343c56985e90be204bc5738ae308d6166c4d0889913b21b7c1a9876b190a0da42008e49047220e43fd881b0f461c3472b4d0f95ae38b406782070122023c549806b00d2293c08b837f180a03f41a983c9080232141b48405084a21a440d843503ae2bcc2f080f70036343a21ac37f025609ac21a4e2d840e0d5a5f5c88116062fac6d4c38b15b530160938125008e075c57185eb15e52fae109838f15ad261e05880ad0e7e0a3244dcbeb13ad221605880ad1c5922066d482868ba3126438345cb8f4a1c0a143caff1412289c1438ad71c9e2c0c2e585d1110a226c6028ad304262b6c1e48371101a286c44c8987142e225c4af8a13113e277c105821113aa1b0c72a8b0707e22b7c2e68e5d0d862a3c52580a303ae074c57985df15c6011c4404e5d887210fc202840b04c22c2c43588610f461efc72bc70315f53016109838915b5226e1438ad704262b6c103889b06b1220646c800d10fe2204453806717bf1dbc488c4690dbd236622f84910995226e2d285d0910b0a1c56b821315b6081c1a985d10b96393c581828715ae289c5048aff0792395c4428b070eda20c2442c20704262b6c2d78bdf15a60e144068a1d1136236450d8899130e244410586c3151e292c051808f15260fc456f85cd1cba2bcc2ef8ae3008e0d5c06780ed0256049c08a81a1180a124424a800d11060dac4428239116a09d418b808c980b011c26584cd0a2a301272ec2071cd5395e1e48207050e2b5c1098adb0ba22f7c5698e4f1606289c50489d515fe1b0c3088e5707e22b7c1c0880d143a226c46c85cd1cba1b7c3b58e791cd62bca72ec21315b6081c28d8357019e03cc6028ad29caf395c57f4c05870a082c1088a8f1496028c7318af30bbe2b8c023845f025600340e98c048ba3393c58185cb050e2b5c1098adb0416084450489d5133a081c57f8069149e2b9c73485d115e6399c730835706a611ac06783c915c616642f68ad301ee0e1405a880d142e287444b889b12be236472e4e6795fe26741438ad70422082c1098adb13aa2b9c1038069149e0e245698e7b1cee399c1ac4e7b9cd2165c2cc84651ca139de57f8207133a2754513828715ae0844105821315b6393c58185cb0d8628245738e690ba20dc473b8b0707e22b7c401832d07920e24569880d143a226c46c8a17112e257c57986111cba1b7c3b58e7990f220f272ec20b04222a3c52580a308ca1654006887f1102229c03381d31cb939de5798ae71cd21b0c5478a4b014601a4527876d0dbe38542328ae30bda2b4c72885990c3e019c453888110fe003405a80f706b20f2472a45d195ce16bc10386910bee17442cc8e75819e39ce1c483568ba3))) (q (q (ReplayFast.packedGroup 6 0x286c5098a29140a28d44ce89e5134e16643808c910e0e16dc2d982fb016e19644eac08d020a22e44ff88ce8b9b28a476a429185822c0c5ff8f49093e12842478aef0c620b042d7862b0c2217f45818af3112e17cc2fb8af70d822b9c54780b3016202b40518a4b100e3c6450a8a1b142e116c2368a29140a286427489d5133a28244f2895f0b320a44585886b14661d041438ad70dc20e043b587fb1cc61e8c1e48703047a08ec4318405083610e456f85cd03a22fc247cc40510cd0a465818af7100e285c50c89cb142a28a447c849f0942045c32b85b50d361a7405b81d103aa13043608a8f0146292c3a0856715ae26544cb8a21144621fc45988a911860034046806701c208ec1068327052207f2782c32506853a5e2cb8c2599a61b8a44bcaf715ce1bec2d780b3015a2a4c0498f1908b611ac57184e70b1a12fa41ac41b06dd1686103835285830b047a48f1710ea2bdc2d08a3313b2225a2d0caef058218c45738f1715ee21d47a4862b15e6168457d8611161620d432b873d1d5a2b8a44bcaef058218c45738f1715ee3d242d08afb0c22225c39e8ae308d6309474b4f0390de2062773c73d1e593b363b6882885832bbc2c082c0983f184467b49df816602b424784991e090b065838f490b4217f405980af00d201b43088ae70ca221ec35e85ef0bd62b4c5718afb0932277c57b80b301621cc43ff87fd0ed61e043d18aff0d920b0451489e10e010b064ce8a2713da28242cb859910621d54401846708ba07e41608e5093bf02cc05886c108d6165c4cd899d146a28a44ef89830e02132c3d1804715ae1cfc3fe45a18b4217f47818ee70b423c0c60f8af31e921c9458586571d993c0e60f8aef00d201b47814d79816602c43db8d789e4317947904c1f8e4a2bbc05980ad149e01b4308862b0c4e2c1c5738f3915c617ac27684ef0956116c2458f53183d267e50c899f0b2d3ce67a485a115de1c942d78a93012613043db8f4e983f293c54988290ed61bcc60f8f389ea735a42cb4f519432267a7a7c7130b1a12e2773c8691e7d168639285a115de01a40368897103221ec781489790ea20622d0cf49112e3d3c034806d1dce1abc2d086509dcf3d3c77349d79432275a773c81b160e2bbc05980b10c223d1c3fe87bf16163b9c57986270bde2b9c5698829145628644cf8da90b313b9e7a48b070c22195c7734f4f9e92225c78b8e3b1133226457b4f4d935e273c51e884a9e9733b42d94c1f844e307a44bc71f112e2bda7a4caef0b0e2baa46aca1911a93d067a08a3a930b28644c24f47816602c43b587fb0ffe1edc38e8aff0eda2bda7a2c17b0d393d0e1ac8ada9e8330ec380464d99ee193279fc7c910bd3cf63d187629e7711ac2cf464d8c9a2b7a79ccdff15b53cde06483c09e6b21ac799c7bf10bd3cc62d987011e5f30ec4d64f2d816602b4549809309da13bc23b84be9d6b02cc05887a30f4a1fec3c18afe906b02cc0588091012620d475a87fe9e573ae44254f2982862b4a793c0b301621dac3b687f90f6e2bfa792c40506cd3c8e38f87149e431cdc6514f1f94521dac51388289e3b3a644074ca3816602b46514f1b82962b4a78cc8071b37366c2cb4f178f2602cc05888750e621ffa666c22d0e461bd24d1c9a3199a0d1278ac40b10993c4e24c8d669e2335b44254f0f8036007c2c848b7916e0232786c4990b6d32ee65d88069e171c743784f0981fa0502783c7931cc5355e6ab869c9d070e147418ad6939b273c4e6464d88361932782c4e715c53c0e2c086509e031ee443349eb93d61d52326c64d0782181472d4eff99d220ca326c87300d201b441c86510b02193277ec0af015a0e5c2f48eea9df7081c3704ef98ed61bca77bc58115dd3bd607e85b49de7106c4304ef195fe1ee43fd4eef8f7e1ee457d86c915fd3bb6393873315f61b0457b4ee7816602c47734eeb81e6052a774cd9710593b9e3ff87fd0ed61e8c4148ee59b2e212a771cbed10113b861e88ade9dbf1a7476ec82d1db7339c4e44ed9815e02b40868ed78722052276ac9d518d13b4e2028860885710ac34e4ed1842631a2767c5dd12393b363c180b3016220d43d187ff10ea2c0c765cdb1109520d605980b10ffa20d43fc4ec9816602c443a8ec78e4a1ff2762c76b0dbd3b0e6a788069d8302cc05684b10e5617642764ebf8bb2207a75ec80916053aee06e834687530ea45044eb99472278e50c89e29d6f084c1a18cc718d53ad63c187d69d6703747004eb1819e1672757c9a9145228226d4c0dd1b513ab624c8c2b88d616cc61585969d5702cc0568093152601b452784bf091613a2754c0cf1c0338044054ea787063a960eb880b0d3a353e6a78a169d470f244164ea184260d2a74fc2131961225606e8599133a225474ec9c91d37075c34e4e999216284a2fec5fd15dd3a4e3788af69cb7023c03480cd02d9227e44f89a70b6928ce05980b10f721e0c3fd49d995fe1b0c14388971d261b844e9889f13be226436a80b3016202b40368a4f10de38ec3fe8afb0f461c04247849915c6179427484530915226644b8435050e2bfc3618b0b1cb62bcc2f785eb0bc22b4c5718ae701ba11ac6358adb13a6276444f8899134e28cc4d085970c2202cc05880af10f61ff435d87a30ca621542da8e91880a39c607e8cfc9cb72c2c57f8897050e1b0c36a80b30162) (ReplayFast.packedGroup 6 0x252e5148a08925b28a44964185945206124a3ca29128d24c651a893091ef28d447b41fd946a07f2168c96505a106ce4b281b29177259445d40c192ca030249bc9651295236e4b288da9243273c49048b9939e22e249ac9cf135d1136502844c917f281445f4803941e200a499ca0b100524c65038802925f283440146d393a21b4a226c96d089924b64b4844c924725ac226492192de113247bc96708990cbe49b832e91db24cc19748eb925e0cba474c92d065d239e498832e91cb24d419742d192460b4245fc92105a107f647b81fc836723b40d9418591ca061245dc8eb030922e647481849163239c0c240c1917e0302046c8bb011922b645c808c80cf22c403348ab9156019a448c8ad00cd0036448800c911f223c006488b91160032443c8870019230e36088c29eef01147bb487f805221fa7b3c6c11ecd3b9e2f28ee69c8f0dd47234dd581623752691c6c91a4520861cc88209eeb01147ba4feb8e423e027cfc3991f3d0c6e054831a83b3029c0ec40e3804e038a072c02701c9086e014821a842f00a410b421980520862083c039020d041601c8104848300ec120424580760912123c03b048d128e01e84a2894f00f425344a5807a1292238c02b08e1318e0158c6288df00ac237404b804a012a024c025009115a605585688acf02ac2b3404d804a0132070c02701c13fa639b8ebe9ebb02cc7ae4ed98bba3b626bcc71d1af128ce4358a329bbf00cc6ef4e858e5a3a126ecc0331bb112fe02284be8973011425c44bd808a12f225dc04509751226019848880ab00fc02a457d816615f207cc02f01f103de01780f681f700bc07d432381620c8a0f1c0af03c5079e05781e680a300fc02841e9815e07a2029c03f00a5319615e8c6498ab011462a411580820452243c033090d08de018823683cb02bc0f2425d80860972245c03309151236019848c846b00c411a4233806208ca118c03104613e960178fa4933b148c4ce43ff80660ffa7f3c739103d21fe36086cb0d9a003410c887f144223ea7f2c1d706ea10e27f1c1990ca23f8603c84029fbf12dc38d4fdd8a0a1d822a8c7f70aa21ffa7edc5050f961d827ecc04f09d93f5e282855e93e328144f84a27944e202a7eac04f02953f4e24787169fa31d743794fbb98f222024f6c343127b286449e48b5945227b2454cfbd0f56023445a8a2311523eec3ba877300cd3f3e24086f89f9b1e2c3b085230de1289e5138a149f9707041e04fc98f0a1e1c03d4fc78f1e20fa7e2c2a9077d3f0e0c0882c916722cc0464fc185b20ad27dfc5610d4111ce26684cf088611ca7dec61b07d220b27ddc82b10520fa41f3861900cd3ee632e884e9f6f03641f483449f6b06041a2488d911a0232457c067138622ba7d9c1970d6d3ec63b586f69f5f0c541464fad99ce26a27d5c6c117153906720800c92eb28444ba4fa9932e25ce511897290431d0c2f888209f4f123c2dc4fa5818a062407d4fa384060efa7d0c7a3091e1c4a7cfc04f0be205227cec6110d39289e5148a2710553e6e16a83be9f331f244334f97913e201a7cac7a510952fe62b38bf901193e4e15883be9f2319ec4334f8f82ce07227c6c73910353e2e3a1881e913f227c5094f8989021bc27c3c3c7077e062c60b4d7b8f2e35ea4bcca2112f13e1612983669f0709641b74f81895e1c5a7bfc499100e3a642dc4f459456272c30d8f4510593df6330884e9ef720047a0884c9ef3049c09281d7166a011c5bb4f77897215342ad87f89eeb106462a4f7386160ad27b8c6450c8601ea7b7c63f0c8201ea7b6c6550d4214e42d94f6b80ee01e41fd4f69838e10927b3c80919721c1a7b2c35706a6065407b4f6387a22da262fcc5f00661bd27aec52d0af937de3608df699c3161c5598ce09eb31cfc4c34ce19eb2387c4378ce108423d72504ca0910053d86261869a9ebb387c7ac8f5c9ebf08843794d379a6e132a7aec4230141354e0218d529eb71f1c20e88609eb31a0c6214f5788d62dd27aac5d91a4d3d3e55980a09e731cc437c4f2d907a1ffc0cc8ed585ba0fea4d3c213134e3b42757cac70141331e3428a178846218a4fdc60f08b2142a4f2c6c10d862f2a1d4c49910060ea438048b3944222ca4d3ccc706852676228850a92772ebc2f28b7491871c0467786de914f200c75785b2912f16045d8464d95f6225c5858291160e0b0458185fd0c221efc42f8807142a28a4513864c912f2bec1488b0705822c0c57b8aef0c22225c579862715ce201c78c8a1508d628a45718a2710521c9c793489785222c1c1608b0315ee3d240518a4b0c22195c4038a15142e28a450c8a27139628e441688290d361a744408a4102f60b3c3b6877713120bf403387b3114e220e51089fa85232bdc14882c116062bbc3158afb1e9218c457385af016602b43088f191106116c23585f715c61c9c277488395f63d24577863115ce0b043158af3160618444038f19142a285c509845b08da11ac2328a29143228d44ce893b1396269c2cc88830cae225c5854883819e2b8c08b8afb151e02cc05780ad0146292c2d985b50d361a7424780fd016e14e40bc84e902821294397837112f62b5c51188a91186220c03380e1001a083c1ee83270685225e2fe8f3485233d24577863115ce16bc160862b15e62c0c57b8a8f0146184436088970bee045c1488807142a)) (q (ReplayFast.packedGroup 6 0x250c85250bf81ba0de419286950c2e184c71083d3041e0d2c49c89411262335c695859b1ba6111c23850b9882221343d187ad21122eb2811c3250426408c85c90bea1832fbc05e8e40a0471a5485f821315da2ac4536832506f20374811834711a624e46e9893116ea1b042ec9047175542fe58c90bd8bba342a85cc37919a303746688e16a1032ebc51c9081170e42e45d4873111aa3d4440c85dd0bb22c645ba80dd1ba61a5470b50b9947224f45235081970e34445d490b9175a1cc484050b9947224f47a883252172177458c837901ba0d1c10390630b362eac22d871f0de942ee309909ea1730c9440c871f20c62eaa85bc0dd161942d620590b387023432858c6e317de147460850af8efa019c4fc50ad8b9e2062855caf9157a304a854c6c91295429e11e823b17e142961e58344a14715843fd50a1900e2eba84fc5650d35427637a86f121370b8c11850998f261fd284bcde90af942560868368a1270f4c848c20f0685091e13b827503da091a845c97912e142162bf9024a0db262c7105025a04a41b48428bb0a08728e451e8f5119da410c499508597662e5c5a59013210a422c840832516662ebc5d6837b20c6202c5d58a13121632fc847c5b31f42212a846cd991425422e5a58325175e201c50a8a131296242c65f85b310961bf438e8baaa1131e243b0883d210f20fc623907ea10b2ecc3988b4b20260c945c3881b06e20e4458c80dd202a28e47a8893d0b360d1c841c45b040e1bd2840c789107a20fc378852f20ff0664324507d9116233a83dca411fca41e644e8a3ea0db2ecc8368b4aa0ef1c7c39b8b5109322d1283ac6c920e71264798506da0da2e9a838c79320df1cc4379506d972e0c942c98b3308160dcc1e58a4120d728e451b8a3f127a251c44e9069868a0ebc7f2843902e602e40cf906782a2038c46288e0a0cb12645ba50638d921e944a58a37109541862ad84b8a0bf1c7c389505da0aa2eea82dc917181a1b3c14e50598dc22fbc3b78c10a0af104c2088c12a0ab0dec4044d959b2a284a829c725103522fe10883cd06320a5445f50518f0620f2827c5e91a154136720904b91960412824c8c51155411e3958818a08b02ac05386a09e9f2bbc7a75043939a16cc816869aa08329b45588aed16662ebc109837b1016408c50a503f88e200344bb502d889614e42cc859701ae130c28a902ca07b16642cb80dd08d62c5c5b9903b8be2342a81cc931206f24e45235035864a252a819c88711c140c623284a4917f1dc445f502f8722206a812cb4b204a2ea2816c47112e225e460686cd094940ae4a58a369c6738cc37350298ed620f2813c6c70d8a1b0401e85970b3211ac06b84a5001a25fa812d013176634445994e338ed638ca811c325199634f44a583471e0a1b1436380df01ae0f4c6068e212043184c80fc46d0b2d34462058d11148d407646f8beea0371a746a08613182540661c083771651405e5098cbf202b102c4274a478796291a809cbb3174e404632b8b96a01f0a8c3b2500d8d061a1400c500b8a9e1564276500985623e1a803c1c102d940161c2804704ed400e24286f6a0030c2c18782049fff095c38d4ffd85623f243b14ffb9f921d827fcc09f0aaa1da451182b29fef1c9c3894ff5812a02643444ff38ab212fa2e5c6c90b953fbe7f78ff197ae1db45e44fef97ae2b2c5e44fed93ca39363b686de959f0f4472a4acb8d861b7a563c09b0d191a2e018802f06ad1a1e345809d0d0d2b0e04c80950d192afe3f087e90ec12aee0e2811480ab02b402a4ab782220da2559c2d30ec52abe0798144952f006c54b4aab80ee05aa553c04500861c6a551c7630dee28661008a18953f084c6384a9b87222c7254bc0ed15270d5c1aa8a9185c208ca543c5e5149f1cac40f4a47864a0dcc521c213068528d62f28a298e6e207a511c76105b21da2510c1d706fe10fa50cc2d5046128461088c68941f0b04726402194d60082506ca671419282e5438a0a941329cc5044a079506281a502ca8b140927fe53f89fe93eb298c4fa49d194b627424e7ca53139d270e53d89c2936b29dc4da49af94ae26ba4c8ca5f13212636537898c8143293c050496f949e25ba4b6ca4d12d900fe016803e806b291401a49598046256202ac02d00a90146016805080a700b4029404b814a012a024c0a500910136052804c809700dc0254049806e0122026c0370099028652380a0803300640504017802e028200ac015014100865578020941b2aac0104a0b95960082504cab70041281e5638020940b2b3c01049ff958600824facaa70041274654f8020939f2a5c01049c3957e00824dacabb004126be54d802093232a8c010498d956600824b7ca93004125b65488020812f025c0104095812a0082022c0450041010e0218020807f00fc0104035806a00824acca430041026604c802080830104010432f92b20cba033c95900cd00364ac800c91eb256447a408d93860232447c9c3111d25ae4e18990915b27fc456489193fe2242445c9ff111524a64ff892891cf284447348879422221a47fca1111fd233650888cc918b284446248a594222292475ca2311d525a651189f492cf288c4da49659446263248cca23123123f651188fc91d3288447449539442254a48bca21122d240e5108902919328844644933943224ca491ca191245) (q (ReplayFast.packedGroup 6 0x19542da85b3020a126c83e433b91c2238c44388910c261182175c2eb0676444c80c8b3ca2270dcc19d511184b212dc86f510f88d6166a886c0a5015209da880c2f105f609ba369c80b142a332c88043b59016284c65f884f0cb619744268a151a7a438c4a38ccb041200a419283b5128e332c1078209042600a41928613217e22bc5f7894b0f5a1ec417b86d3088e0eb419f859a876b3b541da85972217111c4a543b59116221c47188b702a20bdc1da510791662fbc71090bf08da167a880c8b3116e2fbc71090bf08c23b5444350f59016285469e90e3128e0c9441f883d079218441d783ad210a3b5606b8e0088c311842cb433b85d60cec87a865707963b5488090cb22093b561e582eb067643d432b8ed5220e3c1276ac2eb067643d432e865b0cae102c494884d041e0e7441f883d0c6e3b5488591079286287c883510b8412084c3d183cb08160c94871834501ae44244a4895f075e0eb421c815105ee029c4718c73115a0a7455c87a50fee1c7455e51099a42441e40591058b0e2e82881c59721ef116c37b50f592524052876c9890d3524a651c893d2112438c1928ca7147e227451b89471a42102c1e5904b086e0ebc1d68f05068a0c5c0f780d7100e054456288e111c6221c63990ed05390cee1928ad515322cf420583cb1252202c426884f142a197432d8d3d128e438c1a283af075a035c84242eb86760dcc175503d81ae166a713cad31db22baa175c33b21ee0bac1ce9103220a195c42490f51c4e44044af910710820f24782894119ae161c21c86952079441e880876b064a18dc1e58fe5134e34045358a5314f617746a550f5873a1e8c192883f107a0f247b586371e0a0fec49c82dd05ae43d487387f70ff61c9439e857d0a961d944f28930a20b0cec1758e271472405287dc46b0dcd0bae1758213202a195c88090faa20701a403582c107f62102880c79321cd43ee1ce883f107a18dc1fd8657107e0b7410987a321ce43d639887f6a1cf161c5cd42eb85d6104c87342eba1ea196c17550f7a1ee43ec78a50ff8d862e7a87ec737103143ee51c8e27927a389a87bd0f71e2943e611c85caa1ef0cec87b865b0cba0bae2058a39127a438c10990f9147e22741e58439014e0bac3c98ab8a1f328e449e90e3146e251c107820904260c941ce883f107a0f241608637068a0ebc1d683fb01ae054403888e311be31cc51f889d1472278c1038439086e029c18b826117de0a742e58ab9157a1c7c63050f7909628fc44e90f70826412a82dc6131c42416c49950f78676212c87aca39146e251c51f889d21e143ce2f89046a1e324f48718325194e102c1e58d111fca10dc7828345075e0eb418b83190412035c0a888e111c631cc14e90ed110e2a5455c90ef87221cc440d50ed8d9e24ca19dc33b21d7195c874c5871661439606e8fe51a8a0d12860c2a70ec50cee54c8a5515aa0c9419d840b0796213c51c8a37147e33b44a3889d075e0eb47f282f7161a24a41b890eb103a177459889330b6616d40fd854708964302494ca3f113a28dc4a38a39127a0f2c2058a9915aa3c1482590e512510cee4258a3919da28dc4a3833b082643a4875c371064a0f2c1ba83af161a069c40e85dd0b6a2cc2874c33b0826212c873ca3f113a412e1e583d383a210e219dc84b146e251c52b8ad7064a0cec15d83d3183a20f482582950f062cea872c3d3064a0afc825c40b075924a651c893d21c628fc44e8a37128e0c9420583cb05d610dc1d78345011602e40a888e312520c6a19dc84b147a273419d901d8c2e075434e433ba03a212c19d8371147a273451b8947147224f452a8ad5064a102c1e58375075e0d2458680b902a2207447185f1112242ec596433ba03a0dc44258a37128e28e46768f5114aa2b54192833d0676102c1ba83af161a20742ee8b310b3216d485f80bd209540764258a39127a438c80e8e26a1c70c941ea90e181be0d1280eca37128e28e449e89d71532295456a832508160f2c1758345075e0eb404580d703de054447088e311fe31cc44882191cd20a72175ca3f113a28dc4a38a39127a0c9420583cb075e0eb41a2843701720544175901ca1bf006400a8042a1bb0d140ba83aea1b7011c13a50d98eaa144c3ad509b8dea1bc40ff909aa1af02e40a850d58f02433a869c78d0ded434602384cea19f1c7437950cd8d861dbc3aa50b184261b0476887b12161416636187ad20b142064048a15143e34f44a3889d064a102c1e59080a197084c63d8f04a193084c37350c5a18a408a834ca3f113a28dc4a38a39127a0c9420583cb20d1431686290c78b022e52862c581165e41ac861c6572173161c5c2508585ee3282840c345075e10dc7f28439017205cc18b80e3118a22da835c32508160f2c1b9906b109d419e05c9066a0472d2c8118ba6a0831edc389502588b6166a811cbb3064a42148128b3320460dec840865d0cb62e1c5368ab115da2ec48208ba9101628545098ccb1a7a32fc85c8bef116e252c84990bf0b2e166422380d7110e07cc71450bf8c2e184c608509386f642261929092a1032ccc1bd8b871016284c65f884b20822ea45d887a321122eb43d28bab0e3a356c6d29097213141064029040a0472ec41929081202a197432d8b8714da2ac45768baf20462ea485c8bef116625cc85e8b1906f2037485f8e17134a) (ReplayFast.packedGroup 6 0x4a40238566a0930dcc82450dd9f7a28ac512893d194a4372824caa915ca2994192904922ce45948b051679f7a323c7db51658cb6197419283d722c628ac512893d194a32fc1a283af075a21340689084a2c7196c32e832507ae37fc4158619195e30444578bef13ee458c4268a39146e24f44a3913d075d458e19283d70f5a0bdc1d6877b129224f454f4caf864a32ba824cae514ca0c941eb90b90cae290451c8a37127a33b46739089068a37fc7de91590c3241240715161a0d2213a8afc32507ae28545098ce71a7a251c65f8dff1f7a0ebc42786190cba44f28aeca2f139a1a7284fc619213d456e44d882aa2b302dc2da51578f4a2f328aac5630d41454e3a7829ca2a3009c0128001024d453e4048b00a29b120c37c514b821a051a8a4c5811721451e2678ae0a28b25046958126a2873c1484491418412301a89fc0bd0b6944f61929089068a224405c88e302a144de63d9092a1470bac8518bbf16820dcc89b513983461a7289bc6151bfe28ac690893d1ea22c245668a89064a0f5c4058f0521c642241a28a9f17b6081c10480d71792165c499845b088e1bd460687371c4244c62338b82a1470bac20590a3166a44c489b8373064a0f5c89c884f147228dc49e8ced128e0d141d780dd034e2c6c2da90bd173144e619283d7035619841d78b99129224f41a280dd217a2c6a89bd131166a44e41b98af114e20c941eb8937226e213249bc32507ae1ec417b8bb7075a1c944a48937127a28c47828a9f1056081c77c8bb4a2732cd45788a71156a0dcc89c513b864a28ac512893d126632941d783ad03f61d4414e8061041e054406b8348a2730c941eb91351a3244de51c8a37127a339c4a390e3211237fc1d7861d226623747105135864a0f5c45688b311c644d46ff882b0c3a187c7108cafa1120b0c6578938a26b0c945158a25127a329489983aea2632cd419283d717760dec61e8a151426339c4a38cbf10560eb4426876b0e9a0a3c3d187631771428e30a8dff144a32fc427865b0cba21341eb8325194a0eb417b83af145e27345158f51117a449c8518ad5153222b44719130a1470dcc7a89127109e197442682f7148224f478290e3211208242c390a2a2670c94871834501ae0542898c151225b037c2cc512781ae1662891cc3b125d43d63608eb699f7197c67d50ed8a8e16ca6b6c65f1ada35da851caad15d241de68b90238cb643b268bc8b321ea2fba175d02305d62d6468b8f2d8b022d1a68bcb57169a2ca48918b55081641dc5a78d1706e20dfc587902f217a20745a485f10cae29045a28a3919da16cc24c872516a1345e893884f147a28fc4e6889d1e5a2d2485e8b0f03ae345c34e4f2da24e213c51c89d7147e227451e89cd146e22d47a8839d225a1e8c796820b04222b6c52d9131107e20f43088c1d0d360b74851513193ae2b6454e8adb14b2296c3b587831a022d4c0b886c31cd21b7c4998e2108ca41c2896cced0b663d444eb8ad9153a29641ce8f2d04160844896883f107a0f243088439086e1a6c2cb81d103aa0c5c29c912f88da304a896c9d715b22a7456d8a5914b61dac3c18d0116a605c43618e690ea6388436f8933088a41c61968c0c9e5b3cb441e876b0f0641c2895c6c316a53cb656d8a5b0c2218dc34d8c2f1a0215845a2883f0e7a3cb2894c0db025541de56d8a5b169a44941e49077224e213c51f889d0872075c8778b0ea24f195c88f5077969a0dfc587902f217a2d2432b8a4120ee35b2892c841107e1e7c60e5123969a102c4038a13224332fc520911f8b0e2d2206ac8b317de42fc700859708da119471080d51c8144763938d5aa23722cc5f790bf1c02036c06990f59c42118472050c58d8e1b1472050719cce2d4a4b1c6570b690bae81182eb177a258c2c08b8892c72efc59a8af114e22ad41e5837312c605cc5238f05176a081c8384e338f4a2ee20b9c3730796102c1928939128234f46528cbf19ae25741d783ad109a213c21c843703560bdc2a48173063222cc4778e2103b203742cc851b0b35258e59a8373177631e459a8bbf1776102c1b983cb21962ed45788ab5109a213c3c985490796202c87a8a1f034a258a175c325218a0bac59f8bdd1c662c941bc840b20f9446685f8e16a22f25046958cd7127e369c06e804708d630bc6c38dd2a22b22cc5f788b7110e388485f8460a1fb080c1594e33967e0dcc71950f1910e069c47081509c672cfc7198bd9081642f45d18657148228e451b8a3f128e227482590f09c672c14564880b142a34f420583b5876a38a2175d0c505d6408a19dc0df01ae38844558c0d114a08ec025827285d70bac5a08373064a0cec7198b2720fb0f2c8724f6d8be243f219dcb4106762f6c5848acd15120c9483e8ba51c662c9c06e83cb080e10240eb83451272250469e890b19ae27344ae85991eda288430b861311660c647104e3396820cec5ed8391103a206c2f88b831c66084c3988bc8a227268c2cc4e3387963c1449f89411862335c3988bc908d638cc617507d864a0f2c85e8b2701ba075c1a289411a56374c7aa8b8286772c245668a89064a0dec4058a15143e332c69e8947113a438c84483cb1c520d1410480d7067641f48258151075d41f61bd880b142a34f41928b09159a2a241e5834501ba035c71482092112438c509890b080e10242c386d3174a))))) (q (q (q (ReplayFast.packedGroup 6 0x2eca002c32505d600146c18ab514e22bc459a8875177a0f5c205837319422e240cf884f1a32213449b913502e628ac5128a31127a329444e90e3075e10e40d5919f03b105ce5388af106e60f5c55a882b0ed605cc5238c71176a081c837419f86e60f5c1928a39146e28fc49e8ce7128e22748718dff075e10e430e819f227932861b9840b194144d61eb832506f2448449c8ca5075e06ac89a513b83f6454a650c593194142e649e8344a0d305dc8b6505b8be228a26c1d05b1b0641a459786151bfe289465f840b148246da834d1971b07416c1eb83251b06102c83486151bfe28946528cbf075e213c5208d19109a06ac85c506986e641a4520906aa173437485c8325144a32941d682f7011a22b448f88e32275470e37986f70e6e121a647cc8f1bfd464639e881ea2430de46fe50dda2422ac285cd19115d941ae85c8b86a0cf323c1a24d83a0b60f5c192859320d6197420591c306e643746c18a2b144a24f4652834520ce0eba8e1c59306f2360c1bc8a31113a460a835c59320d53d063d784971e8235da8e0cdff1db61a6a8dfc71f103d42263bc8c10a0b7416c8448657236f43a4599507d86ea41f2844cb330816213c51f889d234e0c941e58a37128e0eb41d78a391532295484490e8a367051c0a4818f03c9422667683250b6644fc2da89330896069c0fd904ca0b7001417591b710ea2e4c82d91b31761416e1b9840b20fa2c941e58a85160a2b241928d11109e2f1c51c8a37147e1cc449e8947113a42248718f05068a0ebc1d68437041202e418b905b20862e8c8dec3911ae5129e02384a6949f17c45274ed7821a177476b51bb8be21cac8dcc391103d129e86884cd08ba129a8dbc5811762001443a82eaa36b28fc44e91a6a367195c8d8c587174546be2a9850aa0bb1e0437849298c2a45d2002c00514723484494905d166924a60028db1167a0dcc49451ad94321d9a8d1c617225924a600291a31b622cf44948b90a3571c743c986f2a3532f4c3618bc4a34f102c8d2c3cb1fc9468e0028db10b262cf41b99068800b001480a91958b0246528d0c047099542163d59084a33f22b4479519d8d42145c34e518d808e46328cdc25b0e35466612a8366a32f160459943d5864a0f528cac57f202542161099058800b00145dd9015166a0dec5c48af1156a3cb482a8a151a7a251c205884d1a320f2c1da4d4f8d8e1b1428f8c06876b0c941a283af075a035c0d59084800b00145588aed16662e1c5d7840b076900166a7800520293ed63c4884287ab0f547da40058cae00148745193a032202a840c51f1821001632d865d2102195c88280052323161c57440058c26185c32e832506f61d4482a8a151a7a251c6548e2111ba102c1da800502a244de1e583ae876b0dec82a8a151a7a0ed2899c209068d42961be8e1101ba285469e90a4a2131e2437b507d864a41f26a7cd4f167a2cbc80a8a9914aa2b54192865d0cb6102c426901907963b544058a15199634f44a38e2921c60eb40f782bf05ee345a6a7d0150cba196c6a7908195ca2aa45c8837b2101353e20591090156029c58086a31a9e4152884d1330cae0dcc88451338cae44cc7969104a267257c4a486570cb6197419283cb06e610dc1d78317226e2b145f788df02a244cc6679126a26f3b540a888e3115a44862c38aac9e5b0dec4058c3f21c51d461bd913685d71d445a5875105d62d648908f2ca31f0f6441582c3075946364c485470999462e3bc8a10a313102c8c15187909e1044209882d10521a6c81183d90a32304a8c2c3ad07620cb40a85121a2422d2a8bec5210af944865a6840b22fa4484512518387a246060eb8438a2ff2b6c00a8019002e27428becb4d0c2a33da8bdc80b22f3285483bcce719ed1d463a88bb30ea241dc599516599ce37fa83bc37320ed457e30a8b86a0ef1d445998751174e1d44175840b14da2bb48af8809175e2bb45588a6d21ba41dc2c99179163245944278a3719ce360a8bcd179144a32fc52090bd172d45e62c98d82a0ef0c941eb907714da2ac45768b870c2a37fc5128ca5197e0eb4426884f1a320bdc32e9134a18f28ac69090a390162eba83bcb87064a0f5c30a8dff145624f46538f0521c642241a2820901ae18546ff8a2f139a289465f8a2b1ea210442098ab115da41da3a8d0a30ea2431a8bbc1a7017a05428bacd1b1bfd45ce1778274a2e3158c24a84cca2d306b40d18128995f06c432a8bee8ea3428c1758751166a102c1b98ca195e229c455a832507ae45a45dd8caf1456289449e8ca5197e0d141d7884d109e34640ba80b9126e06ac6504caf864a0f5c6ff882b0a3e32bc8b6817703020ebc1a2916f927a25228b6c62122d722444dc51699a360f5c5788a71064a37fc4159169030231ee63d8344a2d3147c31089bb226e019a3a8d0a305d6102c3a88581165d459e2f4881ca2c7005c4d7475186e61d428b0c0b901c5412600b8a068ea3412419283d721ba1d446c1d0dd064a0f5c6ff882b0c3232bc6c1884f147228dc51e88d5127a251c4e68ca7068a0ebc05c9045182245844554d838cae360c8b1857f15d1458e32b90dd22c615fc55650dd864a0f5c86e5161a27a265c46291608ea328ac512893d194a32fc7829089068a0ebc1d6884d109e082405c82f70cba05444718c73053a1d4449951618112069c0cf80e30d42) (ReplayFast.packedGroup 6 0x4bf6183876298370abc60d52fb87c210da97cc2b5078945061079140a1c30f7c87052f790e6217a97ac80b1a3e10e224ac65f092a16ca6a7ca4d148a008c2cb86e71a9e1b8a979c8911372188a978c72d103d4bbe2328886a5274a4c42752ed9c82482261fc3e1187d4bae1f080dd0c2a444a966c0130022003c96652e98caa45524d1c0dd1346385a814d0290dbd445e06e9116a0cf419c41552e78f5622ca972c9711142012c06e846ea5c71ddc86492e18a3620a296fc80b25bb3a642db52db802600440078a73259b4b344c652d9806600b42bd85d309dd4b5e01980310e6a1be2960c0130022003c96052d5a58228324a7c891129d4b4e0098011001e17bc2f589cf14c64b462359240a59f0ed48b652cd8026004400786152597160450652c98a864b1e22284f4a58b3a8c1e052c3855e028289cc65922714b062c0898ca57f013409352bd8d16296a95dc93117f50a161b88284a573194c433504b8812412a940c0fd021a4a0295bc4131f714ad61be8c3ea56721b442f52b18a2a145c2cb52afa55a10e40be81790b314ab60c192ab82fe1662954c7a310a54a9e0a08a52a54b19ac43152a38faa0282950c3d7144d4a7e6fc882aa53b0f8406b8344a537085494cc3dd06854a5e1578762a52b003c008801313194a4e68c888ca52313a44fa46d799ce1b5c414528f8b2a0d1a946c7b722391b5e665894b0dae165a73ec37b04261b0c73e528b842639f2944c67518854a1e33b80a0a50b03f4941c1cb02814a062da8a6aa4ff075c21c895f24fb348472b527b8f8e1f1405052798e2a0c0419152778d8a1b1c60651178426445c1a351db842611ac8ed8346a4eb004c008800f0e4a1cfc4e18e9f135d49ce673927187c220ca8a5c02f005a452a937c375139d204635d88110d6d43d639890f514ed49b60a58147036e0792935c7830ec149a623582131d2d499e1f086a31db620ca932ca2f139a3a6a931cdff13a149863e3925f8842218287ac0130022003c392873f0e7a270c4d790f514c549768938215041a496e06f925988da1194603525792622892354d07514fd07a60f481e30d5206e4431525583760792929c77907c620ca733c2151ccd1e363c6878b00f5494607983548f4301dc03a87a0a49f0f241ac524d8b6e3cbe7978706a4971264023870711af235c26652498e7a13ba923c4570a9a12fa922c49f09422fc2921c3f707f201ea636c83f107a0fdc1fc8c6c9b1f20fc41e86f30332363a919c2e12465490606e89a30b3548fe2bd84eca47b113c25f523b8af61afa91cca2b13ae1b7a91bc54109ed48d63d187f6a467062c2015231831a0f12917c3c105ae0f1a179c2f303ea0a6a916c3c1078a0c247e0522b845a1bca914c3e106e6084c911522787ca074c21f52258a2e45b2911c9d7127a1b84910c8010685487e35a86bf0376078a90ec38b190a0d9c06184190229486e287846ea433476436f521795e6005c00a8a08a42b1b1c1938932a4270f841ba834b240230861068c20a4230f9c3bc882aa41f1b1c193894aa41b0e2c1b3520b807a3044904c545240f06c45f75205892216da901c253071e0a22900c0d106520d128ffc3e106ea24f44eb834b068603640688801064e1b8437187770ef2117c60351fd802e006402050cb86f6432a8fdc7b70e2947e601780330b5947de3a4877a94df18ac5778a6ea28f02ac0529146a3eb1e4c41e4a6f94de3dba8f9c879108138468f983ac987f03747088c3f068947ce0f782bf05393c4624a8f10a3e307cc10c51ef9e3a16d277cc2071df147a606b9142a28b252451c91e884f7009c012827b194e451452851ed91b626c28f5c65f174147a61d6874d1099479e30f861d20ad47968468808a3c7335c4014dfd86ea37f28f0c0dd221d477e3158a6ea3bb33b402e51db999e166a737c45b1cdd4766618892ea3af00dc01d8ab9042609ca8eac0dd1ba533c63ce8cf0a3a744341098af4a3a3119c26351cfa39e02bc05985fd0d7d473e05780b30d79473601e80390b6d44c60338998981f303c7104447948e2ea2175c44716b22d34175913108162d344278a3719ce33dc30a91cb968e16045a551c98e4a207a8e3c37f231109a621c82690875471630d91b787b620b28cfc9cb1e8a427c710519785e20bec13a5181859a20aa89ec77510550bae22382eb16ae21d489e51318cae44c2746c6111d19457638f86f2a2a70dfc0eb843ca27b111c5aa9019088e2d545a68b591016284c65f840b148244c65a485871695440e366823b0e053cb620591808ea31c846984447800a2d043a883731682111c5e48f2d153d111e2238f2d928628c46ff8bbf0c2a3cb2223cb4122062f6c5df8173172a18546ff8a2b07ae2d0463882071ea20c941a280d721c62c245668a890b2e24cc22d84470dea450c39b9130a26b45746ff5103977e0dec4948f2d82e62e523a8c00505d62f7443a87509b0712642634ca1914a22aa3a8c00516822f6c82a8a151a7a1d445238bc88ea300145ee8ca1000a2efc5a08bdb20aa285469e8ccb14262e5417587930ea21844714820722051d465ca8a89064a0dec1e5834501ae3cb45848751159a38a410482070f260e744218f6b226a2f5c6c19102a26b1bdc37987e10e662f9c2434d838c2622ac49886cf110d32860028172926f07540c0869c833f12442d941738b02)) (q (ReplayFast.packedGroup 6 0x11ac36086df18d60b341068d8901ae037406f92750a32147c23084cf181a4a1e4508048a4eb29345228023182238844519213981a012424984caa2974af453b8a4d148a004c0088023001e084c68a89f50e4e270c7688cb108da119487a8329064e3034443833b06960f741ef88aa86774af453b846508da084c5268a4500460374972833b059209da87ad2bd14ee084c5268a4500460d1c84880dd0675345695e8a7704262934522802308d631ac61790c910021b1c362851f0b3643848488c0e8b8317b42734073a57a29dc9608a6700260044007868b13a201cc53985c1141621dc40e881b0bde17ac4e78a6301ba11ac2cd89a1186249d22e0c07314e621ec0398a730026004400785c113ea17ac39e88228b830cf49608a6700e629cc2e08a8b0022003c009868b13a24af453b8a4d148a008c235881d0bde17544e78a6b01ba166c4cd89a1134a3d444858da7128628ac24a8dff2422187430f8067242626642488569098d1706008800f00261a2c4e883e1257a29dc43885c114be0c9496990f51045170620d886106ce218c187928680e7004400780130d16274495e8a772582299c017802d0d22345454585c114a6452c9a285f1150629ac531814108d6042c0398a0b254718544d5c5970d533d445158dfe80e7299c34592bd14ee01c4037807310d21aa41fd883f10821dac30886491bee29ec95189aa8d5321a420d86a88b83345454586910022003c009868b13a24b04533833d022e03740eb928506d203f409288d319964d245058869268e207443185c10be94d2630a8e16a68f20742ec8abb10c54a16202841b20fa297a68ac011001e004c34589d12582299c9428a0b268e207440d9349139e4d341b4836b080a34544fa87430e564cca68ad2bd14ee075c06e8d151ba61cfc52b4d1581ba234c46a8ccb12be3cec68a8fe4a69b075c06e833d0026004400780fd024a234448589630b7e0082814c61120514d26007801100264d1c40d881d0d221a2c4e892bd14ee4b04533802f005a452c2f88a8314d6298c0a0846b01fa258c4d48d3524e94d1e007801100264a1443a8a0aa68b01bc017802d24d94d0e0098011001e4d062c3898ca50b004400780130d1627449608a670c2a37fc5158a2f1ea233b44e692850042452c70b89cea50b00bc01686571c2e258c34e928514a54cfe2078c12a67b106c4c8526f90d6218a8fcc33d101d2a0e037813303ca06e41b4433d802600440078371067a28345418a070d160ddc4e84a8386e2004c008800f0d162744937806f005e00b482785e90296051c8fc81b70d62079219ec33d145633b4690880715064cf49a4837100260044007934726862a2c52b9345267e1d0c4e1932f14c54cf6008800f00260dc4345926f13a10cf61b880130022003c34589d124de4d04545833d13524cf45419349268d452e2ee914aa6930044007801306e21a2c4e8806f005e00b41b98a5726924d329a3c011001e004c1b8868b13a20da407e810d14d60dcc52b933f13861cfc9a353418022003c0098371267a2a0c34589d106e60dd452b8a53267e270c9a09345265e1d0c4fa534180de00bc0168423269a0d8c0a09341028d4d3601680310e7e0a22997d2bd14ee1b041b4836701fa043411c932ea69718542cb534986c605040a381b9268317bc0f2433d8022003c00983710d16274419e8373135d0cf699e8a83067a0dc49a05347806600b40098011001e258c2db8a73091e12644fa85eb09d54d161b8886f10354d0e1b88011001e004c345837313a14d060098011001e1a2c40d89d110f621d4539930314150cf695e8a770026003c008933f13861b046658d3506e21d0c531846b18d61a2c4e8833d0b354cfe016803124071cb4901533d86e200bc018933ca5874ce49615291a57a29dc3608a1f113a286c61d8033005a004c008800f00620a341448315063e08e4383848f25060da4086810b14d6028424c857325214a0e017802d080a0d8c941843aa67b0ddc99dc35714b54ce63e7867f10cd4cde0d181a5109d4cd643387e110c54cce186825ca663075c06e8124a65f29ac24c924ca57b4af4541803300621cc437a532d90564cae673895c8b8b1c6c1b7848f0b8a03f42db8a6aa65301bc0078609200d4c9e11c836ea5af21b443052bd8026004400792d7135e4af4019802f00621bdc3b587931416202450a8ce710562fd41e4835914b54c961e4807100de101420d8421084610e420080a103ae4a2453953238652252a990c25d06dd4c7e086839aa57b0dc41bd92bc9e133c242db51dfa3be20f296bc011001e004c98f89d106ee4b5a98fc02f00624c661c38356a5af004c0078011005e00c498c83c906b227441f08a0b0f264b5a98cc03300623ec498c531b85f24c6a98ec2f309ea1d6a98dc2ed086d4c660098011001e4b5c3c98a2714154c5e29c8568a62b296c0178031249d4c4e0eb8ea726231a8c29d8566a61f12642b3530d805e00c4985c3f106b14a1e33a9286a613293452280230e0e1c0c2a38bef182211b436f93078a3e165a3aec8751a951aa60098011001e218443187a30aba194c3ae92a30142270c3e886a88ebb01c4037801100e6026c34081c10c920f1c41e875d056942461ee9090a60b0f741a182c5858a10da060c0d701814c0e30a8dfea6030abc1e352ff8a8a1c02951c7d32545) (q (ReplayFast.packedGroup 6 0x1b049a18a6b143630ec509890b192228746958cf5142a332c69a848f093216c44fa812926ae099c2ef8703225e299a289d2bd14ee004c008800f135e1b049a18a6b140e201c50d8c3b1426242c6488a1f113a28746958cf5142a332c69a8073067a00bc0188fbf0cb226342c08a670676273c1cd81d70a260d642d883c9024a04a451080db01a6353a7dfc0130022003c96a8013001e004450388071426242c9a18a6b00ba27d42d9848f0d2228744e68a1b19ea285469a8033005a164c19d89cf0bee075c7df84e6a11301cc019802d0b661a84247856109ce205c274433ba57a29dc0098011001e26bc3608073067a0e441c48a0713a2201c9458213142a32c46358d3d0675360e9a18a6b257a29dc34880130022003c4d786c100e60cf44e7934f0716281c4038a151436284c69a8ccb19ea369c61d890b1922144c84487030f464c2408080ff25ee49ec1058c6904e609bc3b5811b062a353c2cc861f1b061fec43c8a0aa5ef1e8c3d88a8b0cd64bda984d2bd14ee0cf40098011001e26bc039934f0716281c4038a1b19ea1a444e7908926aa4d0c53586c118761c0c3d185131426242c6488a1f113a28746958a15199634d42da8653267a44bc0e993090f624bdc545535586320844137512fa68629ac95e8a770026004400789af067a29345228023024a04a406d80d31a9e10f413782fd041649126a7d2bd14ee2934522802306320c5c135912f1a9d4cf632980130022003c0e6866103622a2c21c8867262a4cf2844c513268629ac95e8a770026004400789af0d82201c50d8c3b1426242c6488a1f113a28746958cf5142a332c69a833d047a08ec93d85b5211207340d8812904ce10f2844c23d047649ec95e8a77149a29140118bef248a259c06985990b364d54092846d04ca074c311908918d149ee5268a45004649ea289d34314d64af453b80130022003c4d786c1100e286c61d8a131216324450a8d35143a0cf45268a45004616dc7b38701020203fc11e90a717de119449089650dbe144c3a584f6a6af00cc016932ea6ab4af453b859b08ca1b045268a450046049c095810101fe074c853827304ea084418b9308a69f004c0078011139e4d0c53589af00e60cf495e8a7713a20e6c06e933113064d4c4fa85eb269d4d4e24c935188d646829a7c33d0026004400789af13a2273c06e9331130601cc1cd934314d600cc0168d83249143d62bd924886774cc428e846506760d4487a534d9a6a31aa998d2bd14ee084c69a8d3d1da232c41a58347059e0f7c96c531587964c52997c57b09cd4bf62028862a5cb0f2c19289a6a5b34af453b8a4d00461474953c46506a23882948c11306dd49ee08080ff248949d61f480d90695477e32f8d76a3b7097418792fca297084c8ed880118d534563d2884c95070c543fc468b88be1b143714351948a008c1948327181901ce1a88a5f0022003c009868b13a20f2c1928073140e4af453b92c114ce0cf468a89f51506452c8fc836906ce285469e8a47068a295c06e824f24ea294a8a5ca5f0022003c009868b13a20f2c8a58073140e4af453b833d005a00c4202880b2196287c52b889d051a3a6618a84369507452c0098011001e01cc503833d006600b42b884e9091e12b42578a6b1386202c74c927a86a3452c019802f005a004c008800f0062477c1a889d11506008468a89f525b229cc94892830ae212b42745291802600440078073140e4b04533833d23f20da450e8d2b26614a0e20c8417014134568a580130022003c0398a072582299c19e92bd14ee00b4018846b101e285450f8d35199634f444e8d1514ae0a24129828d13860c543608c6b1b12037419f8a5325064cba541d1df0022003c0098031005e0d444e8914b00e6281c9608a67067a00b44058a15142634d46658d3d12162a0c5318d1514ae0a2412989c3093249ea541d2c1002600440078073140e0cf44058a131216452c541848f0b6e49ec07e8a7b06d20dac12d84af08320282541c5af006600bc01684e909d615ec2b885f7150629cc0a080fd02164a044b180a10ca62a2c3e3841710cd49ee19e92bd14ee16dc7b38d8d81fa36326c1d2bd14ee15842bd8a6308d6360a8efc3c925ca477c545841b10d60da44308863038a49ea8efc011001e004c98689d1229601cc50392bd14ee4b04533833d149a291401680230062202c50a8a1b143e34d46658d3d18762274953887923be1e0c9a68a631a2a295c1448253051a29ec11c83150d821c0c94887af1ece10dc63587b1139e124c207820d116e4804443534d806600b4009857b25b213a43fa855b0f6e12fa8efc011001e004c98689d1254e4af453b92c114ce0cf40398a071016285469a914b006600b40188a7f0d86477c3b58e15251627d452b857b0512094c274823913864d1e2478f66a3bf00440078013261a2744953887923bd4a9e9608a67067a004c008800f00e6281c4058a1f113a28746958a13121629cc95380fd2662258c53552a794e601bc017802d06d2101420c8fe503ca4a9a998c0130022003c07e810d2662273a9a2c1d702494cee3b68a7ea5cb00bc018807100de0d5c20152d3931215a28a5c02f0062452c99d5275821602828a5c33d002600440078073140e203c50d8da719ea285469e8ccb1a6a4af453b92c114ce2914011914b14ae1d043948a631386) (ReplayFast.packedGroup 6 0x8c37086e710021b1c362858121220d0c1a38a6707be11b460740718ec21dac3c18bf5141501be00780130022263432980130022003c039802d14a60e4450392bd14ee0e244e8838d135e084c19e880f142a34f471489911426242c50d8cf51a6a01bc1e4834b068616044008a6725161b8c94080df25b20dbc11c935480df4ca41e04031801e004c00892bd14ee01cc0168a53071227441c689af04260e44503833d101e285469e8e291322339c1338a7b00e201bc20d87bf19d6219c4358a0b08060f843c88c39200e0704018933b105500c620d92c2805f1f24430402d80e600b452d803103a607342e2930d14be4c54289833d00260044007838b140e4af453b880f143e22745098cbf142a34d41338a4d148a008c0178a8b08163464426843705e2224c5f78a030f66304473480130022003c96a403180e600b452d85c5261a297c98a833d00260044007838b140e203c50f889d0872102c545802f8b8a00b452d802f00620d6419e80130022003c039838b140e203c50f889d04ce29ec3df932514c721ac43045c5805a296c0178031249e003c00880131416144c19e8073005a296c1c58a07257a29dc1c389af101e287c44e8a1b1b4e28546738a4d004639544ff85c519aa489c510882b0eee1b746c48c1114c644be4cb9089808e434498b84ca9b13099c53d8073005a296c1c380710ed61edc39392791b1133560098011001e282c039802d14b60cf41c58a07257a29dc4078a1519ce39544ff826714f60c543db882b0ed633546c489f499ab004c008800f141601cc0168a5b067a0e2c50392bd14ee0e1c4d7880f0b8a09ac50d8da70dba4344265853919aa4b045064cd5a57a29dc3bb8513067a004c008800f00e600b452d838b140e203c50a8ce7149a008c41692cd0c3e44c42b445c584ce29ec0098011001e282c039802d14b60cf41c58a07257a29dc1c389af101e28546738e5513fe284c4858a1b19ea01c4037802f006220ac3b587b719aa0c546c48a63008e09cc11c835908021d8c1db85c49b130cf40098011001e01cc0168a5b0716281c4078a1d139a099c53d87270ff215842bd8a7303ae4b343514cd580260044007900504de27d411c8dc68a270cf40098011001e01cc0168a5b0716281c95e8a77101e28546738513141626863bc859187c620aa289c0130022003c039802d14b60e1c4d78319067a0e2c50392bd14ee203c50f889d1436099c53d930d14be4c5445f8a21086e27fc539840508162a2c3e492d688c70c64510402d801e004c008802d25a90d460de811480671ca4689402d81ba4af453b8331022e099c53d8073067a00cc01680130022003c1a883dd067634f44ae8a150a2626bc1cd83191442205453989f50bd61cac2bd84ee86a3037495e8a77067a2934011846304260d444d089a51862250c1a3834b10020f7c2c892bd0dc629da1a8c0dd06a2166a40ac46b19aa452a1a8c33d01ba4af453b84630426295c46980730662045c12f839b04ce29ec5268a4500260044011800f08da11ac23289f50e560d441a3893f186242245358e170c223624710912f0bd6205453992db03ae282c09280ff181a20f4363876b0dc144be95e8a7708c6099c53d80730662045c12f839b0026003c008846b13ea1cac019802d09de15ec53993490eba282a6c4c46300e60cc408b825f0736099c6c48a7aa1131cac019802d096217642754d898026004400786170c3e29cc50585eb0eb90d4652680130022008c00783510b32388430b861f14e6282c43b8d838bd6206252bd2bd14ee29340118ccb1a7a0d1c1a583df0b36164623692a688c7099c53d833d14ae144c50a8a1d1a56118a289c0130022003c039838f23f2281a231ca5701ba4af453b8a4d006600b400980110046003c6658d3d0a260d1c870820d1b1211b42358465182227d423188a30e5e008402684b1025613ac0eb85d314e5099e0078013002201cc133838713a20e3c503838d139e4b0453392bd14ee0cf412f8807142a332c50e8d2b1a7a037419d851321c230fc7008d89257a29dc526802308da11ac6088891114626e4026812b03ae188a289c0dd257a29dc52680230b3611b4235846506a22284710804d03a604aa231ca4d148a008c7108c11181a228c07f92be86770f7410a834a84cf004c008800f25aa004c007801100e6099c1c889cf071627449a18a6b257a29dc4d786c1067a164c06e85912662360c4698983135227244f08a7326a6075c4fa8125211216c432986570e022a2c3d1928510cd099e9a18a6b002600440078a07100e284c485851314e60cec4e782670b660174247912e8677004c008800f140e201c50d8cf5142a34d419d92d484cf144c53980130022003c503934314d601cc0178031022e0e6c1ac83c904ce07340e98463091e1264897c9f526ae177c5338d830b21118e95e8a770026004400789af0d824d0c5358807143630ec509890b1922287c44e8a151a6a0cf45268a4500463d9c2db8239047a03f407f8bef06de429c20284370632098460884631961099e017803100e6045c1cd835907924af453b80130022003c5038807143e2274509890b268629ac19e8439080a099c7b38fbf8b6e08e46a7c0fd06dd099e95e8a77002600440078a07100e287c44e833d005e00c4039811707360d641e48439036210fc2898a73135e)))) (q (q (ReplayFast.packedGroup 6 0x195c2d88af30c4e2b9c9b3936b88b61bc2794c7931946277c57d936901fa295c4058a1b19ea28546658091011e024c378845b26d645fc71b80af015a166c06780dd1e514dae37982070de2116c07e8a5715c602bc056806d24562b5c77b8ae7090e166c22780cf02862b4c023827304721c5a52bc0af015a295a9b4c80726d22b9c9b589df0122023c0498a15113e332c67386571e363d3c57986110c9a18ac2cb8b0726df116c6d18828a6d34da4577862715e6195c7cb536d8ed61fe29b5c9df15f61c744ef864d26d33c6c7cb4ca393be328c3938afa9d0716144b74ca393be328c3268f1b15f602cc056806d09da13bc247844f09163a0c8f24f1b816602bc32986570d6e2bca741c0b1015e02b4048808f01260dc47418ad30292052c06180f312de09648bf828b06f62b5a651c9df15f602cc05780ad0e42328c27684ef15ce123c22d9367135224d46658a1d0b36202c06783711d063c6a9b3c9df15f602cc05780ad0b6616dc329865701fa2bcc35b86110b2e332c50a880b14af0dc40a48e8315a5277e05980ad13be201c509890b14ae4d9457185b3091e1ccc2765365921601724efc807142631bc65f865715e6023c04880931e9e02bc32980b30d6e189c573862b160e184432f8661151e028c52588071e32285422d8ccb19ce277c2cc8829105a05fc28e82cf18222fbc3d8870905f2213252bcaf714ae2bcc32b936494af295c8e75365900e284c4858ef726bd4d8e2b386a0a6bf01b42d989df26b7114c2454a57900e21e4583935f142a339c66586fb0b5e2a3c05980ad0146292c049861115de20a4313876b0eda2b9c57f85990b2e295c22d846b0f462b8c9ad84e6a6bf284c65f8847121616bc05980af011e024c35b86530d1e212c3d187a515fe4d7c02e8ae2a6bf1bec2d780b3015a024c9af936189da48f4277535f8df616bc36a80b3015a024c03687e926b6139c5f3935d8b02122a9adc4bf08aa1d829acc90904814d5e1098df3148d4d3e39f9343871e206a99ec3f1077d4cee44e8436a6630dac9998368a653007407b532585621d9a97bc35706a6065497b531586a64c361f683ef00f54c261ab83530de61bd40ca853125ef0b9403d52ed872a0e5c0284f6f8a66066403d4641a5b219047b78d0125b70fcc41f52d9908220f41fa8d00a5af1e3c1fc8840a5ab275c49e92210dc54b362bd85df0d6924463bb891082f7427c34d869d0ac605ec60952c39a3620b4960c69525e94afe4268d19266e0bc45f752bd805600a437352a794a22b4445752858e2a4a1438952958e4e1edc8208715250b12ac12c8044a507019c4fc877aa5031b64910527b81da03d40b6527981be40746c58598a4bb032c55d524795a6005c00c8015139d490e1b3836b03860452903c4ef248e13aa07cc0c701f147f6035806908360fea6c4c357018e3d92436c86d1b1147e62c1896ea297110c2d951258b023d3a636c843079210fa007c00f18d944660079242a223003c8fe4cf1801e33c23c6c00f0f193f1e0078fc69b1f003c6c750df801e449280dc00f2221402600790de9ffb003c7fe5007801e402204bc00f012d3fd60078ff49587003c5614ffb801e3fea04ac00f0129010600780408133003c04c4043801e010a022c00f00892a9e0078aa69ee3003c7b84d7b801e35ea7b7c00f1edd3e1e0078f869f93003c7e44f65801e3d926f6c00f1bd937860078de09a03003c6804c1d801e3072627c00f189d31860078c6080f7003c03d4c17801e305a3c7c00f0f1d30660078c189fb7028c52580dd03ae0cec095911911460132743cf4f1b1302cc0578e8699ab49742cc4c8f8a461422610c38324fd303e0c5816a95170b541594a7f831a05b253dc53b240d29de1aa8359072a08ca539c00f0082010c6424a6b8cc2103c4294a678cae1a6a52fc46d08ca308252dc8010176212c42687010e06110c0fb82f925d9295e50a8a1b1426332c6738c3b197e20a4416884b109a05fc16785970a3a22bc4fb877b0dae0cdc0d8880101760e7c38087030a8a07dc17c808d11c92486648849f09ee2482522c6c104ce02842e28a4494a715ec39384e8949b16dc2a285b4814331a450880a0948b429c5f7826f059230422e2c23d22021c0a289c1010b6a0694092433d83961aea133c2110143082c60340738b36084c0378465068e0d2c4008329255a1b8444382cf115501c6007804300820c9441a899080df08341938346805b1cf46c1402381ba2052009c11306d100466478c70801f4af453b80130022003c19e8073005a294c1c88389071a281c4e889af0426203c50a802314fe1b0c945877125aa34d495e8a770dc6295c06f92d91295008e007801300224af453b8073005a294c1c489d1071a26bc1098391140e0cf44078a151a7a38a44c88ce704ce29ec011835d25061f2c38d855300e1008e007801300224af453b8073005a294c1c489d1071a26bc1098391140e0cf44078a151a7a38a44c88d3504ce29ec03792950a261dac7ed80310142008c96540318f9a4a5a011c02d14a6004c0078011067a01cc1c88a07257a29dc1c689af101e285469e838913a2161c53580311516084c7148991143a27345098cbf143633d45268a4500460674085816706de0f040e482390792072c0ef935504de0d2c539831701be195c80d4513a57a29dc1098a4d148a) (ReplayFast.packedGroup 6 0x1a3c329886d160e473c2c98a39146e33b46908ce7270217ac571805d15f63d1c9d1882a94b72b4c1608b0314b649f451c4a5b8b2605548e78f490b5e0b042fc886d160e4e043088a8f016602c40518a4b142a286c6658ce7187616642cb88291b461dac57d87ff0ff63bb43d18a5b1295368e37d86110c9a20a42cb87211b454eae10183c6a74701a41e483e107a22b6c56f858f0b1a182407b896f078a08041ac415582aa21ec581415595a60e0c0aa4e2b912606ce4e2866482ab3d244058a13036621cc7a48ad31016284c4858cbf100a023c04880931e9e16bc2c98b0b02364ea42fc8155274a4e844268afb0f461c9c9d341558b2620147a485af1616046c2fc84c115a621b4583880b1426242c9d493a3143e22740aa861d0c3e2a3c05980b10146292c4b98c1107c6289c71582c90ef21dd421b8af715fe10343998d79116e1fe457d87a327554eb606e834aa757200450d8c3b142a332c5478a4b0e021c0c24f81f708e2221c05d859aa753040433085b4a7473d244058a13274606ce67d81b2a1db15248764cfb921632fc67d53a39e922b4c4368b07187e2b6c4058a151296284c65f8805011e024404981551e9e187430f85af0b26028c52588731616046c2fc8eed27460f8c60893a5109a213c3d1866127422bec9d3c58f25094e9654780a3081a103c5f753a38b2620147a485af023617e4776886d160e2b4c4058a13197e286c61d8a151996055430e861f151e02cc05880a31496289c71587f90f462134535840d116e2fbc60887790eea2bdc57f922b1af21bc456b8afb08b6440c365859b01a6221a749c22706b106ce4398b0a82ab3d2456985af10da2c1c2c980a3149621ec4398b031616046c1c18e570bf2380450a8a13143e034c06d8ccb19ce32fc2cb882d105233dc22d851d059e1dac4488c1111c605540d993a115f61c9c7938e92a7432a3c05191df17de4e7e206939d8f6221320d9c1010cc24cdc20781b2a733395c581537f8b1a121a899ca391095405e51c8a371ea2339c9b785969b47116c6d14f29a7262baa715c76b10da289c5834da987a220aa5f2c3e3086d21b643c8e2b016602bc8e786bb0ca64e644368b0317ca0dc41c18ad30bae17b42f18aeb15c62b9c40380af015a28545098ccb121616d407e8141019e443c3c98af697cb02cc0578e2b0d76024404780931b522f949bf4da98f264e625f2c0b3015e38ac35d8f29108221b45818b0b0ca62f9456d83f115be405c4054be590da2c0c57b80b3015e38ac35d8f290126023c2d7868f195638d44368b03101602cc0578e2b0d76194c8e7890b0b6a21041e493990ed6285469a8be508d61b9c3c1828697cb28746958a151a7a332c54780a314962b8c2f68ad301fe037470b859b069601bc2328a5f042639040be88a3009a04aa44cc72317c921b69cc876b016602bc71586bb0ca6473c2ea85e10bd617bc569889910da21049ce8da915f63c5c8998af69b532b8c9cf8da915ee1c7c9d0881a9b532b9c3b586d508d61b7c4ed8da919ae3a142cd80cf1e1e2a4a9cfcae715c61dac048808f012645fc06e939f1c9e2bda9cfc71f273e1c7c37793a2a73b0f245698ae315ce2bac3b58091011e024c400939d15ee1e2457f86c915f61c7c40d8371274245fc920845b27473a14787909ca7430d349cfc6f508a6317a9cecae715a61b5423586c30d822bfc57d802f0f924e744e989db1b52242c66b881b0b66166c396848f019e1c6c8fe825915254e7637382071d0a2b5c8648adb0716362244cd1cf0baa2bac9cc8f170f0622629cdc379248136a64ed8cd71b52166a704ccbf1c113ca67158091011e024c79453999c5620f29cbc091011e024c7a7539591de07629c9c5871e9d4dfe9bf8aeaa723103420792e6a71f0d5c0618f64a71b0b2421b538b91563884443898b12414e264038c410dc54e1e8bc8806a70b05a41e24db59b6a16629c1c76d0dc13f0e69e8ce707d23f0c1a55381900e2c0a5f6c61517d94dfe3338f4ea6fb33dc56f537b82f244c68988566a6f3265c2b34f1b8122023c04986151e362bca9bbd32b08714dd675c884ca6e718546fb4ef1816602c43b5876d1de14dc63dc8afea6d32354067812aa26717842f58f4915ce2b8c24c9132a6cf33845758f1713b22bda899c46b0b661b7c69a89a89e5321b47a74e8785823a1a78dc66b1e9d3a0e30a8e369947123c82049df816202b4129838d0515046e52b89df15f61c7408d4aef8b063a0a28bc0af015a0e240a4411d864e44ca08dc9df15f62bdc4038a13197e193478d8ca3142a2b8c9b48ccb143633d46d3890b1c6e03f405780ad08d612542cb859b019e06040a18ad3023a040408d84cf0a2e2a3c0518a4b109e212c20282fd06de2fbc11c825318224d5456b48ed911623b252bcca315c6277c57d936901fa295c4058a131216286c6d38cf5142a332c5778af70c9a3c6c7948e36a11f1c4c2c184b89e5303f454780af015a028c525846b0b66165c2cd848f0922033c0c0915902862b4c08d84cf0a2e1c5c11c825315ae099c1394aef93be2bec9b480fd14ae202c5098cbf12162bbc78d908e980b12e43894aef9e522c1c4ef8afb26d203f452b880b142632fc50a8ce7016602c430888290ed62bbc602884a95df3ca458389df15f64da407e8a571016284c50a8ce70c2220a43b58aef1216)) (q (ReplayFast.packedGroup 6 0x3c6e2f491c89dfb195c30a85b31f5a20a22fdc11b0722055457986570b5e1d7405980ad01261bec75a8b070bf62b9c30a8ead15c617c439e8e81a49248f427645fb8df616bc05780ad0122023c04985e91dfa3b9c40f814b029245fc571873f019e03f41f0849915ae16e41b98213135234f41a5411b82aa2bcc5818e8115f6201c50e89cd1426242c50d8cf5108e1d743d187a515fe3c6c3d887af151e028c70f8aeb0cae046c9d193af0d424e9408b85fb0982159c4ca93a911654e960aa8af31c3e2bac32b8b031d022bec4038a1d139a1d743d787b1108e1e8c3d28aff1e36286c67a8a131216046c9d193af0d421a740518a4b15a616cc02e86ff15c6159c2f38741132e2b9c56b93a5217d4c3e98785b2a75f05545798a8f0146292c0ea81d1116638842d986ff09322b8c3a08ad7274b0e049aa53a3900e28744e68a1312160554579919d03ae2b4c2d9849915c6179c573861308da3c629d0c2c9059e10fa9ccc51f0a321a8a9bec2c706354d7e1c483529d033a047a451558cb64552740cb03023605542d7875d0f46211c74087271dee17ca740cb03016602c43fc8f1b0ed62bfc1438e809e873d0c11a4fdb816e0d123aec75d1606201c5098cbf1fb549f636087028ebb0554579875d08162b7c2028a8f014602440478a4b0126396c5738fdb1472275c7a8893d19da3d2432b896301fa33f41b4917f06e20e441c78ad315ae225406e861300e53f6e048808f01263ca40aa888115e53c9e11b82049cb715fc04785810b0a160c72d896f078e080c1b3836f072204523aec15515e61d7457d86c11e4e2c0c70f8aeb0cae214c51c8a3d13ae3d4446a890f127a33b44f189cd00ba1c0438184a1093e08e45718aeb15f63f6c7738ae69fb72b8c0aa8af30cae1b5454780a30122023c52580930b26258c07e901d26be32142f8917f15a622541ba93a901fe184c5228fda9e4f05545798091011e024c793475d82aa2bcc048808f01261d7456b8e8516063c9e4038a13197e49f23aec15515e61b54035825f26fa28e451b8d2119ce3b1c581875d160e3c9c4148bf51056185456d83c907a22b9c1c591c906a60d5456f8efd0b9e08cc0ff921c9e4f1c9479345a18eda1b0c72a86e1079216829c0c1ff04651d769be8a391a423b1c3ae8b02a6fb05545798091011e024c93ec85323f3195c7944d0f947233b42da475d816602c4764872510ea1d743db87ff050e2bfc3b586c31a1e213275ac8751d69479e1e483d11f262b7a8e7c58f0b1a25ba7a1c0b1015a0a340ff828a9e37055405980b10ffa1fe43c1887c9db321d48284e3582fa10e2701c585044e47e26d1cdd1063525ae049806d0b0216142c1850918ba25ba0aad39702aa38d2436c84f035a16d20aac86d160e055476c85ed15c63d0c50a8ce71af2332c233896a9af30f944efc61f105925ae7a18a1f113a055476c85d715d625ac585886d160e380c5818a1319f632fc6d181170d222a3c0518a4b1e3635e44488c11116623cc9d293a103b2213457d82f1087a0e044ef8ad69e87380c9c04d7987c62a3c0518a151426339c65f8cfb105622cc3bc8775081a2bdc57f884d1af21ec457d4f1b82aa3b642f68ae30bae2bac4b58b0b1c062c0c6d1886d160e045c34880a31496228447789951c420764777838115ae012478d8afb13bf1ca44ef4f1b8932201c50d8a131b4e32fc96984cc9ddf0f8c4058a27143e0b2444e843e88cf187423385969db325ac5858e031606046c7a4459d88b61672701c96b161605542c980b3015e02b40478093058217bc35b8eef072e052c0748e03080a102c56f8ed906ce1a3c304858d078e080c4b74da392d62c2c2078e031606368c6d94e03815e05542f780ad0b2625ac58582c101661adc3298eef072e052407e884f147233b47018e249ddf0e44776c0af015a01a40a58149018603ea701c0af058202cc0aa85ef1c061ada6d1c96b161619847a4496b90e63bb40aa91cf0bde2c0c2f68ae312d6368c57d871d15ee3a1e2358f189b4725ac7768155239e17b457185ef160621b45838da31d0d3bb64368b07016602bc3088f1b0d753a1e05880b30ff61dac6fb8af70f021cd43758aff15ae3a1c50a8ec787022032743cccb19ce42a42cc8831019e0cdc1e48f429b4705548e785ed15c63d2424c85ef160602cc05780ad0f463bbc79887010ca627844f38c3b0d76332c49a8a1b0c2216dc406859901fa0dc4067814092d73d240aa91cf0bde2c0c2f68ae310da2c1c05980b1015e1ffc3fe876b0f461efc3dc8eef15f62bfc24c8f310e02194c4f089e718761aec6658ce7116a42a449a8a1b0c22165c3aa87530b6e20342cc883108ce11740fc83a50a8213d405b837712d6239252dc0b301621efc763415595a6368c9cc8a5b16160554048808f01263a1a702c71f1035368e50a8ce714b62c2c0aa886d160e02cc0578da30d761844431841b26f9368e7028a5b82aa473c7a48ad30b5e21b45838593151e02cc05880af0146292c52d86bb0ca6368c427884b0f460bf43fd87fd0ed649f458185f927021c9c77687410e6628545098afb15ae2bdc69a8ce71296242c67d8e7f23163b4441493a90b6a082c8f3808d01fe239293ecf4915a617ac398873f0e4a2b8c57b8ad715f63d1e9a984991b3226026d1cf490b5e211c049808f016602bc0aa8a5b0d76) (q (ReplayFast.packedGroup 6 0x24c8bf8807142a339c50745fb87c248a428bca2b105510d666585968523092c1b3428796060a1c57d811b161632243938ae3016202cc3df87fb0ed61ca456b8a3315fe1b0c7638a151a6a385464c8ae6850f1bec08d8b0b14662bfc36186d50522091456980b3015a201c50a8d350bf62b8c41e876b0dbe1b8422d828709ce13bc21a874115ae3b4456d810d0a2d17ee08d8b0b1466201c50a8d3515fe1b0c36a8291107a1dac71c424595de17ec5838cb5048a30c45168d938e1a20a265ac11b1de22c2a2fdc11b16161b541488aef048a30c450d89dd113a05545798807160620f442083c90bf6075c21c840510c232d43ec8d5b8716206a65acaef02362c2c0aa8af3048a30c450d88071606277444e81d70daa0a4442085fb079210e420289430122023c0358069012645fc1fd8d5b042632d456b4d5b8696037472d8ae6996b4d3c577c2451862286c08d8b0b100e21bc5814a0f8e1a49c24aac439087e0bbc18d42459dee1b544aa829102aa2bcc573811b161625541228afb0d82283c5818383101a28746958a1b187628cc57f8e69016602b465a8ae315de31a436f828708b6119427784e70e82123c56b87071422082c1328e511b252bbe08d8aef161532d6573811b161625541228afb0d823854577c76b1cc1283e08d8b0b1466283c9b3876b15de3c0a4aacae7048a2bec360811b16162c1c4aa886f1de2296c577c73d1c39296e08d8b0b0daa02cc05887fd0f7237524aacae702aa2bcc30a80a314962c0c4038a15143a332c4e689550ef21ddc4b78c11132e30bc989496f870625ae06d8e0092ab0554579824515f6201c50e89cd142a339c66586150d82028c525937318d21b7c419846d0596166406d8c11132e4c4a386c1551d062bca2fdc86906e2206c1bf873f15ad10d60498457097d091608b824515c625ac21a85fb0e1a296c4aa896e94b7091457185fb0e1e3b9a4b7c155016602b438d84e70bee09642c5858912dd255636a806d26b51c363868ee68bf710d44b5824515c6046c58581170daa1efc4aa44359d0a0914571896b02362c2c52d87c9086a033c2fd8adb0daa3b9c12c838b1525296e1228ae30bf62b6c742872b0e2a1b5412c92850716031c54945fb82362c2c2fd8905160517ee08d8b0b0bf61f244b5824515c6045c36a88050e4e25560aa80b3015a01b43898d5b095617dc24584ee8bf725ac57380dd048a2b8c08d8b0b0daa2bfc21a8b0312aa2b5c3978e3a886b1b5405980ad00da3b043958aeb086a17ec277495586f209144aa8ae292d709145718ee704b22bba4aaccb504261b0c08d8b0b016602c4370876b0f7e1c9c3fc424582362c2c3df824500662b5a122c95502362c2c4828b030706203c50e8d2b143633d450a8ce71996055457981d710d62c1c3df8245008e4d54094812b04e602dc1098a5b15ce38dc67b8ecd15be25ac57f4e3782aa2bcc0518a4b0c32186c44888c701c9296e0aa8af30c2a30ba4aac11b1616241458187bf016602c43fe872915ae0e144aa871b196a296a64cc11b1616055404780930afe1604344885e94b702c4059811b16161efc3fd876b02aa096452d8e1515ce15fc2c085850b063fd442f4a5b816202cc08d8b0b0f7e1fec3b5890516061b0c4068aff142a28cc0178ce7160e106c770882a92ab011c1c2848f193211ac71b490590de296a326c6c703da1b82122c11b16161efc1228b0304721c9438a42459dfa2b8c122804702362c2c1c1815515e608e436a86fb0c9a075c4078a1d143e34ac44e812901fa0dbc202841b08722b7c1e483d1160e13164358840848b024c048808f15ae3d248bf811b16160e0c77e8ae302aa2bcc11c86fb151e292c0eb880f142a287450f8d351a7a34ac4e6889d211e0dbc07e81250252391c0688f3705f209144828903068243144928955098a06c420a83cb1c5210fc483831a898b055457980a314961a848ce84c5115608543714f3782362c2c847815515e6075c08b808f00d2469421c8adf07920f0479b816d0b0e0452847c15515e6101420d91a515bd3d261c1815515e608e466c838701fa0d9c202880b03ae287450f8d2b113a049421c80cf1e8f0f241aa4efd84723b9e08d8b0b1b8f1efc6e34edb8f623b2642682f924f93ad66fc882c9d571ddc6094d7d818e03da442ca150d8234d436f475d9dd221322fdc4ed089e122a08dcf490eba046c3d1815515e602cc05885fb15a63aac571888515ae3ad45738d7d15f61c9476487130ff22c1c247876b1df935f60aa8af30cae3d1a442ceab15c6046c3ae87a3016602c40568e85071e2bec36084990e7e22143fc828b040e1dac11c8d7d0dc13ad608d8eab15c6055457985fb15a6195c2d7875d0f462b5c1bf8edb15f61e9475a849915fe2c1c6cc895b23124e9276dc0930e4a423a755c5af02361d743d18eab1dce1cac2c292849d57055457985fb15a6075c32b875d02361e8c048808f01262b9c76d8eab071645fc44a8615160e3d3c75a8afb0e564e9a76dc7a302aa2bcc05980b11d0a1d0c57d8eb5160e1fe430a876b0d3a3b6c4144eab8bf616bc3ae811b0f461b549d7808f0e7a3aac00e801f022a4cc29d7c091011e024c395871504b24e8e8e78f4e8bf71d7408d87a3072217ec9d18afaa74b25ac56f53a382aa2bcc05980b10e4a3b243fc8713160e1dac2478efd15ce) (ReplayFast.packedGroup 6 0x24404780a322fe01a41bb8375160601b4569406982362bdc0348b0701623c5c58140b19016284c65f8069160e055457980b301620244047809314f61ffc3fc886b0f462c2c8fc884a815b236c4d2406980d21dac0568ae702362bdc379820715ae2b4c0aa8af30c2a024c048808f014645fc0368e1b160501b60368ae302362bdc644c39120b52b5e0498091011e028c8bf83e102aa2bcc1ba80dd0696333c9a4470d88b61be2056c06d15c6046c6988af681471c340518b03015a2b5a482c0fd1f2d02b6386837100da2b8c08d8af7016202b4116873b05191c36482811b15ee01b4571848314f61c3437b4905920a2c1c57380a31606202c50a8ccb14ae38da482c11b15ee01b457187331209295e08d8af700da1ccc57149058122023c0498f2901462c0c0aa85af00da2b8c05980ad012624141c485f714ae13bc2768b0b191248f2482cae71606202c50a8ccb02362bdc482811b15ee1bd473783568147046c57b806d15c63c841c5905b1c62028a71bc11b15ee055457980690c2a1dac9b585969c63006c1138f649c4b235448781291b1a09ca057c4530afe121a036c0af098201b477b8e249c4f074471e4e2588a6121a70fc82d0d3a0b3c99b817a9c3b0d0c1a5832901c5380e06883469bab1dd43b98c12815f02bc08d8af714f61bc257dc5dd15d70e5c40f4adf808e0dfc13b40af815e2c0c08d873115ed02be08d8af70e3a02ba386c11b1c062bda2fec41b06cd02be53d811b15ee1cd470f8aeb15f60244047809315ae375458580af22fe203450a8ce71a7a1bdc1038a190e1a2c1c4358e611cc617f48fe88628e1b31c456f879107921c3441640af82362bdc53d8091011e024c05786f69bab055457986571b27203c6c3d36514252b5e1c08ad69afb25f45204cb5821a0e241b54a7b82362bdc3b5879314f52a3e7b2938f00364cc253dc069160d292e30a8ee280d7405c4404069996a364c5158d211d7a01ac77b815515e62b9c30a8cb51b2628ac7a88a2f139a28c444e806902362bdc482c227014702440478093274501a64828ad715ce05545798a8f0146292c03483c91afa0d5c1cb8ad303ae28842cc85970d461a7421c83170632036c28a8c1114f535f661b8ae680d301a41a98359072e35f265ac15515e601ac77b8ae70c2a046c57b8091011e024c1b88cb510663d3c1e48353044e473a65aca2b1ea20dc408d8af70122023c0498599019e0d5c057c227274501ae77b8ae702aa2bcc30a80af015a0244047809322fe01ac1b88cb506e649c41ba8ad714562b4c7138e851ea233b477685f10b322bec57180cf09323c2265ac0930122023c8bf8377160501ae03580930122023c8bf8ef715ce055457986151ea232d2035c0930122023c8bf8ef715ce0554579861500d632d6515927080d7361c56f8cb51606024c048808f22fe3bdc573815515e618546768dd51c2e166456980cf272e2bac412815515e602bc056806b00d2473c1c8814101fa258c585841b08063e8c1b34dd581260244047917f1dee2b9c0aa8af30c2a385c2d78cb51c4e2c0a6c3ccb51606024c048808f22fe3bdc573815515e618541eb883114563d4449e832507ae0d1406b8c71040e438c0aa8af30c2a046c57b8a8f0146292c2cb845b0dea1cdc39c8ae315ae119c22e9142996b024c048808f22fe05545798ef715ce18544058ca3a4e6285264cc7390581241608d8af70e7202c4056890495ff196c6bb4adb898e1a4c02e4a5b81e628ce1c9835693b30e1c1a94905845a38c2382c3d710550b062f482878732207a122c731103d046e08d8b0b050e21bc08d8b0b050e241457d870514b61cf45718b0705820554579824526e62b9a122c287048a413c5694705850e046c5858ce115d628cc1228ad313b2342a160c28705821dac56d8cb50e092b6e143811b10de2c2a507c20104650a1e08d8b0b050e21ac507494f929e0faa507cb03141e0e0456b8ca319f1283e5818c99160e203c50a8ca30e1a0a1c56d876d15fe283c581880f142a361c67387e10fd21d8c36a806b105a33dc1e48adf056208cc1ac4d8799960914569815515e6033c0798ae70c2a1662651cce7199634d41228ad319322c1c50787290e820e4c57d8ae30d821c3441683c924a22b9c635846b040e167c067835a99332c1c048808f012645fc5078adb16060ddc1f08c9904262b5c3a08ae30dba203c50f889d1436369c50a8ce70eee1de4122815515e6028c525882d1f7a22bc608892b114625540248d8699332c0c4078a151a7a339c3bb8779048a055457980a314963f0c1a1834b105a22441948615118e038a56dcb03100e28546738091011e024c56d8bf522fd2b6e1438b03100e28546738da915be284c4858a0f0fc22b6a577c2b10ec52b6e08d8b0b048a2b4c20d838910ce0da432980fd021a3892507ca0f02362c2c05980b10ed61db49b887f8941f2c0c08d8b0b100e284c4858a1519ce091456980911b522b7c20d8a0f15ae17ec56d83890e1a0da41b38ecd106603f40868aff23ce2bac12e8ca30b6d283e1228ad30daa02c4056806b141e0e347a1828c941f339c1228ad307262bba143cb03050e2c1c5078dd515ae0e04407824515a60e2465a8c989bab32d41228ad30726201c64cca1519ce2bbe1228ad302aa2bcc4158829079218549288ae6941f2c1c65a8091011e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x515e1c38f849fbf096400b87d31fbd515600c8015002e0082a29c0b7020d4c5e2659317099d51461c38efca89f2de45c08e5516f951367b280f7289701d41194d2d870a011c4078d2d024d0d961c2804706c9512638a944784b6236aa22c72f0e313dde1918f76a887089c1ab54418fa61f5479b46b380aa051c0a086b30be550fe0a38141030e0794359885ea5cf1eb497351d1a562474283ac7a520e94b7696e880690773d6c43087c51e6d10b641d842c9aaf0fc46bf842d86aa03bc68044278cae1854216882d084e202c5098a1d197e2734215c42b1481109e32b84270862355c520442d8c2a195c5158a25145e348465f89cd10162904216869ca87b1fcc3f482e6a87708e465a508187c2257c5158a3925f610e45fa8dff05924afc0be9080a8731da45118ad2a86f1634a1ac58f1385351621b8d45068550ce1c8838f00a13f161f98fc4a8631d0c2f2942f871e207a97bc38725ed50b61c18b20a857490c1258042a85337b4a0e9424a84f0f241e58c3916cd509641f883d0c8644629d9c4212765508e11086f4a8431e9479585caa83f210441e941d8f324462a0dc71520c21c5aa0cc2270ded505e40083aca82b0ab400b54138d922fa2801c7d510c1169e36493e887f3169c1fb83f92005169e1ac940b0b4e33c442154118afe16045cb540f8fe21ae2a06c6530ab2212c38d87a51739502e07a8358a81323cc0ec5407908650161fa83f300f5500e420883d07ea33c2801c07b19e2400aa00c3f31ee14ffe43592d89577106c2fe886706de0e3455d53fda4f60d62320c8790c8127ae3618e550eda27aa9fdc381166128064268d1914014e36167938c858b0b2c16253f990124fde6608f149edf1d843b3830b0f76458a034c0691edd4bb603492eca5ef01a497b531580d24c52320c0690c814b6603492d8a61301a4984400f80d2003a88cc06922314446034911099e301a4678478d80d21e327e3c0691f8d363e0348d8ea1bf01a486f501b80d2406a7fec0691ff9401e03490069ff701a47fd401780d2005a00ac069002900660348018a01b01a48064f7180d23dc26bdc0691af53dd60348f749f0f01a47c34fc980d23f226f6c0691bd937860348de09a0301a46804c1d80d23072627c069189d31860348c6080a301a4028405380d2014a62ac06918a901ee034807a982f01a460b478f80d21e3a60cc069183129fe1e283bf037e29fa9fac21518d20b3c1a14f818e4e3e029f9c4af0e314fc603480a3002a006400b80450e314fbe3df8dc70e2612bc05846338f061d92317c0690c6618bc03d53ed8b0616141ab821f00814fae0c89250a7d30c941bb8be8a7071b0c9c153e7878e062c0b653e5871a42529f1c37524014f860349119107e0b8c1ac504980d200648244eaf80d219fc3408eaea7bf3904608832716054f764308e6f06dd4f6e034822d24561bd429892f6a61b01a498653d9833210029ebc2e505c60d6a898c69b126e44c29eac6151d994f4e034878f0ec5458e034801922c54f4603491190f263e22742c06906d61c5c74287149f97071c7e553cf892e158c266463980d218e431e807aa79b1d9c3b0830b05654f2e21193c980d2005c00a801913214f1e03487b91ff54f1618482b2a78701a431a863722323f1a96bc06925ae20f29e0c9e7126a4efe32b805ca77b154c22a8508a777007c28182b487571cbc1d553b982220dba9dbc22120014ed600e8114a7671f544334f43837a3d0a9d8c71d0e294ebe23584c6a74f05fc60853a58e421c529d1c16107894e5e1548762a6e30c0c3fc53678f4a2d4a741c7411d054d6e211842122fd4d1618a828aa62719d4975c7c510bd4b9665c927ca4e71d043ff5245847249f291ec6c317d148a63b585610fe9486e30a86571d5a28e451b8a3d1ea233b467389cd0b2e16642d98829105a299c236817f09421de48984e819d020a06034828100a148261cc8fd4a3fb152c8be51f985d62d0a8f3c2d30645473e1478754a2773c546cb8da8a22f11ac46150fd84b61c52855c94b146e2152772cee51d99429e17083bea12307e414e45bb8cc2213c0d685baa11f36a4804cd97202939363618e4c9ff3141428384b89feb11ac7f6c49911853e5e92b88289e932d941098b2a9e8703240b54f3780d200548884f298d821b7a790cb51176e4d2458f4f17a2be2e9a784c6591b913bf612783669def03741ba93449de306542014eed871e0f1c101825c9d8310847604ee78d063b863e7885e9d831f444304ebd80d2005c00c801514153a9627584ed0a52122a742c1c318a93a0e027828a9cdf0c3c051c0690145399e0348685201a005c00a8e5b808601041b74e5186f2445a002c331000938f61c08ea49c771d1c7f64e398ee2399a325c069031201ea323c64700ee192a133c02904cd297e0148a5e9c6f00f49224005908e00126e4c03b214d30fe1c18c3e9aa70dec9454beb94f242aa585c37325c92c1e1ba92ea96070dcc8484af78aba3fe2579c6c917d52b9e01e920895c71f2438d4445888a486a56bc2c322752b4e18390fc951708045454a7b89d615342774a5780d2005c00a80191385236e6e4811a86a303241a8415586ea490208dc069002a006400b8aa681672cf41298bcc816301a46a940a3802e4022049c6150123366c407408f97ba258c5d1406d84621bda034ca570126) (ReplayFast.packedGroup 6 0x104998550fa4fe543c39e858d0911543e22d858f0b1a12245058a0713fe26d4393880729ff310471d4e4da9fe543c4278a391a4220247264aab87fe53ec93f95192a3610941ff94fb2a3a2aaca8b860eaa370ffca7d84d5084a0ffca8e845b1556546aa8ec58d0b1e0262a8dd4e30c1e006400a80b11d7a21743358a0d242e27fc4da871b0c2a37d471d4aab80320054555848aaa3349fca89551790b620f2a72c0c529c954565168da8aa2716342c78096aa232f245ca8b8317ba2f447f89373177d543e7f78bdcaa1b1374294848caa1701dc03c840089ab13542278488aa0b0f845a754e787c2289aa51d079238d49fe2c0927f003e528ca8286ed2a16005c0b381c70c1e267428094e6aa170c34a84c2ab0409541e20e841f002d5416a51927f07fe54140e39502a97b2f74a5e94fcaa0b183c0b39503882e005aa7ecec71681528e93f94fd0e66528aa7cc31106121d8aa51d27f29fa135400f845b09160ffca7d807729f2006c00b816b0622183c3b094f70b0e3ffc346873d1cf2081c20294b92a024e24a5155019aea2f6aa51d4a3179153fe4e98c31197e286c427880917b553f600f8489090e1bb429194f9a9f253ee0e381bf0c1d53e600b80b106120812a7bc4230842005aa72c18902d549fe2c0927e8ba32e945e885d1170525161928944a4ff007ca72927f09f2539aa7ac1470292063c07d54f38d921c0a8d2cbb716ce2d448d28b1ea9d32e3c3648b8ca4ff49fc04f809d29d21092a78cb8f28422e32a77c05d173d53b65ee8bd528422f3aa75c80717a553a6a72927f013a007c00d94e302d601dca73c733090d539693f809f013a007c00d848b07fe01dc0b594e3084952b6a568b8aa9c719fc307527f8b0249faa70c9d713c65374a6fd4b929b153765e18b9b17822de4a6dc49915e553663718e3b16a6084c59d4e4d97a62f147268bd89aeb2f4c5e28bcd17b234546ba8e3aa99b2f6c5ee8807297b31047f754a3a9725374a50938922af455c5e954a197861e945e0540790e61ad293fc01f24fe1cf43988488a4ff007c00d840529421ccc37687350e3a121c03b80790a4614a499294cd280e194c33c86690aba528c6bf8843107a03ec1e483b7040a08e41b1835d0d6649fc67f94d5232650845e9527f97b62efc593901924fd528e04f94caa91b2f6c5ee8b95296a2efaa03d4a1299a007c39984870a464c9429480770e3a1cd4376801b080a116ca0385870c1e528c1de83b90f461f8410294c50472523435d81cb29a2213451c89e31a4252f4a6ac807179953465ed8bdd16b240641f092f4a91b08e4a4694db187652f4a64548d97b62f74a468b94a99b1ccc33f87c50b0e528aa50c09f003e116c24583ff091201e429493250e4e1d04a6c94a10cd21574a6682371afe532aa66c55d013e533432994b9080a0edc1028239299635fca638cff100e2f4ca108bcca98f53445ac54a1803e0ffca6c845b091601dc29484890e4e1d042c393252972137c20294070c1e52841de83b90f461f8435a94c7040e5354a6ec84d1472275c69086e3100e2f12a63d4b900361014a6282050472531ca6d8c3b0e065326a648bcea9b728ec42654c7a98e2f72a6cc67f0f8a5282a6bd389178d53565ed94d3a7122f22a68cbdb16822f24a67c2132711533642194cb864621f43fd54c9976e2f345c684271739531e5ed8b4117923fc46a98b58a98b0d4c1ac838901ed530e1ca8352a9832f745d18657177952bea578b9aa97f2edc32b8b9ca97b172c3848b7d09322e7aa5dc5b501fa0daaa5cc9e517861b245e054b7977e4d2c5ca54b58c2a3c62a59cba10cae2eeaa58c24b040952be32b8bb4a95b18545da54ab86a60d641c980f6a9531b0c9c454a7913a2772a03d4a509f2501aa52c60f0772210aa51c6ed003e121c29185290c1e157c1de84bd0e1e0812a50c5810916122429484d50abd527e1fa807aa93b136ca4dc529090d52661b8836aa92f01ec2808ffaa92b1d8c3c28fc927474c349d15493838606f41e354918932131c64d8802a91f084c1b98272a903520493e52e5a5ca3b1aa46cb59177e092c5a0837b0125522e3998d30839f073c34e81af0251522611e94878f521c0aa2fc01728bd1afe294852f0d7d5216235843487ef0fdc3cd883ea9071fec3fa82ff05a61cd41915481997220326e5c57b1b9551fe39a93daa8fb0cb4498495792ae1052a22c7230e2951062589444a01b1a14806529190d650a2806c68301453f7e2358f529ccf163c04a485983820f1c7e582d70569171e341885910b6215c733825b06de4a442e38ffe90b3216434186851fbe044400a842127b93f7e42c86830d0a3f7c430842102353f7e42c867b0d0a1f548068fdf131921662c58f3310b2219ca208f830b12010c1b748598842108c42c8fdf0236162404c4d29821a175c2e48d2910be108c62a4a638f8e298aa3dc92b12a951e60eb83e112a951de1068c0ca8eb10842118018a7e71cbc9f954738cea4aca9f9c7d327e551c6211946f82160db2a20c11328814a46948836f27725104a328040a523108c948546d87c210e2a35c38d00aa050aa34c4b71eea105c20c811aa8cf39bc38b5465896a1c6aa31c3030ff5518641e941d23e5517e00a8019140944a60e99128a8bb1ff43fa82df0645516e47f88aaa8b3141c9e651cfa39e0efa99dd33b1461)) (q (ReplayFast.packedGroup 6 0x544aaedc0dd1b6d57668228af0abaf2e6430a8b84aaaf19fcaab8a0aabab516c10b55d39b6e060478c4aa782363ffc55355d181860102ae7c615176d57363b0830b0ecd572e1248204ab932e4c5ab8e2f1649571e10e8204ab8b1f441518762ab43059404a5523ab42093c1b3836f071a548aae1c22906a556e62ab899cab3b542c1ac4ac3958656e4ace95c18b0241441ff8abeab732b0c22d85810b1e3764245848907fe01e439387410ec21d9c55f93cd0f721eec10094152b7219b4ad555b9ab7201dca8594c4ab7f0f5c1d955bda82a1d8aaddc1bd02ca0dbc1018094ab730bac5b58b652a5a2d9c80c8809188232c2adbd4e506b156d600a911106dd56be5ad95ad96be01745b354d7974639365e7805d17012b0e555845b29ae16042c3858f1bb2122c244950d07fe01dc28684df0e4e1d04a5c8ac3107a210c43c83c91ed6393430786532b5a56bcad9c2392b630dbc1b3838924b956b65848acd17922dbc5ed8bbf17a22d045ca8ba529fa534c78c8a151426252c30b890b065a56b41334e4d82d63d0c0ce809503d60dbc1b4823906e20e2472695afab5e2f4c5dd8bcd1742195ca1055af900e286c5098c3b197e53c42e58b3916ce52fc85a54f1973e2ee4a8a8a409c9b2c245448bc917b62efc5e88b95174a2c9ca408f671b6e308406982fd1c6d2b0e03c80772b5e194ca668ac30cda19a47268e0b86d20d9c02082551e6d2b0e32994b9158639f4726836906ce08e46f794f1019e36dc5e28bd317b21db470555af8c1e05ac04e809b036a1f5c35b94caab5b127c2d954bda97a2f6aad0c0152222028c1b74e4dab420dc47268809142a284c69a8cbf10965284a8a87a51c762f3aad5c4df09ba1ad2ad4cb6516d254b436186e2ab4f102c5b255a588162db2ad1c7a51e2956865b5840b2a0154562058b68a9af2aac22d85810b0e4cd46ec84890cd6398439387412ad2544ca5c919904aa0dc41b7951524ba2f1c5ec8b3f0712535aacfc21316ad56763188dd8aad319fc3409568ab3719ac43986b52b33189c6ec5595803608caa75c9d71a4238eca7554d796ae084ca6b5515ab2a5454acbcbc5171652b478c559597a62e3c0498bb8aa2b1db471d8c31143654544038b6aab27084ca545591aad620b47668f62ab1f19a42af52f9882e4be2ac6c41d0cfe0062ac5c2a90ecd5616ac28806ab132e7c32b8bb8a1ff43fc5cd55879a2a52fa7ebc67f0f9e3f5aac2ca13197e3c64ab6558383863cdaac0cc1d07e6437aabfc88116bd55f62ff885d0ec155ee6ff8b54aaf318b403d5557812e555a555c58d155555b65c7956d172955de5c88b6b17a62f345aa85970d920c948f15575864a4ad2ab9cf19172555b668a8b8caa7b065cab64aab8b0254f455595718e66377aab7cf1916b955b60cc8358aad733dc5b254638622518aab4cebd1d5e006400b801513fe26d43b68dc1159554f62c0953caac71db4a8a8c311c7554f6a9e8aaaaac3027c212555f97163c645e2555993b630c466b8a1b100e165c5c8553d8b1a376293fcb931e322f62555c5812ac249fc20295632a7a163c555873708f25562555d53d038e2aacab094f92ac649fc20295510ec2157400c87312abd54f655595612a7a0ef4ab3c7332aa155969868358aac31604ab05563883654f2ab0d53d155649fc20283ff29f6163c1de95610ec221742ae80190ca6122439e955aaac30c445f38096877b183c1de8766aabf0054aac553d8b0254f20d3c1a71825555e00a90490032283433594b5242d54f6555953d24fe163439994a5aaa25294243553da4fe2aac2c083ff29f6470ca8e83ff0032122ca52c0792799470e1888760955749fc55591c32a7a20f442183f307ea01ec291848108fa5294329885b2aad54f62c0953caab328143299558aa7b2aac398953caabb3ae468a553da4fe2aaca9e91c2aab7281c6d98a04aab3213c6d88a06aa7b1bb420d953d0ca6163439995578b0e163c38e9555940a00844ff89f520ea270aa9ed53d080a116c2c7952f0c1e1634a89951d0772282c5028043140e28344ac896d006a0104403836b1b6e34841b880cf21020d648bf51a196fa2cec5e58b9f23422c82aa9cd1516ce0c941eb91450e0955462918451090d470ea9e927f2386544c212554f96d62d5419283aeaa9b41f459251a189324682aa5d38f06d555265ed8bd316fe2e845e695479a2a1264aa2ceb915e545468a88a50a38716045558731238619ac42d883d24fe116caa0554386ee24a2aa0c58d0b1e54fe5058a0d141252d4503553d813a2674a7d553baa6a54e44048a15142634844a38cbf109a4d9c89b8a5d15422b748408b6ca26f0c9489b553996d62f4c5e68b55064a54de364902b1a2954d65b78bd717a22d642d38bdaaa670ddca09553185d62dba852c325214932a66548a5ca3872aac376927f084616342c78043007e0104a97836b0c1e53940b580770316061c24391c306b2137c39d814307352aae2c08aaaaa5f26742288098aa5b3d245a1552b93ae278c36f94dca6cf4d9c5a855298eda289aa93c38f1039528ea519014aa4b113c25c55238192045273ec2eb16d22d945b68b6b16562d0c3b68e7caa332f543d28bceaa1f0e4c1aa4aab95560ffca8794a5107a216c93f88790b1a5462a90cb7d2a3f53bc5e5551b97922f5c36194c6aa33161c2c78ac2aa2f) (ReplayFast.packedGroup 6 0x3d921ddcaab025a137c24486ed077532e65ec8bdd179e2e8c5ea8b81100e1b2465c46a78cd21a9c97243bb8b0e17e47398389025e0da2096c12d09121cf41dd54b58c2a2e3a1ddc12d09121c9c09681652a1a1224555952f2a821d04a5a85870775577671d889b1ca953ae5ec8b3f179e1e94b1b54cd978a2cdca509636877735fc22d858f091654fc03c80772c7e35fc99295dd10fa116cacb858f25ca0eeca6252e5802e542480083010ff50eee1e49325299a027ca6587a30aba183c1dd8205047253ac5ec8b3f25ca2f3aa75d4eb2c8228e45dc8881173d577604e809b0fae532aa5acaab02ca116c6bf858f2a825774a5a5559ab2e1b8c9c4955917222f6430a8bbaac8353ac5158e54ab2f565c5e35541825a122c03c816509122aac3a095412c7f08cc9c08201077e0d341b3563d97a63b1c59d554182ca2aaca97812d0916543403b84d50b1e5314aa08e5aabfb3b6c60955418b0e5504b1d860f0d6a0eec3f082052b1e57f2b1dc1670cda183ab1ccbc51b6e2e2a096c731025956c6a8982b4825b1bb4867812caa8318241e382032b615426a848016825b1bb40b28aab2a5e35fc22d8733090e1434b1a812d2c72161c198839d291a5814afb94bf100e550450a8a1b142607ac66588b51b4e30ec65f94e5228e172c5798d150f4a1b2411c803b0a8a06c42068931040a2fbc147896511d61d6c00484f4ac734c94aa0412d82ca2aaca978d7f0b1e1bb4399848700ee58d429480790e6a161cb1c812d0ca619a433695552bff005c1558255040904b62c384bd0c1e1adc35a816703c61f84ac78e73025a57fab1cc58f292e2afcae693250f461eec35a95f122c6412450286532c6f0e0469c56358e66121c29494072bba05942c78aab08b652d6aa093350cfe182462494b4a80f19aca0356338f72525ab18c6ed09024c341e08161298954be29183ff261a1bb41df83c12aca05a432582a9054a54bab17c963173958b6afa8114958f027c563562b84b60d9ab14c84b14723d442cd562397822ce45238b5082cb16040b296232c4f1cf424456259ea6585ab11c73102c9573e9528b8caae3575c5d152a5ab9e2f3a561c35906a60e5c07b465190e24a920b2cac302ca19443189570ac43169c5c7561f97762dfc5ed8ba12bee2904b0ec97d00b940268048cf6ac372dacb08ccf71b2e3c5265ecb7717322edc5dc8b35169a1b2465e465182ca2b0cb0885810ca158665e78ba31702341c5ea5617905a0f446ff8b42aae70f441f08b428ca314bc30886ed08b61944ab98bd91722165c7a88a2b2a7a55eaab9c611100e55cc50a8ccb19ce37fca9e95deac23059456186272ae152967a98cf69c17042c79b416595861c7470594a515861ccc0b28bdb2bf7161cafd41659c16529456181650b021ccc22d9617277f161c4038a13197e242ca7896112c322d6c5b393bf16bd586620595872029585e5e88b83177e58562c38adb972a201c509890b1436369c5d28f1909322b6a0b2ce7902c94d6604686cd26b1584e6e4870682cb161c0b25611976e568c5b1560f835a2fba0b2c58102c932f61bd8499197932e63d28cb91a0958362058b5a89bb05f421f41659c162b0c38e873302ca529422d9551090e01dc26e948d2c0a194cb05c60f0b1e05aab02d60529aa201c5e9960796fe41d45d05605942a284c6658cbf109653943d28bcf171a4d2c5db54e597aa2ee49a58b8e89bb2b0c39984872aa2382c38e873502ca5294376845b29ca5674aa895fb203220245098cbf09ba194c69c9603909e5814a8a559d96de2f6c5eb8bd116822d64192837b28255396ace80cf29ca183c32996072c0558260518f3706d9581e329950b2bf60d4c40383710712286c5098d391b4e32fc8d0884f2c0b1e94afc560397a22e545c18ba50b364d944cd5601900e32b486844dd8c1e163c26e55ff8b1e578a064c0c9008157f612a80a282cb52947058ac30dda1ccc38e87350b020592afdcb6b08165522a9dcbdb17ae2f4440386c9143630ec2e84165813a26742c384870a520592359cb6d16c618545ae4165813601e415b8077013a1f5cafa950b299619b4af8860f029a05940da8095298a1adc10280fb2a6a17e411c86b306e254eca8a95f90b9630ec50d880708162daaafcc40b16cd57d60e295f4abef52cc5ed55f5837a183aa52c581294957cea418762aaff3c54abf8b62abdf1f843f186baa94b2b0c3998aab2aa252943b0876704061eeca0a95bbab7657bc1b755f18cda183c0da86baabdf071430755ed96c6195c5af55eb86ee2d62af4d3c9202a517aaf3c3b3075a06a40a855e5976e34145bb4e0b9cc2382aaf1c36f0146555c02155e197122d347178b1a9c175774705429d87660ebc17a829cabbf2d1c9a58b4cabbb1a0455593349c17160470555b5994e29626c3cd87100d4ce69ef8bee9c172b0c3768aab1c1619ac2c788672bba137430785571cde56d226ec16b00ee061c24384df09ba1ada705cac31556116c2c78e0b267252d43e895bd2a2552d68248017242e3af4a5a8a0c9c17161c2c78e0b2669555e12a836e9c171bb422d87330e3a1cd424380770cfe194caab950b1c1555de5c68b8500ba2dc2705c017298a382c12a836f06e203f4abb8bd9179e2e8c7bf8b80aaef577c5dd8b910c2a55daaefd1931426242c2da8b99170a24a45a455dda002))) (q (q (ReplayFast.packedGroup 6 0x286c6d38a1519ce332caa08405109a55b468c884f2c862f3c59c8b7b17962e746bc83810f5a19842339648ac87213c68c884d1a2a1ec457e8ac114fa2f545be8b9f167635e424c86610702474445996431c41579637b858d044e281aaa0c7350e66201c50f889d142632fc50d8c3b1b4e33d450a8ce71996592c11c95e5109a55b468c884f2a822f3c59c8b7b17962e746bc83810f5a19842338beb058a0c6413755418b961ec457e8ac114fa2f545be8b9f167635e424c866107024b748e888b301fa38841b482c507125502af2d5e5179e2ce45bd8bcb171a2e741c08d79081e103467d846717d60f8c3ba8a26ac970d9c1b783890bf204540db940eac932facb21c3e3271a289aa68cdb11a2904c66ea840502613756aa48df92032464c50a8a1b1426287c6908ccb187632fc485889d2c8e55b45848a89159a2f445eb8b412a762e0c5ee8ba516b253446bc86c9192208f45fa846700ba0694459938d1c4104c6098964915022b145808bcd17222dfc5ec8bd316aa55245d0840f081a590c24c8a2b1ada35e46ea8bf4826354ec11c8130ac93464c5098cbf143630ec50a8ce71a424064b238131047257945e78bcb171a2d445ce8bf50eea1dcc6bc840f081a33ec5f555e58b962e7c5ff88492bc904c61b3836f073604dc098940eac8f21349b396451a2a2be455e8a7921022f3ab22cafd158229f48408bd4ac0b0b8420153c18d221ccc39a93c115922c145e78bd5167e2f645ee8b810d9253ac1c088091436284c65c8c3b197e16bc57994891a2a125c207888ca78304b439a87330c5218b403d8587278208bc37b53c18c225814b218a2b147220b4b0393c12c4d590e690964323262f3424c8b7ea78310149e0564393c634848c994df17b54f069e08dff16b14f069e0884ca9bf2f345798bd2a6ff3c645c64e9f979a2cf45e28e9f16a904b6096852f0b024dfc2c6848a89bf49fca6f84df2c830f845aa54dfa326285469a8ce729be37fc5a75499a9320972b1fc2d7107d58de88c94c4ac6b2e44a528b6aac6320b493f561bac362f6ab13c605245d4dfe2c0812d0a5e1ccc9bf56079bfe2d4ab02cba1203245d65d091751691580e5e98f19171d5796a79870909322df2ac7c5732b1d577e3648706ab83362c2cb55bba0122d8aa4cc307293131161f98c44ab6f37e4b0b412d8b1a04b2a95d4b92a55567e334866d0031566eab886152bc952d6a5a8bb8ab27564c5658b52ab272b2c8648b3aaad32df459d8b53171e008c59055598cfe34ec00c4c0f981e56daaa0cb7d16760d94590540fa81e1adaa9fcbd32c0e2f32a97c51f1055547e65f890b29fe2e0c5d2805d17a11a9e5b78bdd07a21a9aa86cbbb2a13185480454ffac06212aa72cb4704262cbaa67c3410481527640394ff17fd526618082e6a81b096c18953c1a6ce1e941f08bce97ff2df45ff951ea4ab153c2ae87faa26713544258bd316fe2f345d08a390d9244464f18d049cb74f046824d3b90de3d6a624cb0714192aae8c98a151a6a52e426a94cd26ce1b8c10989cf96721e9459d46a797922f5caee8bdc8a53092cae344df97a62f64aee8bc489ab406469c448982ce0f1a0b2d4a915961db437641438ab2157438d4133aa12095c00b412d825a1604b138731025b163c2c08165025a2aac22d813309161224a8683ff09aa01e40a184df107a210c1e48e612b821d0432087e1046e14a43538167078e080cadd46a78b0e1a9ca5c94c7167a2f145aa8bcd17a657dc10983730f4a4b5489946a78b0e201c50995ff0abe18241e382031a9e5032294ca0713a226d44d7959313fd137e2c081330912137c1ff950d0b1e0594555845b0a521a9c9928761157e281c02180412a7e28143d186b5293234ea353caab02ca04cc0a18581091601e409684890e8208dc26f807709aa0ffca86845b29721a9c88894b92b2e556437694df13a6276c4988cd729ca577c19a95dc8ddb567c59f46a78b0212243a0858f08b6281c4e889b5299e26ba294c5810912137c245807900ee54342c7845b2b364cd4b19953f0c123124ab441438b0204cc393848882671c742c78aab1cb6059409686ed0286137c2c0949d2aa2161c2f98641097a58ec243807900ee2aac35385870b0217ccb1d85f908063e8ca84958f0fc21aec099836e82871c74376858f15561ccc0a189cf1cb605942c09551090e14a403c80770b0e12f40968aab2223100cb1d83c11f461824a8486b50fc2563a83ac8b50ea9273e0a1858f0b02116ca9f85870b0204b40a187332aa2059422d93250e6a273ca4694c92c0a57dc4038a151426332c65f94e50f4a32f44408b852ae23c624e7c1430b0258d20a1c1650c821604096858f0e66121c03b80fb08b641d4503803f141a274402080951b6e03740f28143139d41d62c3858102ca20f4096858f0e66121c03b80fb0a5255443768aab264a398439a87e100aa54bc329860924aa0f1c15582032a82050c07e95f522225034509919329aa2dfc5d08bdb20ea2f4aa06c653197e242c2da8b9f281a2e92aa0c39b06cd54be2c384bd0c1e157c0b395fea5cb18347cdc2b1078d377e9868f9b2ac904b62c0812c8777087c519412d82ca2aac096852f1bb2377c98683c102d258c2096caab025a137c24485870dda0eec2f985f5102e0d5c0978cfc877704b426f84890dda163c1dd88170bde) (ReplayFast.packedGroup 6 0x2cea967c3d7064a102c849837b1a2a21344278d19194e0f5457e8ac1259d387e50d8c3b16b62d9c5b487a51a0e37562c38b5e98fb31f45e54cbd979e2f645b68bd5167e2d5c205837b18f2345263ec40b2aa51d7e2c7858d078a0f0415884052ab51bae307875f078905ee09886eb0f021cd439987970f2a35ec0b08c7d0ca632f4986956503660f047e583c501ea0aac20280170b0e19a4aa48e1f02f62ffa65ec65302c2161c65e83c1080a16046ea4cbd8ed60f242c0964717b62f74af58a2682f705ec5c14c7d82c21fac3f4876b0b0232f498695652a7a0f040c784050d76161caa48cb9100e37e45098829197e31f4ab695b18c2a2efa65ec581197a10142c38dd4997b05843f587e90b0e0f0403481910b021aec65e52f9970215b65b8861516ed0c4e098841b025a1bdc2b68227045e0c4c97c930d069a58143f885350c1a56c2b02c1312c0a56c6ad883c6ac0b059ca8e8f5b2c114be6ad883be8adb04b437b83130e6a04c450c965d046215b450c841b2c0a0f1a2b6c12d0ada0f143f8816100f6183429a51338cfe4baa189c131025a1bdc8998313045e089cad8965e8c5f2e0424c8ba2862721cc39a8a19062618bc7f1860507890c4e39a8a19062544ce09686f70262592c117822725f24c3429591332cbf106c30283c6ac971cd40988a192c965974118862f1fc615b61e283bf02c21074a83807b06461f142b687faacbb1cd450c83130261592e39a8a192a7e0c4e1708790826304b409883130dee596cac095898e6a1f8450c8762ab03560441e55038832540aaa0c04106d51fce202884c862704c439a812d0dee596c50c95412c9608940ff8c1d107a210c3f887e10fe60fd403d853509f25624189564b82621cd409686f72cb6286411882e1270a163450255898832105ca2f5541826219043999541179a2f4c5bf87a50b0e52ccb258ba0aa831cd409681310dee596c50c86412a8208940ff8c1d107a210c3f887e10fe60fd403d853509f20c4c20285872326284c63eccbf18fa52fc68a958886270f1c1898167002d550639a8131025a1bdcb2d8a1904620b849c29540acb735fc1178c1caa8304b409886f70c821ccc39a823105c2210c30886312326285450d8a13143a332c61d8cbf139a16344ff89f5138625b44ac89af141227445068af30b96345420790232a81596611882e114320efab2bc58f14095956a7c81c72af1594e2c78a069a9b3534426560582c25812b28c3c9239d48ce91983c6ac9f54fc27150a7825a1bda271c6bb09c61ae2098c12d0e6a04c485394d5252e517cb2994d5252e593ca2f50a782624a5ca6a8735025a429cabc96512ca71bdc1138e66aca3535494b95792c9f1bdc0b38a192c9e08c420c8f9aac9f0b841e25579802a4122853c1310e661cd409690a70dee08bc11385872af2399e2c68e66aaf34a5c12e94d514ae006479b801528aa25b44d789f5006a12644038a151436284c6658da7197e242c8ef858100ba16ecabc8a0d0cae1e8c3d891d1242e1d84a4b88932a7e18341f7899925a61334023924703c203bc0cd50a782624a5ca6a8735025a429ab26c4050f46330a853c807214e1bdab24c7a3218155e67228cc2a14f28643b187a3198610142448a19002e429a94bc7bd252d54fe3149578a14f429c11854d58a0a1eec3b04131a9aa1ccc5c18bdb17a204c432985871b0e2e920bdcbdb17a2194c4038a13121605ec02e8ba482f72f445a086c9172a2f6c4038a1b1876522450e89cd142a339c5ee8acd15122c243298667177e185441688290d3a1dd40e8817aa9ab04c432987330e6a161cb24953f0b020cc43298e1f0cd219b4a778af9157a2f3c59c8b7b17962e345ce94d514ae285450d8a13143a0ba467d8ccb19ce33d465f890b1a56119c425884f0b6a06b497388c12c9a045cb27861f17d616463ba8590ac9f1664416817f016e0382b26cabd15f22e742da81ad116e0d0458f8385008e091c894831917d559262c381310e665922b25cf2b1a0d592632985812c8d53be4038a13197e242c42587a529de2df2b23d53f100e28545098ccb19ce32fc48596471096213ca908bcf16f62e345a88b9d05fa1eac2da8467035a592430f8beb227b0f9c89e56498b3220b406f83e717d5591e65f890b10961e94a904e1f900e28545098a1d1a42339c65f89cd1096213c70f82fd0f561e945e78b7b171a2edc7a292a51cda42ec34e877503a22faab21c775180d387e427884b05fa57645608a7d17aa2df45c78bb90c2a387c73641318b0204c2aaac7b11165550689384931b9153261048327047607f2098c1310e661cd41ce8587197a0cc4a648a89159a2f445ca8bd717b62d04a9d8b83174a52343648381047612645f4845d25ba02fc47654c98e6a1ccc0988587197a04b42c786f70b1a089caaa93c18042195c50452f98c0a06ca8bad53d298944ce7b99482997b32e465e8b9517b62efcaa18b58997b375465c94c9197a2f4cafb87a5226532f6a6490192326284c65f9175197a21243d28bfe997b220465e5175aae245d2197d0192326284c6908cbf2c8d06ce97c83c082634f042c786910e661cd41ce812d0b0e04c419895e5100e285450d8a131876242caa08bd117ae2d04a9d8b83174a1b24648823b00ba42a478680bf065e06bc0d955418e6a1ccc09695e5100e287c44e8a13197e)) (q (ReplayFast.packedGroup 6 0x3ed4427840f20b242c606f83df06953ed63d58809143e22745098cbf142a332c69a8a79157a2be44248fb5255e41627dad3370cba10e45db83c90c56392a2e0c809142632fc50a8d3d199634e442681b1081a170432094be836b06d4555c18703c5170632985af0b82196c5db862b10f215ec2e986b48b8329e455e8af9111a2fac06a832721c1135609885812326286c61d85cb142632fc68a82f90f4a1354579854519ea285445a8d3d1a6a4064a5c8aab1a66170456c8b29168e2b9c881840b1cd224644b2894b11d723ac00484f50ea61d6c3b882f28b830be40d88545007638e42e08ad5165e22cc0468e691c42242406f806f0481170671c82f90a8a474c2058d5304261702555d4b90b0e2aaa73ec809142632fc50d8c3b1a721c044268ae7088625cc2374e3f8f5e42c2555c7a514ea2bd459b8b4f17360dec4038be91a72286c509832919f6198461d85cb15e6127c6e444df84264e0a197c13129720cbc8c98a15143634d445a8c3b09be2c145e78bc717aa569459f94eb2a322d5c2e58af30dda0e742068e391aa615142e0cae70dc61dbc48c896508860bcc27a8c5089bf160409890192326285469a8ce71a7a38fc50d8c3b1556172c11c87a509aa22d419784052972137c1b3836f0736043473e94af1caa1db4b2844df8262464c50a8ce7203234d469e8e3f1556286c61d832f080a1d142bd84df0b962bcc11c848f06ce0dbc1cd81350b8138fea5c8bc316a62cec5c7960729b20f841098dd58b2a0d2a555cb511c7e2f0226fc1310e8a116c09684df15561fa430886532b552b6e97b950b13b117461c0838316190ae65b387a516d105ee1f889d8826337545ed817b0dd21cd43c98cc3026254c4abd82b889fb584c7da42b997a21cd45a083810e662e0c6618bbf101e284c50d8c3b2a621e4c5448b090dd22f5c36482b9107a210c3f891190a6a13f42c386f7174a17441138d07140a16043d380b5172a2b6ca8f845d1e110ae63c987350c6a307431b8631223208bc1fb9637287a0d6400d801d05725744a4c830906dd3ed61178c1d1f69591e71b8700ac270b843c48227223214049e65605845e307442155fb9e2a2d72acecf151685562604e866d13f54fde4f88a3a998b10146624dd582f61ba43c981311baa4fdcabdc6f7045e089c60e93cd1f6a140488c53f7a7ee05ec3c981310e6657ea9fbc17b0f2604c46618733277d37560bd8cc30f2604c439a86e927ee0bac5b58b6716d22d8c80c87a51a72195c6ea53f78f261bdcac4883d21be0b8460e4cc38f2618ac73c41098212010261ac6cb0e012a8e69e8ce70e0a31c43b58c34848728546738d2107ae1c140d3c76b1e7905ee0bd86e9034e1e0455182430dee08bc11393cd0a0e595a121cbdd16de1cd43c086e916b20c941eb86f717b62d045ac837b040e090a551c1a70f0205ec3748aa30dee08bc11393cd0a0e594c3748aa3034e1e0437b822f02f6089c9e685070e6a4fdc661858f135d330e1c08781044e20242058cc30f461d8ca898a8aa7ef163c4c84aa382f6069c3c087330e6a1ba49fb8bd915462dfaaa4cc0b140d1d3644989990e992a8e5aa8b6b064a0f5c59e8bcd0e8e1b542058f3d127a278c2c38ba1093255245518b5516d60c941eb8b01150221343848a3704c6339c4a383492af6463c41581810a3e4a0aaa4c93d186a31c279ec94914720eb4426828f1e794fde0bd81a70f021ccc39a86e927ed31f60d78c7ca7ef161c9fb9548a6b3126450d8c3b19863414384841108264d629fbc80715464fda8edc20323b5556e1eb83250759552652e8add16da2d6c5b38b2b16862d7c551837b1012284c65f91df1216286c61d84991a0a3c3469c870910021b2c0d78dc9016e54ee1f08c7aa2e70dec1c28b0e997b08f48b94aa38f462a8a63ec1a502511d3626584cd0a2a15a20d3cc7d02f61ccc39a8cbd16122a245668bd117b62dbc5ee8bd716822e0c2c3953b174a08f44038a151436284c50e8ce7128e30ec4858d2b1a0e1e9caa483d1105a20ac28f87750e9a0ec40bb81a71e1955266738ba5047a08e45b78acd15122c2420283d1105a20ac28f87751e1a03f40d6836d17de0dc41c48c11164e43a60c0817d1ba1387e0e98c12997b1ccc65e8587197132f60bd8733197a2a045628b01179a2f4c5bf8b6b0f4a1b242c395491742341c4f08c3b19ce22d451d91df07422dac5808ac5150220b4415851f0eea415c30f914887430f641ed83a121b2415a65ec8070e661cd450d8c3b197a2ce459d8b2d0f4a341c8744cbd8e66387c5098cbf142a251c6738cbd1796161c5ce8f150f561eb41e8882d1056147c3ba874d2ab6213c1d8866102ee2faaaadc7ab14f22af457c90570c3e53be2c08b8c997b387c5098cbf143630ec6d38a15128e339c36a8cbd15fa2b0453e8b7d0b0e2e7c24c91df29de195c33083d1105a20ac28f93f70f6221244498999137627e4969877b098e01848c7862110020cb4aa9c45d2c2532f667387a50d922bcc2e58d152912212c01e85450826161c65e882d1056147c3ba95531a0e127c5308ae121520cb46e4555388262ba4534889320ae271430d8662997b0e7c85446e98dd204b263ec17b0e6a1cccace8cbd2bf631f45a19367259f4fdc4034c7d900e28545098d2119ce34f44a38cbf1c3e0bac6ff87050d22147c63e92cf2b46) (q (ReplayFast.packedGroup 6 0x4e7c26a8bb5295a196c32e8e6d105a165c2cc8bef059e14749d344d5a73e1b343658eef298a1352777c66121cd13563488b8b15722bd453a84c1111a22dc45684d512ea221c479806100ca11c46db80d303b20e047774153942a339c5c58ab915ea1d1c0a98bb5295a52bc32d865d1cda20b4167911b0f6202344fb877b0a3a3c6288dca1b187628546658ab915ea29d48818703047a50ec58e83852235054e1c084c114ea2bd455c8b8b0d22054c42687b11a32287c44e8a1521ce170426a4be58a0214d22e0c31917c913566738ccb17162ae457a8a752c061874aaf832f8a3a20a20a9ca1b1876285466588490362440c3818701047a1514573888d12e638dc24f894b0176166426a8db681832f1c5c58b4f065e201c50a8ce713be1b343658801143630ec67a8d3d1996287c1bd8ab915ea29d4260929d1092102c0d894c50b8208f41778cbd0e1209bc2c3820f173616c406088a11c42012c30e8e168183237460681530181277e1f489dea98b477c873529d9a420dec55c8af514ea42022e0c6cd0d9620040d888b7253a221a197cb8b100e286c61d8a1519ce332c1bd8ab915ea29d4260832f176a52b47de86570cb6197476a882d07ce17043d888b71a2e33e61d394988b83286c61d8a151996440c381823d1a2d0cbe4038a1b1876348455c8af514ea1a441bd9081109210340d887010b82151424f888c812704c4197809319f21604a62565180ce30444cc8bef0ace4cdc3504ec588b63b1409655859822159c30d81d50d3d531659d8bcb178629f45608afd066252e45c78807142a284c50e8a1f1a6a32fc4e6889d2ca22094a308bb90702405480e8b69298a214c3d787b12b0a58dc1e9558588da184cac243d39822253c1e98beea98b0fc4202933d024205840b494c52caf0b545075651900e284c65f8b8f17aa213c42587b11aee29f45608afd142a34d4673918b2166592e6bc933e99f3024c59d8bcb02622f0c53e8ac115fa0cbca5c87450982201c50d8a13143a287c67a8c3b197e33e46188cd7113a51845dc8657173e15fc5c796398702197432d86572c2621343d888b7074e526406a9637a71a2842b09c3810cba196c424840d2206574445b8a1104220b2416788a504ee28840254cf9900e28545098cbf17aa2cec2c08cf8aaf73464abd96038cc22fbcad58c10aba3197406a55ab8c3e4ab44164cf99a6a2e3c8598a1b18763b6c8c58ce714fa2b0457e8d7919f2304468c8bef0cc255ee2c38b9ea933002c11d84a30e0d42ce23687770dbd33e65c78a7d15fa2124380920b08da1874b014093865e04c40498b391782526467c957b179e5334859557b94f22af457c8d3519ce4e0c71d8ecd1caa084428d81831b624e46710884b2722213aa4ccbc12972201c50a9499179e5184a75c587297d5186315887928c1533620295f907e24cf4090816902c234046bf8c1d0c620b548ba54998eda29e457c8d3519ce22d49c18e3b1d9a3954165820b0a36060c4578067123e264c1cf8c590eb21eb41e8829a873f15049634093865e04c4a5c87450f4a024c1cf94991d9541b64258a37116a339c51c89d71dca4e0c71d8e5518b2146c16581830a7e41b4963549995aa2a64a4c94cd07062c3440387a51436284c61d8cbf0b963c5411c8b2b196a19045988657166953363d288092902285450d8a13187632fc5798d150a8a10340d8808d121209040fb894aa9332b5452a8b3f100e50f650a8a1b142634d46738c3b197e4e0c71d8ecd1caa2bcc76d8d150596146c0c1920a873f52e42608381073d43363d28eca92a334d467385a0873f1e941988809290234e450a8a1b1426287450f8cf5187632fc695889d15e60e7c41290cd00b2015c053805b014a02a4886843f1e2a081c1e483eb15ba4c2c1a98951019e0e2409592a6a19b34542a288b5047608f43d28ae712323c54866894a873f20245098cbf143630ec5798a15143e22743d29481047a34e41cf8581287943364758065053643321cfcd150362151469a823b047a1e947348405116a00ec198839f17de029c0548b05087e3c543b683c9239e2b721cfc8b519ce252c475839d073e3954ad248eb92ca2464475543d901228546738d350f4a2e4c5728e3b1d9a146c73e40938f4a0cbc09894b915ea2cdc04994cd0702202450a8a1b142622d461d8cbf15e6522468a8545080a2b9cad38965267a0a3c3ad90d9089213d2049c131166e1d142c084c107022e2c5e38ab915ea29d43d294b9101234e450a8a1b1426332c61d8cbf0b962bcca4491031a2a151457381b112e6252ca1e8dc91c6e110c049888ca87b2e2c5e3800901761664b1c84d58c3a11c2197c13129720cbc41284d515fa2b0453e8bc317962d4c59d85810b8a2e3a7dac37b0efa27cc4fb88af01be0474706ce0d068d1716109837b1012285469a86e308ca354c28e8a1b187633d42e28a1f113a284c65f8d3d1f6a1ebca4c840f287952661bd88b313e61df403093f506522912a1ed38d0efa27cc4fb88b3115e4cdc82cc3df08713ed6109837b1012285469a86e308ca17061bd8809143630ec3808703142632fc50a8d39109a15140d893231b911356098832f29721d1426a8b3916a22f046a9876b0ee21dbc2c08b8d16a22ce41bd8809142a34f45e082132c462d9c4048a13197e285469e8d3514f22af457c85c10f56) (ReplayFast.packedGroup 6 0x12c06a820b04ed192e060813101261d14260864b14ea2bd455c8b8b178e532c5da94ad100e28545098a1d1a423d146738cbf139a39b4416884b1aee1a6c16787b10a325942a65cb370d2215ecb1c8ab915ea1d1c1c090b5101234e45b28a151426287c3d787b119ce34f465f889d1af2213c202840f17de22cc4b488ef21d60f24986882b105a2d3c30e877b041e4e841a580dd03b1192e060864b167e2cbc56a8a9914aa161c4038b31142a286c5098cfb19ce30ec65f89a11db6098c427511fa38a415a67cc9950acd192e67c86c1018204c4049874509823b1c50a8a1b1426287469a8ce7187632fc4e68d332876598caec864b17262e244d0929d1aee213c2078bef11662654ac2464b90fa3b1c1c08d390c961e8c03c87850a0215dc861d4cb0ff60bfc3b24cf98702430a325c6c1143630eca1d8a151a6a34cc5098cbf0e8e213c67c918b0c95430e0988809143e227404987450182447c86154eba61a43ae1e083bf02c2557a861c809142632fc80a8a1b1876598c360943b142a34d4699857b2c72430c5c98b5d253a462c69c8d77109e1e8c202840f17de30440b88fc900f6430491782a902d2302c50650c38d82202450d8c3b2876285469a8d330af658e43a390c32316192cb1b50c3901215ecb1c8cf9943630ecb3186c12876285469a8d33142632fc3a38d77109e098c325c64b0b8a2d5a131cce7253a592a060c13101261d14060826302a653ac0a98cf921d62cd267cc3811012054c67c90c31711584e50e89cd142a34d40eb93990d4614547944cf9943e227450e89cd02a61e0c67c80ab014e31b60548af10d4618446364cf982a61e0c2608cf9142a34d450886c1143630eca1d8d33143e227467a8ccb104a1d1c2e2938d2c2640c6b2f8b4c99f3054c3c184c119f2286c61d86c12876285469a8d33104a1d1c2e28b4d2062599e23686df0a3e3c62818c4c119f2597c5098cbf1a3240c2b2fc40508162d8c6bf8fc5183940c62608cf9143630ecb3186c12876285469a8d33143e227466585872cbe2e62131c0c102621d141318b39179e201c81894eaaccb440442682ef05f209ba818c381206158e63c2812d25c140c634884c10b0e40c29bfd0b3182140c650a8ce713422e346bc8a1f113a284c65f8a1b19ea332c53c8abd15f22e7432f866126fe3044b0188f112f60c5c206843d109a076417d82750246047c6db903125b94dfe5c6846d0c3a4dfa131c0c104c6295454c8ad5165e2cfcb1c8b35100e285450d8a1319ce4a7461d8cbf1cda3b6c3bc9660ac732cbc4038a13197e286c61d8edb142a4a746738ccb0d222b5454c8a5513424e9c2c38d192c062cc273ec809142632fc50d8c3b1db6287c44e8a15253a339c6bc89a1274e22bc6088d1912562fbc18d81a50879098e4038263018204c473e8744aba3159c3514cf9943630ecb3186c12876285469a8d331996195c32d865d2ba233e445b4e7d943630ec360943b142a34d46998a1f113a284c65f8cf51996130473e8b05172658e45de4e7d943a273473e80ab014e2b9457886150d4539f650a8d3523164a7450d8c3b2cc61b04a1d8d3319ce1304b308e7d1711598632d865d17de3044a62c61b07ca20b273eca151a6a462c94e8a1b1876598c360943b1a66287c44e8a13197e33d46738ccb2c724e9c68c96030b0e2e62131c80702621d142bd80c10d82024c50a8a1b143e34d461d889d1d8a39f419892e1298a098cb31864b07025982b31c23d0f6249f2325c4052b4a4c341df8f9307820aa4119864b06b159863608a1b187650ec50a8d351a66287c44e8ccb2c6e161c5d1865f17262e8cb2e965f8cc24abc6095637943e227450a8d352c6d59765c9846d24fe446e28f86de84c7446c13154c58702447e05480a7223e10f288dca15253a284c65f8a1b18763b6c69a918b0d8250ec6998ce719961a449d38d192c06446c99b8381142a286c61d8a1f113a5312aafc2a900f5531669a918b0d8234cc6738ccb098235e421e8439182238841e8897b2932252c47480bb0012128c38382610dc2209c2cc52e18f0a14043148534a23f02a40538405081610fc56e83c91f260f040b4858d12d9098e50a929d142632fc50d8c3b1db634d48c58d330d221b0426082630702284c65f8d1915ca286c61d943b0b0e2e143308bef182238d650f889d142a339c1f28e351059098e57286c1143630eca1d8a151a6a21240d8927d0e021514573888d12e6127c2378cb104c6447a94ecce71a6a1ddc9708f28a23f2b9450a8d35231634cc50f889d19ce482c23783e5196258c413084dc9cfb1b0450d8c3b2876285469a8d3319ea1d1c94e8e7d16ae17145c94e7d8d82286c61d943b223e39f2a1dc03d00761c1a88fca13197e1a4450a8d3523164e9c68c86c12166286c61d8edb1a66339c66584c12c06447c3608a151a6a42cc8c58d33143630ec673821313be1b8c60888ab08ca25eca4c9323110d4e9e3608a151a6a42cc5098cbf143630ec76d8d3319ce332c42481b124fa1c0401d854522354a7656c837b23a5446eb01888c9cfb284c65f8a1b18763b6c50a8d351a66339c69086c109822d1c55494e515ca0dec97186e31cfa212484040c18262024c3a28bc1166e0304777c15309ab161ca5741538c5621e482840c1900e284c65f8bc701822e2c55c8af514ea28546658ce702a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6447580930a7e2dac5ec8131077a1dac5e28bcd1f92423c0b88b3d0b022f645c88b6b16022a048488da90c0e289430e8cbf182243aa29fc09317b204c45e288eb01260ef43f487871f921e142c081310e8a2f345e28b3d17b214fc0b0875f16aa084c6048bd88ebf4c343af453f82e21dac3608b01158a2a043298581172234445dd865b0cba39b4b28853f145630444f1966317dd34460b0953f2c9e064437543bd812604c43a283bd2a02383474f85811a2155261bf8f2c9a232f4c5e687a5109628e44f194df13ae2cf4a10823b047a2dac5e284c1172239a45c887a5109628f44e68a391ea228ec5808ac51502344445f8b5528c22eec80e88911156231c831832d110e119424e859b1d12038274fc58116d62cf45e28b91179a2f4c3d286c116022b145408f15147228ec51f89d7127a278c45f889d1cd2291ca6f85cb29122d542a2823928c22eecafb865d196a2fbc5918c1106fe0f3c7964e0d8b02024c5e6950117a61e941de8b3d02621d14aa49421109608f411d8a39147a275c49e89e3139a537c5c88bc51cd22cf45808ac5150213043208bbb2cde2d5474f821306e638e4232901d2cda38842ca8e0cacdf2eec5c88b01158a2a046bf8611183a0aecb36d01d0d36304429c966b932e1a7aaa4c093077a1904b345501812604c43a283bd2a0204b48188b3d178a59ac5b58d11202a2d5451e9461223238f441f89cd1776184460e87e12182552474d8b22aa930e241aa835301d20b54aa4566b81260ef40988745025a40c47e2841708325354abc56318b2a44c2a80c1532cd10ef60498131178a2f641de88eb9d7216044754eb9979a2f4c3d28b01150241b44258eb929bd23ae5c88b3d02622f145ec8bd30eda2f343d2913b16d623ac768937f91362fd2475c131073a23ac882533981b60492475cbcd178a2f4c3d28bd921221b045808ac51502197c33088eb081a2fbc48c93390536440c0fc90a913c14ce63b6875513d627bc1f289d726fd23ae5e68bd30f4a2f143608b01158a540468a846d147228dc4f18933116a172ca44910311d62fba1dec58101260ef40988bcd267204c40498b3d178a2d541098bd9179a3026b20837321222e445ec86c116022b1454096310d82302451c8d772999302649e92d5242a24cc1a584650652302299ccb3d178a2e445aa8bd90d822c045628a812c820dcc2c38ba10cbe198499c963188da1874859889b2c614ce684882130d82533449e89e325aa24cc1a5966308ca0ca406f9338a99b28ac84092c5881a592a8f5c93d21010ef62c083bc9d13019c60889991d11430e3d784a10e013a265f785671d110ef60498131178a2f341de8744924708e41b3453fa3161de4a6643bd97221d1c5ec86c1167a2c045628a81212247ac1de8b6b211e40548048777147228dc30f89e300ce22ac4c985871742248c27b853f0f5e1c02491c6c112960cb4195888708ca127c49143bd967a2f6484886c109820ef45dd86152ca259aca7580790a0215dc86187a30f761ef44259579146e059c67392c4a18721f4861566b8c2a2c045628a81080a213c51c8a37147a278c67389cd2cc635e40338c1113321a7c29b96558832105cabc469f97de159c0e8869e877b15ecb1c94eb077a19a4b2a51eba3d615dcb1c9668a3d72f645c891eb2cd3161cafb56518eee42cca66c89b1cd947ae32990910e8e2c045628a81077a2dac20583d10c0e187c30e8c1121d628e451b89e32cc641242c391eaa1d7102c5808ac51a3221343d88bef0cc24412848d18b11362682824cd35128e462c4578c11123e2fbc0d583b121220eba303cb6b07a21d1c3608b01158a2a044169611145628942a487b113ae42cc2c38ba10cc22fbc4988965065a0cac27b8e411c6e119449143bda61a53ac303858f0b1a0ef4503850505624a5c1e281672091181ea9f82a918164e141e28a070c0e4c9285acb431aa62caa6eac2bb00f5295650a8a1b1426339c94e8c3b197e268476d96608c970cb471b442f814e02a421e40c18b0e5302049c581012604c43a280c1085e2ce45e0864b0f0604b48188153100e284c65f884f080a53341758fc516cd192e5c68a79157a2be42608bcf0c9614343c285010aee04b429a96390c222edc4038a15142628746908f4519ce32fc4e68e6d1096213c8118a548c972f3c3258b8c94ab1de417e96508c970e0476390b5142a284c5b38d3519ce34f465f884f080a43ac1e4930d105620b45a8928104263754371442f818204c404987450c961e0c0969031085e201c5098cbf14aa213ab2fc2eb16c929562028fc52b4d10be3c1812d206213040a9842f165e201c50a8a13143a34d465f89cd14a9338e00a916294ab2cd456a8a9914aa1b044258d770f62171430886130c2e38f4b2882eb05762cac671807a885f054c3c1812d085d561629c8700a6f7184460e85990d3a1a6c15d937aa93f14e434d442fa06210bc76390b514262d7465f884f080a3f12217c6c107023b1c69c8a151436284c50e87b11a6a332c67a8c3b197e2734699943b2bb210ba818c7830a0215dc31a85348b8b1a7434d9337116626542b3846d0a321b7a217c84f080a35dc3608783104a1d1c26090b5081e1714818842f293e1404a65c5770a69527e71e8b431f8b43ac7e2949e9c7b4464421442f916622841c08611183a1a7471e82bb085e) (ReplayFast.packedGroup 6 0x7d412040c18b02030226ac77907b220aa1d0c22913b1030606081312972024c3a084d514ea2bd455c8bc129422de45e18bc71716201c50a8a1b1426339c45a8c3b197e172c5798d071a2a0be42a2849303622b9c446891912ca1854736882d0eea1dcc1d0931c8a53370493144d5818204c4a5c80930e82201c50a8a1b142614a469a8c3b197e2a145828bcf17aa2e045c992630b962bcc68a846b1cd21dc426a4529942a14a46738ccb0c0e2fb49ea88bd15fa2b0452a8bca97db2edc5dc8a7115e250f2303ca151a6a181c3b692bd1c2a2b84a1e8b7a8c0f285469a90b30d22284c65f8a1b1876339c6658afd158229f45e58b7d1db63a3c70a82cd274e55ea294cb8d171e2b94532943c89ab0be4ae9920a891b08a4a5542859146265c02493168183194c0498741026203043b587e90fd61e1c7e482850b022f1c5c58243100e2fb45da428581821e147e487870fd61fa43b584d50262024c3a0858102e2194c2468243100e285469a92bd142632fc50d8c3b19ce14a4605882b10520f6497c8285176e3a7c5c442858cb6197430a8619171a2aa457295fc848754fc35a86bb03c2161c2fc40c18b021354098828516ca2f1c049874116f22f0455c8af5018204b4329825f1716201c50a8ce70c0e2d3c19283d71bfe4ad430894ad163a0a0c03d81e1281e175c5cd865f048621249ac4607850a13540608653012604c44038a1519ce2f1ca2c8607146752b4ab54607825a0a0ca9f807b03ba163c4da41dd8e82087c1ed81dd281e161c5194285818204b404987410b020a14294cb9317022f3c3608e8f100e285469a9263059a332c2358b05150a1d1c2948bbd2042574c857452997262e045e786c11d1e0b345828a850e8e0a0c29f807b0a3e05c48574285900e1354060945901261d0412f8a151436284c6738c3b197e181c29482850d66163c5098cbf143630ec50a8ce7248a0f6c0ce91790cb6471430a8619171a2aa45728a65168e3b6c45995c7a42238828bcca1519ce2edc5c48af12b8e0c9490893a704850a164168829059e0a12294d459025a0a0c03d858f02e21a445098cbf143630ec50a91790b0e14a4192893104861b04afc452999ce332c69a8b51168a2d1c56c8a59153a14a45a45179942632fc50d8c3b142a339c5ae8b4314ba2a8456e8b671322484494e8edb07b638849d3819d1a3222ca303c0c109aa024c303858f0e820cc46058a1528b2097cae391790c2a2e345548ae514ca29521edd4d507b6005aae3cd35176e2ddc5388b8915e22824360929d08d607ac70a8c6b0ef2085c48095d3115d516600f945898172d8c52e8aa115ba29545b346078b1e194ca9f858d025a0a0c03d87410b0e181c60587e10fc61ad435d950183c217e2605d4d5043e1d04ade81dd281e28ce2fc80ef1465181e5098cbf143630ec50a8ce7199634d450689c3006a27d44b68959004214a623586c1253a3b6c32f93891e520b34b0143db8f7a56f2060c4d5026203044038a13197e2d942c6858f1e2a59244da40c18b020302142c82d10521ddc294865b0cba0a146ff83db16a22b6452c8a9d2bf90a1652e82848a5337fc5a6428596862a8456e8c0b16cd030626a82850182201c50a8ce70b1a024c190858f0c0e491415385288c0f3a8c10e86ea850b13541428807142632fc3034e7d864a24c2303cb6d0b1a163c78a964914150a1626a8093050a163c2c686910642097c1fe821d0c0e270a10ec21d054e0b9a142c807142632fc50d8c3b0452163434883210b1e0a1415390c12b8e1e8c11c884d24fa57e2142c25f007e270c506803512da256402182851cf9525e3de8016a78333dc5b353a399ee2d6a375ccf713211356329813101261d0426a876b1f9216040b08807142a34d467386eb25c3498c5e346eb8ed620a4415861107921baa931cbcf17022e4c74fc46b1e5130260b0953f0dd618360c886ba89ab16040988c09178e024c0968807142a339c26a8b4f0c1a52b46ff4d118a024c92306ca13197e1634141860d00f6163c0b08d1113691836154860c89ab09fc26a4c098b023022605cfbd2bf930266048807142a339c5098cbf0b1a302c2c78587298218341588e9f248b283430a8a088c1b1d8c3b387a30c1a213420283c69d3f161c2c792632981302e04987411812201c50a8ccb19ce286c61d8c0b0b1a163c2c38e9f05624f02875c077292d3a7e70685010ecd38369d1807a98170ef42c6858f18162dec5c692a5185d302e1548c0b2182571c3d19244981728244e88a0b26062832604c12d01260a0c6048807181601ec2c6858f02c234444e14c0b8552302c2c7852913853026096828301261b0413f8c0900f616342c781610b0e201c50a8a1b142634d46658ce7187632fc699943b1a2227444b68a0b141a0084908929d1db633ecb014d1185623e6cb26876298131a4412f82a91816163c294860691d74a5c00b475f8c06562a29fcb811d0e2e4a13fc12d04fe0a0e2bc92e084ff14fc13f828326290ef61f683210779181e4e8803512b225b45058a0d06ee39f229fd30d077a01ec0b0858d0b1e0f141588041008633621dec2a904520b9a049c13101262f345e28b3d077a1dac3f4853f0f061e6c3cc8bd3183a1e94303884b1472275c7688b5522322102303c53f077a1e6c60e87830fd2024c09892d91d3d14fe0498131178a)) (q (ReplayFast.packedGroup 6 0x55dc4a585012c1a446402e846b1d1e2d24795c3391b6d3bbe2c6858f200e161c010888380ba27d23afc6110ebe2dec7438b8c8ebf201c50e89cd142632fc50d8c3b142a34d43608d3328761d7c3158c1d0576212c4278d770f62583480a95d916c62d7485d901d267d054e06088830b0e054ca59421d86421e0c2c683f30439220e09880c111063bba75cc3cb06ee10da441c5871106054ca5f48838d82054c4038a150f06220c41e884312961f8455f87630a020b5c71e807b07ea302c32b8cb996be0c945a44c0b96c60c945a64bed96e6195c5bb48838f0630743018abf2c7e1d9a3afcc1d0f061d7a0eec0ab014e1a8a060c131018207744418bc51d722f62441c13101261d0406081dd0b0e32e444194a11e565372441d4b917da2be455e8a7916f62f2c4038a15142634d46738cbf1222220c7668e5503064e425f6cc0b1b0e2fb26b5c17d12a92fb65cf8a6915d22fb2605ca6115c22df45f6c7a5109641b4aa248838ef239fc2e2c2cb105507762c081dc8a5334d4673891120790a0e80a8b42848702ac0528ae9093213320eec747018204c4049874104862a045628b01179a2f145bf8bd917221b047a081dd16aa0a0c4d485288a7f40545b54529877a2dfa141c46b0d8234d46738c6b216648444ef820d1c4222ac4c584f712960ca44438493125907765ec8b9105062dac0ee8a37202907765c886c116d61d045bf846b1a6a339c36f876b202a28e4676805d174254343338d6b03b90a0e5ec874116fe0a0c4d483bd80ba4412141c3bd0e822dfc3608f4108d634d46658ce718d642cc36f8207059a1dac2948a39147a33b44e6805d17420a0c5dd8615105a1a742cf83c9019e0d6c0eb839316450a0e33382828a532c045628a811096213c3d8964a84871d1c060813101261d042e2824315f229e45bd8bc1171a2f3c5a88807142a286c5098ccb19ce369c65f921113be212c42782fd08ce388444187b30a8e14f49d742438e82090c131cb79100e284c485805d21cd090e3a387410d82090c5428b0517022e4c2948b5708d63a3c10a8c0b0a7d090e360874117da201c50a8a1b142628746908d3519ce4a7461d8cbf139a34cc76d943b1aee213caec824304c62e245a38f4524224cfa131ccbf109e35dc69a86c11d1e098c70a424384862dc25f6c6c10e82097c3488807142a286c5098a1f1a6a339c94e8da7187632fc44e8edb1aee213c5f68d33287645245728b4724220f841bb8dff081e45b4046817d28f5452669a8d330d8211ac7478e15228e098e1668262a23f24c474fc3390b352fb65b88b4515c22a945308ce72422098a2e2c0c117da17144038a13197e569442745c597da03040988e9f0b8a43ae4038a13197e3b26afc884e9d3f37045b245c597da03043608e9f1e823b244038a151436284c50e8d3519ce4a7461d8cbf139a34cc76d943b109e57642e28b8916ba40f626a911e8b8b213c69a86c10b8a3852764ce9f17da030404987411aea40f403d81711b621b047a0884b109e1ec4764901516b93b26360846b1d1e201c0148a15143634d494e8da7187638548a3943b0ef2415c764503d9b620aec3608f411096213c3d890151d932d7452e8aa115ba201c1318a149d3f2fb406080930e822d6c6e0cdb1202935d62bc96389817574c28f90ae97db024c1de80c1100e284c65f884b109e1e8c20290eb29d517163bc826284874be42e28b76818304c4049874101822dfc1219149179a2f4c3d28bc517b21db45808ac508d64dcc88b8d751c763fb42a281b113a6223463782f90b95090e2c0824284ff18643bb8828848703045ec8131178a2f3436080930e822dfc5c8846b04fe090c5aa8bed24221de491c4bed96d60c94360925716d60c941eb846b0d8220b430e8bed23b21b8a5f6cb0113be2a04710891711ba0c941eb846b0e8e1b045628bed041a266c4998949053a06ac81e81508487030413f8b6b17222f64049874116fe04c45e28bcd16022b14540865318162eec12180c1012604c45408ac516022f345e2874116fe2f645c8827f16d6302c5dd86531b820776a2c81dc981711ac36096510c2a4dcc3bc8e9f1ea6302a74fc46b133e28e20eec12d2a7e07726e0c0c104fe2f6415d833116d6024c3a08b7f02622f145c8846b179a1b045808a8104be35ac51589d71ea2244463585971266187c19595d49ad70aec1988b6b0e822dfc5c8846b16022a0412f858d0b1e36a46bc8a070eee22bc0f590c112021e8c10b8d6b1e2909fe0608b9117b2024c3a08b7f02622f145e68b01158a2a04329827f16aa3a7c5dd8dc104871fa43f5878704863f226e0cdc105053a7e23586c10cb61974b2886151ea648444ef8e2111661ec4a4289e1146e3b22141c58d025a0a0ca9f807b0b1e05845038f9b05620f6c0dc95ef0ec537065aa80930e822dfc0988bc508d626ac2c686110c2a163c5dd8a0721820f6c3f087e302ce1aec0dc922e84ff03045c88bd901261d045bf8131178a2f3432983bd04fe1dac3f487eb1f924dcc6048bba84ff024c060827e877b1e1c1de4c0b8cb619748e2911f1c425554426421d85524e1410e8a0683bb0a0c03d81dd2ca52fb623586c113be0834710898b12620ca46068493246e23da13fc27f2cd1295650a8a1b142622d461d8cbf0b962bcc68a82f90a8a2b9c24981b1116e25941a08e430c0f) (q (ReplayFast.packedGroup 6 0xf3c3518bf90871447e7108c111166265c0e895d0a20b2e544038a151a7a332c5b78acd16122d64af591271c52438c52f85969ceb2f6c15d8b6f104a2f4473a83a187421d1273acbbf172a201c50f889d143a273450a8ccb0c222f243608acd15122c24260874116820e04882846d2c26534c2cf8b27040e39d2882c611220a40740ea83cf0d4610e429d840717f310245fc51059a6a184445789f70efa10d43708465040e099c05a917494ab14fc8078049177e2f6c5e8813114aa123445c95eb216237b4873c7e9108542c65ac8bc917ae2f6c4048a151a6a38e469e8a8916122e5473488330c2e22ac836874120e32e0c2359614a0db2d645e48acd15122d04a8d821308ca165408e83470652221a419cbdb17ae202450a8d35179239a45ac8e39143a273450d8c3b19ea34f466586c1159a2a245849485224e20ca807c8791cd522e66bf87e925b112360248bd702622f245e886c117b62b345448b090c2218c431a8c1d0c6e18ac5ca82bb177e201c50a8a1b143a34d469e8cf518762734734848d16b257ac76a948510672e0c3a08b412a36084ca44846517ca42c434fc6c11c4230445228979181a265c34f8659293112360248b9502622f245ed8807142a34d47348a1f113a332c15d839d104a0cc4419848d07820f1420282d5262a0dc421c81d707122c9a246c04917a204c45e4839d172a0aec5ed8807142a332c69a8e69066220cc360814d02d222e4246874491730cc44038a1f113a28744e68a1b18760aec1ce8acd15122c24260874116820e04a448be5201e075445c8439019e10146ef500f9c4230441e988b3132e06c434f4be58f4e1c042a2966c90672a2458492ab129d14fe02481311792228c515853f17ca16045ee83c91caa2f5c5ca900f0ed61fa43f582e51f9220cc60495b0a01f2f741e48e5517ae16342c78a051ddf0ac41ed816708320f1a29fc53f17cb1604098804917922f744518a2b16de36a43bc877707a239544a48bd10d822f6c5448b09172a35e471088ab11ba23fc5f287451706097c2358e8f100e28545098ccb1c26447c10b4e13800e0cac0f795e697cb262c5ca86c1159a2a243a08b4129fa0e0450a8a1b142630ec4858587174a2fa4648832d065613dc6068465093e24b229fc04914aa04c4024853f114628ac5ee8ff11056060c1f189ef17a2160429f8bdd073a2f243608a8916122e5430e8e21122e262c7098bd717921b045ed8b4129fa2f9450d8c3b2911384e5ca8bdd1fe22f245ed87411c262e0a5f2cbdd0c3a2f5c7f88bc90d822f6ca7e94bd142a11948548e7f03e20a6c3aa87590f4e13d252ac58f0b1a28141588f93078a06fc0b08fc907b5228e024860d9b5e2f6a29fcbdd17b63fc46fd44cf8c564b621dec7eb0c1a3402131c309078107b66698ed082a7006490b40c19f921ef48074093803603da024c5810262024c3a0815300922dfc5e28b9108d62f4c5e68ac5150252e412f80c116d6098c51c8a3713ae278c6358acb29be172c0f68771092640d410b88fb20e2252a131d5a316d50306049874102a601245bf8bd3179a0304b3483bd1f29030632080c08093054c0498741026201244038a1b1876161ca6e40498262024c3a080c102a614fc02482630b022f2c5bd94b9171a201c50a8d211a6a38549df876b16ce21e4a30884516a20f2419295f92289098e0a9813101261d04a5c825f099e098c2c088070f4a286c5098da7187632fca1d8a551f29098e2678153009204c40498741018214fc2c094b904be2e3c7478807142a284c69a8cbf1c2a0b34a7f876b171e29f457e88251cf2098c5dc44cf81261d040a98b7d00925834a6840498262024c3a080c102a614fca5c825f17ca2dec5e580490b022e344038a15142634d465f8e691c2a212c42787710f5a1eac3208bb7290a185c2078bea80932dec2c08a7915f22e342358807142a286c69a8da71c2a1dac3b88d7f16a252143208bb70d2642fc26788a32bb601225f2c0c10262024c3a0815317ca3bbc2c090cd2972209457e8a7d171e3a3c4038a15143a34d44e68e15059a19045dc90bb0efa52144fb8617115d3bbe8668b7c97cb030409880930e82054c29f94b90b021d0412f8be50c82201c50d8da7187650ec77787a514ab2954572846b228d3bbe50a8d351a66209457e8bb9171e3a3c70a82cd04c7098c30b8613215d2f965f2858717d92f9643c92d88a7f52e412f8611183a18ac31882bb100e284c65f8be50a7e5284ad3884c8a7f284c65f8a1504be14fa5f2c807142632fc50d8c3b142a22d4a5c839d17ca2bd45e094a116f22f0c5da884d29e61c047ca865b05f2124c573891912ca0bcc7214be5942632fc50a853f8a7e098c7ca8b7d290a2e3a29fcb7b290a2e32131ca151a6a286c61d8a13197e34cca1d82631d0e2e3c57287a514a9098e5708b7d16ee2dc468a8af30b96195c32d865d1cd20be444988b31c4225fc25184652ba508763c1812d1c7a4b5c3f88be482a7024c3a0826316fe2f340a980c1043a14fc1deca3919da0ef210ec7830b1a087460e858f20da281a764cc1d0bfe562a3afd4051089098e0a980c101261d04098875f04c62f023afc5810e821d7c7778807142632fc7648783286e41b641e82b10fc21d8a777c7410b02201c509890b197e2854360875f0f06212c42787a3080a3bbc2c387611086) (ReplayFast.packedGroup 6 0x3074730475f8566464c50a8ce71a7a3dbc3af945900921ee4521913310be2184340866b07b6439a521c04905661d7c8c98a1519ce34f47b7945910e6163c37583db0d02108c99a475f8566464c50a8ce71a7a3dbc3a2812d0092290c4359031183a1d7a521c2b3232628546738d3d1ede01243dc917902c23bcc02493592182163c340867f20321ee48e183c90ec60abc00c917f22c626d40388a42a6b30f6c20f8f9aa387012443990c10cfe1a042c7885b077e0abc00c8ebd22fe49146ff517d80ee58ca860c0491f8b106c99a4f6f80921ee4860917d1f8a21ac899885f10c21a047b785ff1cc13dbe8e1917f003200549e48f6f148e26d298ec0150dd53f160248fc522fa4c72931c58d24c545f602487b9272d0ace2c082b28777005400c83baa2eb2e0497c93a2a0db107c507885f2266194cac68015077751544418a56856701248ba906d0f720acc3f48787077645f499fc861226653da909c69d217545f68be858f246d45f62838769278a2182507c67b10bd0eee9098fc8856701243dc917d267e1d8c50783bb0566006c10f83871ec90eee07783bb056701d4a8982b29fe74e145d14a0f80921ee43b194d522fa4cfc03a9459025a41b45078ff307b61a04a7b93349fe701443a28075278a3fca507d33f00ea01243dc8763141e4d629c2d57119ee2d7a9acc0ef1ce5439e375842100293fce024933510c23e447f987f121cd4cfe8be906d0092201c50a8ce72c6645d498ec7b921821d8428392638b1e1bae50592450dd524868e694ad254a18543598af1124148de5058991248a4e1a8bec04922fa484e1f78161187145f6024917905520fb43c851798f7201ec2808760a2eb21ac3055149883e541c00c9131802a2832882c501278d439e2fb84e6a17733dc5b150b187120d52838d045196e462c6489130a0db01247e2c8731f6b1ee4762c66b10bd39d606b8a5e9c9306840ec4e0d9c9234526c9c6c118d2297c36f4d7586fa30061928be897cb2d0c1be8b1092df18d441e48dd8d8239fa45cc37716a120ce20583cb064a3cf210ec5870439199e2f6839301de07847ea460ba7864b5a29fc22900f5133e15894b0891b187c4b743a186721b8a10ec58d0b1e50aa10bc2b10409063e30c882882630ddc58740c1831e06441aa40a1962233dc59240498b02012406087411706097c050853f0ca604c45e48bd10d822f6c5668a8916122e54235821d177e3a3c4038a151436287469a8da7139a385480e90bb059a388445588a5042e2d641068db701ae03749094217826201245e48bd10d8203043a08b8317b62e5429f80a1043a2efc4038a151a6a38543298a1d139a42ec74782cd15122c2480e88ab11fe388446e894704be0cc4246821716de0e8470983c917f1087632994610cce57ac6c98ba481831604098804917922f443608bdb16820e0405087450182202450a8d351d8a34f45ca84cf16de54c452383a1043a2fe45eb83c9223239a45f287990aee13c429a43a1814204c40248bc921620e82267c04902622f6c29f80a10e8a03045df8b410702202450e89cd0ca62e5480e8bc917a21b0450a8d351d8a34f44128acd15122c242468b59298e084c6a9851d08ca182c3a384cf1f6a1014b1b460b97b62f245a086c116b2354ca63851d0702202450a8d3d1a6a2a245848bd7106638e483688aa899f40c47e2448d814214fc1f888b9183a17fc246879b2b1503065a08bc928c22d641bd880d142a51845ac88791a7a291c2678b6e814301240988bc901421d045c180c10c15228e3fd917d0ec9182e2c08b9508d65232060c0a1009214fc3a08b8317a2199c5d2849917b6194c60040a1809202845b78bdd02621d14260853f17922f445ed88a329fa0f444e58a2b142a286c5098a1d105a20ac69a8c3b12161de406086670b022e945b78bd1159a2a245848921172902860988745098201245a08bdd0a7e2f245e88bdb114653f44e58a2b142a286c69a8c3b23160284060cbbf0b02194c3608a8916122e548598615203a1a6c60889970ace14f4ac240a197b653f4509890b142a2f742c086690cda517c3338ba51682194c5e486c1172a16d42d9849f014235d4305930d0181182e5e48d35216634f46658b4117b60e045668a8916122d64a6391650b2a01ca050cbc90d8234d48598acd15122c247f88d79129602fc05040c19aea0abc1e28e0d0c16058406049218d82252c195832d1a6a42cc30f8e211316439c6068e3b12413446a3e8c0c94ab1e14688453f809204c45e48bd10d8239d45ed853f16b257ac4048a15206a2dba29fc58114aa14fc88c804902622f245e88e7521621e64096883d0fe214d4278850d043a2f5ca308bbf06622dbc1e48bdb172a41c45f2cbbf172a201c50f889d143630ec50a8ccb17921b045668a8916121d045a08381117e52245f28617217e388445588c521ce534c2cd894b065a099c070892d03ae127421c840917dd439e232894b065a0cac60650b197b6184431886352232441273aca550a7e01240988bd10b0250143cc858d0b1e28146888bdb07e257ac8588641177d295629f900f14aa0e845fcd0e710810e860248b6f177e04c45e48bd10d822f6c3088631183a2e5415d8807142a34d48828e751cd20e845f2c807143e227450e89cd143630ec5668a89161213043a08b41070252245f2911f03aa)))) (q (q (ReplayFast.packedGroup 6 0x2ee45c78b3b173e1894859838120e2166209cc8071426242c50d8c3b142a339c69a94b90e8a2ffc0b281e902721facab8416594c22de209cce550792548c1e0407380922fe433d865310d621cc15194b90b02201c50a8a1b1426287469a8ccb1a7a30ec48589cd2bb204e42608741203230040b58a8515922f3c5e38b93177a2d5c5d1965d167e05940398e39192258c20b5c807142a339c69a8acf100e2854a56816a98032f545a9862522c904e64038a13121628546738bff02724be4ab88a61206252743b6846b17ea2d1a5fcc0490fc2312c06a4acf8eda4e0c5fa94e527aa2d323f5c7eb17791896a5a8bd483d33b345c98b8108d649fa09cc16b02722f548b28b5282d72f1c8b28b4e8273339c7668b93290a2e0206ac049159e03540b5866b0c5604e20b5c049159e0354151816b09821d040f486530cfe1a0433d8581297218945fc9019180240644038a1d139a5764509890b143630ec50a8d3d199634d4a5c8b6514ba2a845b38b6916c62d7c5ae90b516562d0cad4901d1cd232443b8948900e6165488f46258b0252e43088c1d05760fdc80c8625180330048bf869f8842298a312d019100e28744e695d91426242c50d8c3b19ea28546658d3529722d9452e8aa116ce2da45b18b5f2ade2d745958b43203a11b423291271922522434f41e980922b3c06a8c4302d6161c1518139183a0fdc15d87410b02201ca5c885f266a1e8c3e3840503d240644038a1f113a284c4858a1b187628546658a5d15422d9c56e8b6916c62d7c9e48b5d16562d0c957819d1922522488186d282d7012456780d50b02201c509890b143630ec15194b90e8a161c0b586530cfe1a04a9090e71d8a56bc5fc8be30c4a29865e0805d173518964038a13121656bc5f1862514c12f8e73e8b448c4b201c50e89cd2bb2284c4858a151a6a209488285b517c639843b58d010dbe38540b8851b168e189471c916a97f33984a0e8bf894c3201c509890b2b5e28744e695d9142a34f4665916314c22a945b88b451e3233547145163900e284c4858a151a6a39843b58e152aed44164038a15206a2d22762cc1d0f363b12873c7a30f8e295c00b8015003251544fa8f13136905ae0248acf01aa16044038a15054652e409c861103d205aa74acbc116f234145cd41e9827230741fb8a1322664cd4498832526b505ae5b28b5b290a2d7209cc85f0fb2398206acacf0546012406a866b027205ac30881e909c744cc87341e99bf256420b5c57b0cd6138ca0385ed226607a403b818713f504e60248acf01aa161c3358807143630ec09c8bcf178e2e045d18e951e2504e62c08049159e03542c38807142a339c3a2866b054652e4ac88611220a05ac307858d10be44cc28587e32a16501c35d85f90272543a0b5c04905462b3c06a85810b0e201c50a8ce72b221844335913310be4cd43f187c7037e501c35d80152a0205aa882ca130b1a163c4989133266a4d6ca7b807081ab0a8c56794b9009216044038a151436284c69a8ccb19ce30ec48582b3150a2b245828bcf178e2db45de8bd51726161c7f987eb0e8224c46488b3f0656522445f8381226603540ce92611d79439e42f93351edf1f1c2118ebc959f0a8ca5c804910d621cc56786530cf616044038a151436284c50e8d3519ce30ec48589cd05663fccaec8a8515922f3c5e38b6d177a2f545c9965d203a1fac49885b30e820cac196849f167e221c45f88aa959f0a8c024886b10e652e42c08807142a286c5098a1d143e34d46658ce71876242c4e6889d05662a145648b05179e2f1c5b68bbd17aa2e4c73485871fe624c4648832b266a10143f584c10e822cfc1c09489117e4abc06a8c110cb207444cb93628fd72f3c5c98c91178e39a45828ac9150a2e0497094d70932341423587710cb21c1c17d95d318250aceac886b3295a2b3ca5a42a385461e1c7e487eb0fd201247b782b30cd63022159c04905461fa47b78f5b0f721e0c3b582b30b02201c50a8ce710be19fc340858f00323af48bf8017248a49c2836c41d200e025a7b7c2a300921ee43f48a0f0f061dac1598807142a339c899885f0ca61a048368741216a36a47b750b596ca2d9c36090b4a0db201c509890b29ae28546738da916b6284c48595ac9edf3b0475e492188363c02151c5810545228e764867f0af91d7e03b910485471d7c3a080490f72248415188a322663984762cc1d0c6a0c84521c57d0ff5228e3159050854701243dc892114861d7c3a08807142a339c7628ec90cfe1a041ed858d0dd6005418f87fb114615f4151917c9d931ee442f4ec580921ee4762892194861d7c3a082b3009221ac4398807142a286c5098a1d1a42339c69e8c3b121627348ba8ec9266a194c340867b2bb20f6c7f9819f0b6a00e45f1858d0dd602d48188f6f0d6652b41e8882b0ef224845a38b8906ee31c4a3b919ea06301745e74f6f80ba4f02764c0491d92108c1ed4ec98092290c4358873100e2854673926294871d7c3a080490f72290c4358f6f10ca3b247304f6f90d61ee420e841f07b6201c509890b20d9290e3af8741056601243dc8a43100e284c48588610f72107420f83db20d9290e3dc8873100e28547b790070ec60abc99a867f0d02163c00c8a431d793dbe439841f07b616342c78a0b148749148b289d08ebf0acc0249193142a339c69e8f6f0ebe) (ReplayFast.packedGroup 6 0x165a353c6a716fa2e0c5ad931d16f11a9ea5c86a717922e6c8e194dd2b4e12644f08f7b12951a9e98c94b908d61a9c5eb8a7d15822bf459d8b9f1ec65454848849924fe35b471d877726b20e2c6a385ef151e4684103934d13054d66a70926306e6533271dd52b0a2d1a9e3b686a7174a2d7c964913a8d4f11ac71d89d318de126457986a6a6332e4c5ae8b8f17162e5488b9318a63b48dc98cc76d22754b86491924ca2fb45f42cd52c9974a1e945cf527fa97234144f08c3b1a6a28ec426956d08d63fba931d36716b148de5be87a51705470ea508bc8a22f2e3c3d28b9489f3027403b862909f2582a271c58100e621bc42f87c70f4644cc2c388630e621cf4271842329ee51d452b9455002a27d44da89ff141a12643b6911692df1e744b7517d83024bca8bcc0b707a220b45158f51144a0c9470b89310d9a4132325c32b0c9545ae30a8f96a2372ce459d86c91cfa2ca2860c22d263141de2108866a0e3044c79b4fdd8a36446a7b7cb4f0d822d4278fcd3d1c513c263e78fdc9d8b078435b4a438d9239f2511c015246d220e2828a228dd33dbc43142d7982e0b5c20043bb8372070c0a4431380ee14ccb0542d19726385c5ab4073809201cc39982d1179a2dfc1dd888317b21ba4329867b0cd63abc2c08ba1177641c45c8805d0c2a0c4c78f89a88dd301247e283bb85a201cc3998049077619fc3358eaf0f8e1ba43c9886b1cc2398c60e863505ba290a374c07305a22f3402486e90775228e5ff88608dd32f64399867b0cd62eec5d0865316d62dfc2c08b9100ba185483b89a887770b4402486e918860eea374c2d100923b14168804907760b445e680730fd253545e986c90a6e16040248bd916d62e444398bbb0c2a33dc51589e319da1ccc5bf8735167a2c045628a810dd24cd420288a316aa161caf28ba12c6a02d424c805d11d7117478487069147185467b8a31113a28946528a2b127a3d44aad8325224e0dcc870904b260a0a5c14c8d1687770eec99a84232af10eee210933485a301cc02482d11146194c33f86810cf6201c509890b077643041e943bb8e661e0483888eb0775430602488830fd20c4a441c7931105228e86082d0910721acac042d180e61ccc02482d10ca619fc340867b0cd6228c3c9886b1cc2398c60e863505ba15f440387fb1426242c44148a380920b44335867b0d0219fc3298581100e284c4858a1519ce3fcc2da80fd223e1084a3a94f726391d7e3dc87810ebe228caf948838f8e515400a8a57002e00644415163971a4a949e0511f86de028c12a951285a301cc374804905a21e4c7308e63183a0b8437b42d180920b4499a46eb8c2a2e32168c04900e60b4437485870e66201c50d8c3b0dd6441621184212266217ca2a801514ae005c00c87a313fe341c4fa5031a2fe0f5c9e446eb8f721e0413442d1880a01cc39987350dd201243f488730fc216044038a151436284c50f8ccb19ce369c61d890b113a45d413486eb150a2b245828bcf16da2f545c98b3f177a1b241c094890846108475e85370b0e3fcc8188499255e19648e88bef18220c6414a938d058a0f3416846eb8b02012403987e910e644144038a1519ce1ba437b858d0b1e089c375510580e601244398807142a1cd437490192b6e1acc5518b470c2a2d3285acce92c2d09a6a7c876315161bda039c04904d205ac0394633983a1e6c96d407380e6012413486331d5e41c45e9841d05d219ec335865317b22f345e286c1160207a42c089c913521db45dd8ba10d822c045408b910c2a4f5475685b50b661a747cb8a2b16fe02fc0d089d70e8238dc9c1820b167941c694b87e91eb518ce0248fc504d107a669a8ce7116a07a2134c073009209a4319933514c63aba319c073009209a44358bfe8bff0c2431985ff20a13b264358ec89f233f24a6a426980e60124134866b10e63b165ff933484d301cc5dd8b6b17b20f445e68bc50d822b1454080490b022e4430a882d1456289451789d71ea233b44f189cd216609a42c38ba12696166423584651262324405d832b1c82265c5ff8ec484d32f645c886c116d60f445dd8615105a28ac4eb90b3145e27344f18ced1ea228945628a810fc209a47c88ba12696166423584651262324405d832b1c82265c762c567266a194c34d42698fd22f645c886c116d60f445dd8615105a28ac4eb90b31462227451789cd1a42278c5808ac51502101466a8b7f0e822cf48c58423084255e429b8ec52c7a52249c1911f03aa09a2762c3db2a39335630a8fdf105930063e3886097ff108c21091332af12fe61bd8a9e82732be41218ae081ab2e145cc93d5174501ce024807301aa04e433f87eb8d020f4e20d883b27b90a8e00b8019136905ae9ff8c1d0f360fcc731413980923f1406a407381aa0e7415194b9009221ac4398bf90ca619fc340867b10b601cc1988581100e285450d8a13143a287c69a8ce7116a30ec48589cd113a576409c84c10e8205ac3f58a8515922f3c5e38b93177a2e8cb2e8b3f203a16d41c0948919222b3c608960f07a52b3e3b88a108fd707a453a8ab917822cdc5c58bb52b2e2e6ca5694891af21a6c416882919221454167911e83d33b3471d8e550eda4e0c015851b0792060c16583bf1c420a3c4c5875525921d620b5c807143a2734509890b143630ec50a8ccb1a6a52e45e18bcb17aa)) (q (ReplayFast.packedGroup 6 0x28f44e68a3919da102cabb84c10be214a458a825f03ae1a8421d856701160c6a66ac9a3103e33547b2c58f0b1a490c4098f6499ab4f1c2f888c316de2f245c183d119a9230e2b688c2a4531b044978c3108d63c4ca4886df0f4648a207bc0c5031203daa4ec5dd050d526661b8354a91b4f1c52e8add16be2dbc5b68b650cae486cb0b884b148228ac3d8840f1ea233b490a9127290b38dc2d95187a30e2f745938b5928fb0c94583518797da0c94a0e942a97db2d249e28b568adb15b48c38beca78f4f1c5ae5477ac2e51866b49348a87b2f74ad2954ca857530444a8b24a83b495cb0b53d785d654c48fc8b5f16ba2d8c588865711294f1e5c98b95170a4f1632b900897c72d9c5e78be317a114a65c98b95165e2e142948b149187230c5b253c38a6614ac3ff49afa982535a4d1c58102ab01cc39881550e7e01ca296cb51168e2d3c6fb8b44877b268c58d41558a5a055403983bd180621a443183110e7a3b243ec8c431cc60f24a5c935b084651d4a7b8f37279200545069331064a26d44fa89af06e23ada9dfc18b032227ec307854b0d750ef6039873107794e9e08893309ca32d645c18b411ca22c9a9d1cb65169e2f245c58bb5163a45f6205907c93cb41f458943bd80e61cfc296807302aa0ef45b38b8d17a22f0459c8b51064a1cf45bd962307960dcc49e8eb713ca1e0c41943bd8b0e01cc39e83bca01f1b0481c43bd82aa01cc43a917d201e18ac1de883ca2fb01cc0aa88750a5a45f4b2f5397965a2c2c5a2517d8d8254c48be82eb0c222d7c5ad8b6320a2126432b82b91e6149a65ac8b8324d22d028bed53105d62d7c5ae8b5b22fa2d8a296c07326c60552189c8770c5639ac41e91190a4e14b4af88312a7232e7c4b18bb8a6c721d41fb8c1d283d4d66a0e8840a69b0da40859608a0730c9481c52e1ab4a41f2168c2d1164949fe11793d70ded47ae113951691af235c38051e988d62e0a81bc2db05ba0d6274bc4231cde3cdc6424e5f99fa03f497042a3802a0a8a271c2071cbd05562c08155179e01cc2718c9d1d2e01cc3988bd10e7e2d4457c8abd14f22ce45b395f92c460dcc8f54e9780e61cfc74b887b0b0e476a0d3d2191266069a74bc155179e138cae7858700e632745e88b6717c752fc80441558b0201cc39884e3193a05545e486c116de1cf45c1873f16822e545f1887b0b0e476c98e8b5897c701cc2718c9d02aa2e545ee8bbf0c2a1cc45b7873d17062f8c5158cf697c72e545e4846b1ea252da0aac58102aa2e4c0398731178e1b0439e8b8116da1cfc5f1887b0b0e476c5ab86ed064a49fa5f1c15500e61cf45c08bbd2b4a161c5308ba282ab16040aa45298cae528a0aac0730e7a14a42c387310e7e055453a8ab916f22bd45c58b65166e4d645a7832507ae569c1b990811ea224f44998467068a438c36591e882ab01cc39e84e30a52161c398873f0d824d8c0aa8a5d15ba2d7c5958b5d15422d6c5a1952d093211ac848837307c23a5c6b692d50c3a53320aac6c10e7e1cf40aa8b2d17c640dc5a241558e7e4e141e886c102aa35965988b4906e60c9475b415588d60f44360887b0e8e1cfc24c8d6d1a164d346b28b29064a0552685c5ef1a154e165328ae515522cbc5a38a4706e6102c8f5536380e614a42c3935990f61cfc8edcd47071617bc2c7858d23b62a3a6b2c46b0d824d4c4c189811a6a332c81a8c6f1216359448886df0b2e2a7456c8f132cc6017430f8827109241229a6cb0f161a4c76192821324ff24c44e98c6a800711ac1aa8353019e081c00151dba486204e0ff80428a5301cc39884e3193a14a440987e90fc2161c2e68b65295a2fb6a5790088b9b1cf439f88c305d615b42c7858d29aa1d8c8c38a092b7a476c642810b248514a6294807309c6327439f873d0b0e230c17580730e7a14a42c388c309c61cfc2b68d470bea163c2c683da8adb15b45f6900887b70e2c3a39187166a29c455a8af117322e2450484992362358c11c8c8501fa04bc08585b706ae0f6c4d482070ed617328d8c4991ada102c1e886c113c2279c69a8ce7129624d44888d791ef601743d89048a30f0f442058a6119aa2e12530c4991b01230e5af8b5d16b62d8c359917c8a5301cc398873d14ea2ae45bc8af516ca2ed4a568587295e29844d48ced19ce272c51c8f45230d138e03987310e7a138c5b38bc117962dec5e783d12bba11aca7744e380e6138c39894b90e7a14a45b68bdd1702546478a8a3913c634148d84529918601cc43d85810a514686a7887a52afd230e2c088c29fdb25444f08a370b96345411c84052419230e46180730e621cf47f68bc1176e2f2c5c68b7b179e1db423593d511362b2a7f6c0730e62230c271873d2a2214a45ea8b81178e5694a8c8d15147228dc4f18ce71e26161c06a452980e61cc4271873d0b0e14a471d8b7d17062de42b6923717da3b9271dd4b91c762f245cd91c3295e41ca71dc46b1c763fb45cf8bb90c4a45f632b8eac9fdb1db43d2952b1fda28acab888289c7752dc6698fee8a5352e45c48b8516ba29945728aa916e22e2c5ca91170cae22047a08a370a5249fa461c58100e61cc439e88c316ce2f045e58b8d16f62f3c2359562918701cc39884e30e7e1cf42c386a78d2252e498c86a717462f745ea8a85160a2e045e384992a3211ac46187010ede1dc44f08ccb22fa) (q (ReplayFast.packedGroup 6 0x573c5c68be316ce04f44d1886f034e206c5a8837120910de6826922906f204f44d1939b11d62d8c5af8b6f0cae46844be95ae91d7268c09e8379209a4e6c914838b103e17d408b93c511d629c45788b99177e2ddc5dc91a109321e949c28a39227658441968ced0ee61dd430f805d0b6e224433088cf020923ae30a88eb174a4b24b0848eb934618549ed901723422a245848b8317ae2d0467b84990d9228ac51291231ea233b44f1951f065a4d2c64888eaa78b2e245c28b9516e2102c530539b8f021bc43799551045e089c9e6504d86f248a49a9813d134641329a9cb630d662d7c5b796170cae28ac67695aea09b0f4417590b90732045c40f808b26a629c455a8b9918162d345df8b77270a1e043798833040e41329c2cbbf23422ee48548a36a6a71854b0b8a25197e28ac7a8934b08b61bc43c091a117ae290c5ac408b87a22e245c28b95168e4f1c20586570c3618640458a41211e0b0c51b89472ab54bbe3c086f10de655441158221279947ae1c593db0b1e16348f58c5ea453268c1bc9228a09b126449e8ced12660d2402e85b70d961b3406b81af209945e624c96172c4a28ac22e8f5119da166402e85b7035e45e2914cf0310de40bc2fa43a38dea116c9a541a7934621bc1d181a6a42f1b2492b51f9844e317a8c3d5511b975734545876695d70e6440d437993460de45758dcb06f12bae2f88aea86f30de409e918723632d745b186b316be2dbc5a18657112a3224588518786f204f44d182eb217217c414351239456289465f91a117ae44163648932a17343d48829123181642e2891c61522461e04378845b2c4942e61e88a71156a2bc45a690b9177d448e30a9617230e28943648cbf29e22f5a882cb1b162e2c9c30a93c4a1eb2e245c28b95168e2c5420591a720f22902834c39720b53d961c5905b1ec9412600890832c4931261cc905a933f18444cf43799346314c781886f0f8e1f142f888632796069e437886318a61f143e389a31ab653dca3a842326b6485c9238015064a312209ec58706f22e4c5b681a7134641245d18bc7179e21ec09e8b811d020c946ad8b569d031b04834413d90f617ac411813d1d0141261bc81a710e2217c89986e89bb7207c2f78f649b970e2c7b243db87a20c941ed4cf390e2206266ac48f0ac21392353cb5116722c7c0118b7a86f3069c43d89a306f2175440c4379834e448c1bc887b13460e2c1c783910d4e2d945a18b2b1622008c6c18b5a8d4f448ca198391071e0e2c0d3837907a21a9c5e08b5116722c7c192802327362dec22d85eb21e91a9e891838b07a20e3c1bc86a714ea2ae457a8a9b169e2cdc1929121127224c4a5c8c9d1792569c1ed46a7834e21ec4d188190d82448c1c583d1071e069c1bc86910d4e35946ed46a7a2460e3c0d385eb07160f441c8837906e221ec40289a31b9633cc3538a59153a2b645878b4516b22ca43a38499081635b49a991b119aa260c4c096630c3e18748248d989b9721ec3288c9d2266108421194f7220a55a4a3a935b002a278403890a8827b21ec2bd8dcb0d6a04f492484ed089e5662740c87b0af61af435a81932a7e078c04e809b1d021ffc3fe87870fad0de65ae83d117162e341b8838b071e2d1c9c28b2f064a269c5ca876d193a2e3a011c3790045448e0d389a310f6206a85cc40b07b541a6891922899e70c941e8827b0d820c9483480dd19e60d12834c325164e2a545688b13162e102c84089e324513aae8c79069075d38ee2c38f64834f069c437913318a61ba40d3886f1346206c1c581a710de268c40d8371193a52e471d8bb517122d8c5db8bb918162d341e8876d161624c459a899b144a24e41cc95e1106216541a24e3b834e21bc431913318a61f1c4d1881b193a52e41598a2b1ea238ec1c8842326b64d249234e3b944a2d7473e8b4691872e2c62c8b8e834f161c0d3837117c6230c5de8a71156a2bc45da8b63177e1b04205838b169a302c49990809187230c5b68bc717ba53043609015146e40d41c58b5691870e2ca588615071e0baca4691f8834f161c0d343db86ea037416bd0b92101069e4618bb7177e2ed43608bbd16c62e245788ab514e22e640d38b4d181640d44998a37145655fc8ef901517ea35e44d087b10cc23aaa0d3c9a31eca207c4618bbd176a2e245db8bbf0be22ddc71d858d176e1b045de8b89173217c45bb800308d612645b1840b07a2163c0d38a091ef60f6c3d1821f05ae06541ab4cd58d8233dcb08900914561ebc3d886611ea224cc45b859706560cb497748c38b0e230c5f1d5cf17c5230e66a88c316da2f1c5ee94c116ae1b04a55d015206a28da461ccd5134652ac461881ea96352ac5ae8b8b170a2d1c192840b0d8240ac52054ab96de2e545e48b59064a18546ff86c124ad230ea488615118617c49d186c1230e52345a1549196ba2e2c5c293c707a2195c30d8619211e1de40454cd599aa2f3c5e895cf2bf24f045128cbf1482161c5ce4cd58b0e33545b68a8515922c145c98bc717ba2e8ca6095a50d82405451c8a37147a3d446768933128e2734810808f0b660cac196901d01fa127c2508cfd190a222c443830d11c622ac2129177079a06741d88293116d33564d18cd50d6655c4a5686150c3618645ca865707a2423c3bc881f011729945728067133222bc4958b952ae2195c80a8a3f113a) (ReplayFast.packedGroup 6 0x29743a3882502062d9437986f1040e116c1a18e8d0b2d040e91493f5000e040c3694e0b881a1ec44294d95817a21fc1d28ec90f06268c5f28d95169a2efc1bb880b1a4220ca6cacd9516922d646e0c6571b8136561bb880b142a348469e8e29040e4fa44198bd10d821bcc5e44be595022b145e68b9117762e845aa8bdb2bee0c941e5840b202a28e451b8a3d19da24cc4a389cd12c61b2c366954f203a45dc89f9032874b21fc05e83a516ce2dac5b18b5f16d22d0c6e18a13197e35d45f28b6e9aeb195c7ca4be590d6310c42f926f0f8e4f2a1d2c87f017a41245f28d7516a2296454e8b5316921b246c18b5905d6498c205865704be3c548318a39146e28fc195832d19da348445a889d12c616cc72b84a1093e390400688cb124e264c0828e43010e074414a83a5063610ea6c1cc4326b649ba6bacbe506ee202c5098cbf1aea102c80a958729e135d605e89a3064a2fa4a9a94b910d6363a5f2c0bd179a2d545e983250d92252c51b89292b462f6a494c0bd11f321ac5ff926e90ff02f44d190b511f21d1c43f884710fa24a45f28bbb177a2d341bb8c3d1a42360a5f2c40b17ca2f645d18b571b2a370a5f2c8470c2a585c5f69009145657dc6908dc292532e445c98b891c260f442058c2091f302f485a8d7523d6382c5f18be5234228dc6738ff311f2302c9c248f988163acca9c842716ad21fe3a388f9022e02f4709892917762ef45388ab515e22edc5a68c0b06ee0f4461e92a117d228543658ce71a7a37fc6bc8e29068a187416680d7228621fa4dec78129a924a64948b5516ae1854adb49298e8e268c19283cb242e0ddc4058929142a2f3c5428ac9160a34d46658d3d1c520d14870820701ae48a44de8bc6a45340849fa90af1b25485e19289a3179a2f6430a93032c4a28ac22d89330d8241745e24e1397222e4c5328ae517122d1c1bb83d11b860c945138a1519ce34f44a38dff238a0d0c1a28619059a224471088e3118e245c70980e3241302e414e51eb91f202f4a9a8e0b216b2dac5b686b31c362d0a705c0bd17ca382c824cbbb176e2ee45a68c0b2a65382e4d18eb316aa2d5c5a486152c2e5894515845b1ea233b469085991016033c1b89019009e382c211935b0f8a15c4274848f0aa616dc07e8141287e07940c9860e9c17219c1b487c70f8a382a759c3251d660ddc4948bcf28262f52759c325179a2f645e9921726052f965c88b8d2c422d1a47cc0bd20922f946ba87b9216a2e445c98b89162a0f4447c8c2097cb2dac5ae8be50d662c447598b429aeb35d485ad0b517762ef45a68c0b187e2c6a85ad20923d62d545ab8e570c2a42d26bacb91168e2c54a748d74a3d70c948f5520996462c94aa18b0ea3d72c1c1e592b517b12796b068b7713ca2d128d6cb77168a469c58951898f12461e37891870de544163c484fd0de53d562c680409b9f163c2c68dcf10260884aa04e51a972252a6e7c58d18bd300e11786f2862718ac1899104850339445e440bd980602f44d1887526c60a0482886110c56373c7aa934f205e4f5a140c0bd26c621d4140862b220b39ac41e8f6b277e3402140c0bd134643c42c38280a1e321d46c74281980602f443a89a3205e0a0431b8c1d1a0220fc16e87f70aa21f5c2c7809b06220c3c08a836e9b9f18d431b8c1d1a0220fc16e854b8ffe15442be428190ea20f44208d010f3216340c5881b1032122c30789fb0bea373c2a9854b050213a2601c0bd180621a4431831113463b249b1913310360dc4817935b28ea108ca7b9247002a4f2452b8071141a03744ff83cb0d920d14841ce7d1271363e4b787931b1d413667b932b231141268248b949f5f2d745c68b89162a2e545c7911707a2102c78a81d71c1a28fc1bf889d165e10ec1168faea0932d645ee8b6f177e51f459350319bfa2c6a05ec58701793a8e75194989ef708b44ec4f65844e4c226edc52f0de104f62f89208817b268c05e8ddb0279069e43d8d5a827b069c5b68b5707960c945c98bcf017a04f44d1887b269e290c40c8b3f164a17ac8908a5112722f5436489309e634bbc52848eb8bde23aa0d3c0bd1346069c6edc38b1bb5360e20583d112be28ac51c84371b52213418a876b24692aae06e8f51127a38bc841834a948717bc8dc46e98d762aac30741a7817a1a4409e89a310f6069c1bc902f269e206c1b88a5114861ba45b38a79157a2be45c68b5117a20f6c58f4a43970a2d7c5348ae9155a2d245d283db162d1ba63748add15422dbc5ad8b6916222cac15c8499008e1b246b68af31e620ea44f386611ef6326c206874c8dd30f443748a4294a31e0437886f32aa246b2374c3d10dd229445a28b5916a6498c24c840b0d923dec1d44a51864a37f449c893d12621b245eb95152c891ba65878b27064a102c3744a4394ca2b945548b9516e22d1c58a8b2f0816420424c8047127a261426590831e0923ae1cc882287b7102c1ed46e9961e2c9c5288a9515a22c84882908086f321ec6c141a790f6268c3288c9d18a63c0c89987c70bde108ca7b935b28ea40c492393c9002a283403889ff1bfa24e45218a56817b04f405e89a31eca47aa05ec1a717262e8c5e78bbd15922a145b6813d0daa2d5c192837917ba5304ad29015147228dc8218ced1266251c30b808f0d961b3489b80bd21e10de60d38c5310de1f1437441a786f2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x40a44d3c9a71801022e081808b16ce194c883911ba9562f42883c6810cfe295c878c4211801439e70b8b26a053005400c9028980321bc600503b871e08727cfc5f1009e1d0c805868d038a06ec7cf5031802a006400b89f4a053005c506427b8e864d0a045c1030116194c13d8b5f16da2d7443a8e8116ca40c48738b11207656bc5ad89a908d63ab469a9028a1cf2d8c5ae8b5f16de49e443a8add14ba2a8406e8375112a075c308905110820ae45b483c9109635b47068a39269e103c20689d71ea22cac5679106a0632db433f86810d3e4f224d3c78129f109ee08189a70116194c198827b05d61cfc81890e510ea40ba872d4ab17b940c619889b11da70bac6b2c875269d26c6a1e8bbc84f7040c4d3808b0cfe1a04437827b0e623a0440d83911da509ee081808b134e0c94329833104f639648728aeb13622e6c5b983cb1ac926c6329808b064a269c33f868121ca0c941e5903115722ed40b28b7914ea2bd459b9279135226b44d8849906e6332c69e8da7187622741a18b0323a21c1c8258e21263609949e788b2a06321bc81886110c6a18dc60e8ead0afa34045968e63148e0b7449f87fb1876439a818c331107a4144818876b13a64e5c2359592a1cb2e8c5c083bd8932229a13dc86f0d0219fc3298ed310de0c941e590e521e217d4781881d0e7e0dc413d83bd02ca2c744d48d3d1bf90ef67ec83bd26ca24e2872cb9928aa2c5c531840521c943c6192886f0e7a206c1b8827b09820f2c7ce83bd166e2c748419120877b0f2c1928fd9127225044858cd7139a16ccaec84a1206218441de902126f540c6198883d20a21dac585911a9fb30f2c1928dfd148e2c327cec86f269d3b4e1928bbd164a3af41e590e50f8e3b4a7b6c2dd0ff5269e0458b93134e21d4198934f05d5269e4d38e818e6243c24d3cb850ca62e2c4d38e5916e212645758b2f148e366449c4aeb90ea1cfc5754e598e7a17c478149a790ea0f2c5c48325162a0dd40eb934f165e269c523876b128220f44e68f9c81172094198808b16c61acc3af9353236252323afc67f0d0221bc93093c88117194c192808b0ebe24cc8248a39202a2efa616c8252ae240245d2475f864a194c5ca8269a0564052045c08b0cfe1a04134886f0f7221843af83a9064a24c48248a251272054c5da8bf5148e0c0c3b58b350e7e1fda3afc3d1064a24c48248939206109a643787b904d221821d4cf6d0ebd09a63dc8ec1267e51d4898408b864a2094329833104d2448c7f982b305d61cc485c8399011630b47f3408b904a0c9489182b306620bac0458fe684d3194c43782690e623c0c192882506620ea46169571283930b61e88325126241244538939093237f461643a98e62206c1b88325170a39648178aa914ca2e2457283d1162a075c9a7913507522cbc30d86192402450a72cc49f114d0ea65c483d1128234f449e89cd12ba28ac350843f17ea158418a8e5884d30c9441292570565040e08180bd179a09a41d486c11d010ea60818269017a0ea4740ccc31789345e51b8f148753040c13480bd16d62e845c88bcd02aa0ea2419c40b17b50ea631583cb064a21e4740893116fe24e42bd8dfd0d6a17b45914269817a0ea45ec80bd179a1b245e986cd0d961b0405e8bc516d6040c5d08b91179a2b145808a8102aa1e041348bdb1ada20cc7a8893d1fb2345c06f861f0b31345e1e5832517fe1874b08912720121ec43308d169fb31e0405e8b6b02aa040c1348bdb106624f45c88b0115022b141ed8b23137a0c9419882bb1606516459e84bf1e623cf62f6857b1fb12ffe71088ab181a23fc06b834506920dcc10c42698f0221cc3dc88650fea1d84134857b2aa124a65ff8862875302f45ec80bd16d60f2c5c88ba1064a24c4512882b0ed624cc0818bcd06620ea45ed840b1e7a54e21d4c3cb064a24c45128cf70c2224e46fe8b23129626a43488ac51602211c4948b7f00ba252c4d484990b6e06bc4978c3b19220ea438382fb1c5524a62bd85ed280d040e05e8bcd12521b245e986c117762dac5628a8117422e440aa833102062dfc8c4861522f124a605e8bbb17222dac82480bd066224a45ec518997b246245e24929817a2dac4948be4a5df00f497752c7904a4b1a454c7ad11514e9e00d93a6a7171a440024859838e2162995c73327a1283e3e48a0f005e357c42f868526554e1643c83f714de507a995c0b10e36046c184876929f2149c9de52efa08a59b21dac54907693a268228e888d2f029c34b52c78b26566a95fc37528f14ace05492bea1cb0dd4872502d807a40b2604c075181135b62508d6c90b3026c42c52a180f24f8293cc61724f13a5e1888e969bbf01e46ef525d8d92522291ad46b028948a639393eea0db1f4483652178d9a53228f5c3252b7d34a63388d28823b0dec08e501b84b6406a287c66b25650e7e287839ea343027c9dd50b58a1e4b1a647c5c324b911462288c8e80d30b940345049864a185492b8dfe9d6710240e892f49ceb029c054843e9c271e24379469783a21a5ca424d958cb2074434e487f831654744fd43a581ae40849fa820d1cea4e2a081c0bd134621fc1d28ec90f06365452e8add16ce2dac5ae8b6316be2d0c5b78dc30cae0ddc50a8a13143a34d46658d3d197e242c4e689630b6640742508e0b02060c9c1948a41081e38da081caa115ba) (ReplayFast.packedGroup 6 0x1b245e28bd30bfe2f6430a85290b1e33dc329858d145605545038f51044e0e8a2ffc78909fa429c88244e18572040c5aa84e117b2173643583f7183a4d6473044e182060ae45c88b6b17422eec5aa8bcd158a2a044128af90c2a33dc32986550cb228ac51781551ea2278c49989cd26961664196832b08b6033c2708bc50bfe41742e645ff88b62c045408ba117220e1c2ff8b3d16fe1264aa945ff97760e241c38b230bee01440eb84ef0ac21a8a2e6d4991eca49fca85840127b221fa270c61519ee28bc4e68a2b1ea22894810846b08ca344446089950ace1a8c0eb81d501c10ae608182b916a202f49b18be30cfe1a042e642b98572040c36086c909c22d0c5b28b690e620e2c2ff939a89c30ae408184e08a531b3436586c107a218544168a2b145e3d4467689cd269634242cc805d239a16d434d80b7256240fa270c6c1017a194c2948ac71ed21d7c9b184e111461cc41c5920d1eca4f6c12e48a3978e2f24a848bb48ebf2d1c4518e811edd14a636480bd0cfe1a042e68f6f16a6269c8bf42b9817a194c08182b9176e2e745b38b510a522b1c5e88f69202a28e46768e7112c514a65a880bd0cfe1a0452b838b08424664a1b42b9817a040c15c8b4307162d7c5ae8b6326c62db4359875f158e2dbc7b48cfd01fa258c5f289a88573040c29482b897cb332c6738ea295f3185467b8a2b145e3d446768933139a34249a58599239a452c196832b203a1a7460681d71182038256dc85b1dfa5822294c0bd0a522b6c9b18ed295b72b1c7b48653114633f407e81c51e6e153c2ae8adb17462ef45ee95a51afa023a56dccfd01fa48341c58c2d15b616d44d48ce722ea126472f4adb81fa1cf440f85f10b6a4e3c4d481ff19ce09746d4827926d9228e5ac8b4d16ae18545f64529817a1a0433f85290b9b43c479b80a3190914a68bf935b18010ae60818b4705724d8c270cb89017a17345c5873109c24e6c3c089bd0de21bcc915868d090211e4113822f0a5207140dd809500f60e5c2f880e7028913863988b9317120e2c40f93c520b614a47d7822d09c22b6c79c45cd97260f445ca80bd0ca6405451b8ce717121b54a48838b263220ac3b58d47103e1f842e645ffa0b638ea15cc0bd0d0219fc814838b08424664a8941038116040c15c866b16d62e445e686530bfe1b0436586cd178a330c5ed840b07960c945628b0115022f648479009202a147c30f8a39146e24f46738947231e2ffa2ffd4ab17b50ae60458bcd05721b245e986c1178a2dac5c88ba10206194c1988be50cfe1a0475787d10bfe2eec8168bd88bff1e24ade858f2b8a516450342b981162e445dd8b6b02060cc45f2904917b23abc3e3886b114507ee2ff8a628117040c329808b0cda19a433582b903f62d9c9e486c10d922d945b483310adb15b479841fb83f618ac43b8e8120a252e20fdc8010cd619a433686910ca607ec6f88a7915f2295c5e88bcf05d257e4804908f109e187430f8a3719ce251c8c7955b115e247c56b4df18ca619ac19886c10d9237c4798d0e5220e1cc47989515173e43d45be5107ab4e2e6c5bc90f5ac3a213a872cbc917ae1cc47984df18ca61a4433581fb0cd219b46f850b98bd6409e1c788229be317ac36486c1066221ec39e88231be2409c85c876b0f02423c5ea50b98bd621ec39e88230af636f43ff86f3002e0b6c13e8230a04f1b045e38af5157229d41ed8a9a9be3517c5e48bd70adb1e046de42b98206022c33586530572446c5b342b98206022c33586690cda194c2b68b5f27922dbc5ae83311be218ac43b883d10820b941fd8191204e2d6c3b58b5d1d021e0c5b282b91fe9409e43b90329be30ba456e8a5d15422db46f88b5b093201744538d6d135233b41938329199628e4233884f1f2a103c4498bef1326390427b845d125937c65b682e915ba29746de876b17ea28ac5128933197e0c9c194884f081e38dc6cc456d8206022c33586530ada21dc3158841066220f417283fb03221dac1928e810f06409c8198df1174a2dcc5cd92c9081611ac42a952b147137c6401894b126a28dc02e8b83246e37c2819c5eb2475409e5c58b0b269e2cba2b6c103011619ac334866d0ca60c942b6826917493e7e6fe8b268adb0c9487288031262252c49a8a25146e01746d495e90ed636f42b64eab99122c9a6dec87b0e7a15ec6de49b1860a1ffa2b6d01517050ea66fe8b1c83f70c945728a65172a2e4c1e590090816423c80a851f146e339c4a38eaa8117040c329808b10020ea455e8bb7171a29e45ce8b670ada0f2c89a8bd12bf2405493c8a39146e33b44a389630b660ebc1d6844b227e45dc0fd90328adb0ea45ce8b8d0ca62f3c9528bb714f237fc51591c1205a3d4467685b30a72409a1d4c3a90d921b04198856d16ca2da4740873123623cc22b6c3a90d921b0440083310ada3a0443a934f2cbd15b619890f505d61cfc4d88f9f0ada3cc48918bd526062ee22b6cbc7179252b42b68bb493630cc49d190b9136143d65ae8b8517122e5417590f508163e7c5308b70a05b0cc430a96172c4a4704515802b1ea233b481685b28753441c340867f226a1b243608801226243c41d44f5d8ffa3d743fb43a990de005400c801713fe0ea44da513590de3a04a5c87b920a21e0cabe8860a26343c4890c153248e2c1c75e51078d0219fc36094e91716)) (q (ReplayFast.packedGroup 6 0x2c1404794c1164a572459f8731020203fc2d9914b08b612846e4905d29d9306e4028103183601c4616873110de40ba616c805020601c45038a0b1ea208746848c5716362ef43988c2c98af281c46a8c57164a34ec4378ef7226603f475e841b02ce274262bc9e31ea218549a4934b224e2b44586845b0e6234ec437910320ba44cc59092470d9249740ce96469417282c03849af991226ba624cdff144a32fc4408b831a0e2f5a616c3e106ea2aaa614c61526921d7c5934c1b9a7621bc899917f17db1a04563c41f10c508760388805020608745c64a0b8e7240ec1cc8c491b9d281e434896fa1be25bca02421d968e2e247408b930bfe2e5432b821d145628e46ff8881222e16345f1858f248908762ff821d0f46445c3c089bd252e1d843b19029136b163c270421d971217fc5ca8e8117260f841ce8881146e28fc67388b5113a37fc5fa8fbd0c32087459789e319da195c5728a650daa01744da8b71063232245108b14843b17fc5ca8ced0cae01745b8838f191208724dac8af00ce247c4fb89930ef61b24a108af321860bcc24f8e428bff34ec43791330bfe40a43408862934f074435048a39dee47b42da487f807a00e401d924c8ebf37fc6cb88808d2f1a5c0b48c1a8e87059c7cd8e66850f17c43a182868d2f1f44157906d0a0e1da2319c5050f9e282a2ffc41d229115c652684a480e320140818071027b21d431992d880e3201408180710d2e04f456c8a5916a22d245a38b4d169e2d5c5ac921b11022fb49b3413d8d2e01c409e8bc717262ef45d194c124f22f3c3608b0515922a145ee8537100a040c4da86130b1e30a4a8c8bd51096418c51c8a37064e0ca467688b510fd04f609e9571140e2e1209ec071134e1a5c451813d176a52bca568dff112a28ac58e8f5119da4d2c0b285b308b61cf42b885f1091e139209ec537013a2014081875f176e1b041f08ac70b1e30a42ff8bb90f4a1db472a8c571fea28ac2788b7713ae3b4459a8653071e18443078fa502c2079409e821c985314143dd858d18ba02623afc6151bfe28ac5128f51242a32fc3af48a380e2269c34b880502062e345c588a317db14143dd8a0b98ba54724e8c3691dda0dba34bc071100a040c34b8ad914b22d445a48b47169a2d3c5ab8b592436290444084050f464d9c2c790070b1a274234bc0710d2e2f1c5c98bbd1746530493c8bcf17ba201408189b50b1e2fb451c8d7517aa2f8c2c68a0a97db163c5c986130d822e8c5828ac9150a3d4449e8ced242a24cc04785b3065203f424f8c0d1c421634505950306d20dc41c8833b0b2a57224dad4c1177a2e8ca158ead07220ae45c04697936a1a5cab88a0797322e6c6ff8a2b1ea24d2458b8391057230bc5b94697936a01c44d38697176a52bca5688951bfe2c745158a2f1ea233b44e6934b02ca16cc34d845b0e7a17c466a4697900a040c34b8bb72b9e37fc5158a251ea2485465f8cfb0ebf4d2c8938a4108d610343af46978d2e0f845038bb90b1a2b1c2c792450562540c1e3900702ce525a5f1c84f109610143d19006958f37fc5158f511c2e2c6c1c882b9185e2dda503c7a50eda39544f58a2b144a0a3c4eb8cbf1da2213459a8405078e059ca9146978cae18546ff8a2b144a28bc7a88ced242a32fc4e688bd224e382c34d86970d3926d603889a7100a040c5c28b8d17122e2c451858d136a28dc6738bf51bfe1dac2c78eef248926d65208881080a1e8c2c790071419269e5e48b95177e18546ff8a2b1ea252dc9a4846b164e2e0c1c882b98be24642038c805020634ec43791330572194c340955922fe3af400a8a572052005ca2a89b500e2491475691211cb240c215cc86f1a76218c20f917f05723af243fc5b3093e221c4c788ab09ea1dc43a945ff87c217fc5dc887f1f2917fe30a8dff1d5a28942ff8cbf1c15228e5c49117171e0f84440887f9b2e39522ffc6150cae35b42ff832706521d7e32b86151bfe28ac5178f5119da2734810934b1a1247348228c292cd517fe4989063144a581a270c5070562025215cc86f1a76218c64e9507083e52e400a801900e226d44ff92450eda3e5a149c29316860ae405e866b16ba19a432984e116ce2d943608b6f15ba29745af8aa116da17fc5ad805d1d5a26a4676861d1e82339c51c89a10c974b1442745ff8e7a21ec2f5857b10464bb49b0456d8bd628a215cc87b0e62356a149c2b90525138643b83a38716342c71d42b990f64d3c8ed4293817a19ac334866d0ca62d448bf82930d821b247b7856d16a50a4e05e866b16b219b4334917f05d22d245a8865305262b6452c8283147233b402e8b4519120ae45874293817a19ac5ac8b470cda19a48bf8b510ca62d3c1498b570c5621dc41e8e6b0ed63dac172807b03220e8c7fa903316890e8e8289262857333b449985b32752192a149d08f0ed60a0c6de8a3923ba2d120aac6151996339c9b7934a82070ae45dd810316aa2dac5e68ba11722055402495f705261b043648529178a2f4c8828bd885272d545d08bdb009257dc5e68b910816587c80a8a37147233b42d98bbb12c628f44e6901d147e22747a88af917b20a4c3c986f326565812149c49f128e2e445628b0115022f14810894b065a0cac60688871c4223841e6917707620af4149843b03a238da0aac2b91776040c5aa8b6b179a2e845c884e10d82) (ReplayFast.packedGroup 6 0x51742ab86e90c5a54fc6bd87ff1edf0b6c6304f5580e21904270873110f629546ad8a511a163d5420284172a06006400a89ff28be295c818954728a93d562c78293822a447a045c08b05253cc683986a78d4e2f02010c66d0cd216342c78c8f223e1014a81802093eb2f445d28b831fea2f224e1d6272a7d00864ff89f513860084aa38a049e434cdc21c4efd8dea0b8c3784efb87323f9a270c167013610644e883c7245e163c1e0810b2a7e1634b16809509c2080cac4920d00ee100a777c41b10c53bb688b8b8c9da729f45608afd18253a8e53a8ab915ea304a748c31f049e0a2a740d163179d028630a80a103ae484a131c263078937c63ff87f5060a0c8a687c6151a1d373e5c98b2516ae2f1c59f8023170136ee3b68b529a1f51846ff4c499e5a2c3a4f2c9e516b5308e2ec838f1f1529ce5b78b95177e2d64192828094ab0e3c7c64a07882e3bf24d7d55d15e50b961728402918704346dd40718b0e01c23f5c04100860daa3afd1e31c2d000e36080028bff185432b884f18461662222cd0f1f2901c64028103088a1d7c2228b99173a2e14402810300e22e9452a8b9f25921b242ff8ba3135e2e6c9ea876d145a28949b989f1197e2dcc3aa884d051e10142c783c702ce0e2c67e82b9022917fe9b18070888b20140818071135e29549b18445171a2e245c58b8f172617fc5ca8d750716254451b4445900a040c3f5807126c6295422289af100a040c1ce838b1be20e2c50388c3177e2ee47f68bbc9187281ca5c833114e6312430a916b10522f9451589a91ea24734684934b0b32119406780bb152607ac4764445935e01c49b18a552972399c6e78b8d14ca2b945c48b8b172a445c5c78b930cae22043b68ee5147228dc30c861b13ae278c67388b51e2620ac4d088c3079222aca618975040e11143724e6790de3d626e7c071072a4d8c9a7886f1b9e37c65db8bd1179e573c5f289a9146e258c7488a409b9f01c44d78a5526c60e549a7886f140e2014081839d14e6373c5df8bb90f4a3fd45bb82b92075373e4028103073a01c44d78a5526c60e549a7886f14e6281ca5c8331189218544148a2b13ae3d442cc80cf1df60d5a624ca8517ba53045648bd52a32418c6ba8a39146e33b445a89630b661d5405f849f03f223b2539ca0714e62ee43b68bbc94e7281ca5c833114e63fc43b687770ef2185432b8a7d15fa2f94756921b1352272470592ef0b6529ce5428bdd29822c145ea95191ada212c83187710ede28e451b8a3d19da22d44e689630b66407405f849f11563884473898b03f2390a503cbb517922f1c8e18615140e220252ac805020601c453982b1189252543dd801702ce0f1452a930c9afb10640878cfc98931ef415794948c6718cc6248e671069312634b80172a0e1d0a539c0710b1e16345394c358e622f9e4378d5a94171e547c449af935e01c2504c075045e3182503cbe5146d26be398838b1eca26ba4dac57709d126be1c5821d0b1e3d54998421d8e720e549ed413fa61a4c541aa822f01de01ea09bc7892cb604b637b812d0de501c6402810300e204dc5c28b49027e281cab8821c8ebf34ec437913317da515210eca0717460f845cc882d0e6221bc515902f1ea2282a09fc137170a2d245cc8b9d00e22e946be9571174637fc5158f5126922c5c09f87a325921cc462487811f9a2f9c6448486827f2e8c5c28b992ae237fc5158f5126922c5c5128cbf155a2ba4534884b109a197432d840d0b1e2fbc644912716e616342cb802108ba07ac720413780e22014081821d135e2d443af8a07179e573c1f0882d14563d4479087311e0634ec437881b226604dc09f8a570d02107c7c7475f976e2f443af8e81179e573c6ff8a25197e33ec52082fd14d51d7e5e88bb71d022f3cae7875e935f01c44028103135e1e8c50489b5177e34ec4378c5322661a040a949b58f461e945dc8781137a4a5c3b08763136a054a60dd1331d7928264028103135e1e8c5048c4b0cfe1a0469d883581463cdc41a4a09843a20140818071135e3a045048c1b16b22c2456686151b9e28ac5178f5119da27349a59349224e43b46ca845b164e312461a8bd709321ea44ea85b698371e8c3d787b114d64d9c3c089bd252e1d843b189b522fd29ae32b86151bfe22545158a2f1ea233b44e69127239a258c6ca904513a92826402810300e226bc74087a317ba54643c089bd252e1d843b189b51d7926be4d78a39145608740388df1169a20140818a0918362efa504caf1156a29c4402810314d621348ef8405081a2fbc7408bbd0b1e37fc5fa8d790a3e1dac60887750b1a2ee450492e5264939c606f91129cbf48bc15a4df19be2201408187eb883621bc89987eb10c537c64d78a391be222045ac4df1843a26bc6be8a39145622046e7d30317b935f6740807098af0e3c7f34a0b9a7621bc505913326922fb475e4c3599122e0a616c49f186930a64508e210096083c13b4c1b9a7621bc8998bed02a5282e69d886f22662fb492349af843a01c460d89af169a2d643988e8116ae185403549af9416278c10e8071135e2cd43988e8106e62ef41f08c29191229445bb8d07177130a65558b1a935f087460d8071185230b47408ced135d30b67a886152696116c6168c498e624172616c9e319123122614c21d1ea2342460d8a0b00e230a47408ced1ea2))) (q (q (ReplayFast.packedGroup 6 0x5942e68609020607a4127cdf91fe507a62c086530cf61f540b285cd0c12040c4038a151426339c485917500ba3a020b2c67b0faa160432981650206093c30091c10b4e07a497c8625254a185424c86c91816229a300c7d500e61f1c33f886b1eba0c0c531424f970a2e345b8908d168d05963ea867b0ca6160420e933f0c0205945dd8ba1179a2dfc5ec964100ba18547d6882c82cb163c0b241e996922aec6e241658cf61f1c0b2824f232505960b285810c02194c33d87d5083a4cfc0398a151426242c0f4936295772d24ab89165174507a633d865302aa535a0b2c6010cf61f543298165174246c45bf41658b0218043ea94b90ca619ec20e87c70b1e093c80c9193142a286c5098ce719ea242c8e9952102ca07a472680d4849f093c55d4601883a18049ff533f97222e14a748b8d16e22d1c7bf84991b8603f450d8c3b264e1c1a958ca151426339c48585b31fe545264038ce9056537965c88b8f16ba2e2c5978b9307020f44a944a5197222e3c5c5952917251f563ea933f1bca294288fc6810cfe194c4038a13121616d407e8421223d41b685f8c1118f74ac434d43a5874a31ea622c72f229129462c7906c8fab19fc33d86810faa544a304c41d0c11180660e8601188918263048a50a6c72edc5bb805d17314d6e2cc8b88a6b330442038caea6a73ca46d48bc6a6870b6c3fc50778f8e41da99fc72700e54cae12d8dc6a63335eca4552ef8842555a976c38d009e3a428e9cad923a62b52972c04f26c149fe5e38d67179d49a639d94229dfb1c8477e52578d8639f2926c51b0a2a1a6a922cb6d1cfa2d5a91dcbd50d862f1a91bc05109d1434e11790d2a4270e241b445a7ab6e2f3c5ea8b570b4e2db28f6c0550281478e4138436a3b7089437951c1979e2e8c5c08b57211b12648468dc2910b221440351b1979a45ac5ec8b5517ea477451542e3900e07a450a428d86420a3417187f8a3130e4c9ed51798f9245e428384b915c602c4183802f0fd21d8a8bcc7cd157e0c2401751778cfe1a0408d516b97a62f143b68bd8a2c712ac272514984a21c6289fc1d5087144d622a8712a26321bc82951238f7e314a890c6c326ad446e3649434a2270dcc5864adb8cfe1a0456d51078cfe1a0400c51058bca3322649c73719253ffe3928ffea1eb12e43f250ed98be42741188079090d439e129838f21cb3a147c2431390ee0c4a86fd44d15251f363e68768a14f059c20f90449fff1efc9f847d5803e005c25c87d51ffd293e1cb8a4ea0db1f5404b84ab0e25416e06081e4a0931f4c2598712a08b026c72f503b9bca005a774cee910953026b2b83c4827b04f405e87251fc630246f28017038e07147c150338ed6433a7f1c5590aba1c4a72fce5f078d3f8618283010e291a9635286ab10313f06183830b0e293ebe6738bf49f2f439c5ca49c385521e1c3b148eba706270a09ec0bd0e4a3024475813c9f131c443fc4f559fc627ec693c0771fc104f609e80bd0e4a106462742a5854a0f12633c58d0b1e2a9a627c7e50162315438a42578ea64fdc426413d8b1e02f4392813d0f82194438984b304b2026209ec13d017a1c946048de504ae005c3db8167245e0f041e38203189e01dc0cc89fa989f48342014c098b1e02f4392858d154f010c0228716940f115402249f58aae154c73d49c3a1f62df2475c2590ca1205e5ca8b8316b22d04593802317911226a338aa684af1c5412b820309124fc2408cb9b179252bc2d947e58e2e39bc38947d984b254723d0c5570aa61c4a328c7150ab61c5a296c39718cd02f6038852d0cd602f420d86508dd321ec39f88ea8c970e3c503452d8b0e0086038802109c317ac43d8d26874706e435e42e78d921d52045c6690cda3e22010c071100a008404542e5aad22f0a149c6690cda4112010c021082e01c42c780210136027c43d8d0b05250086038887b00420e8c038402180e219040108f970c9614b417287d90fca1f8c3d189c3080a21ec68584e11b9e41142ab87bb0dd252e4308862d2a7e163c0f181150d7a205c1b5933103fe080c17383c90eba2e549348bc885cb01c432080211f2e192c29680710c8221ec68584e1208a15cc17287fb06460b7403a82d310210b962b9864109c221ec6858c090f42313c172881183c60f143028810938701c432080211f2e192c296887b13ea1f8c7d789c31ea927d6038864100423e5c32589f49eab3d542f786b4989f3f04627801f002e12f4ac74c0998123f224fac0710c82163c43d8d0b09c23f9c82281150ae60dbc7aa87fb04ba01a47d1464b8ca619a4336959f002a3af4671801705465154818902914ae517c8488959006a25b43608ead00ba3d0430e89a919da339c51c864a8a5b01c443d8d5b00e219040108f972066373c43d84e110360dc481d8405208a15cca2e87a30f76155c37486110a5a1d744fa8b948a5b5414ab4876d07c214b2822d24719c60a8c8189029004645fa81dc4e110f6163c08a836f13a2097405181611f4615cc172840305ba1ffa819c071205b21ec6854fe786460b4c16e83be9f5f02743a187d69f2f01c47c7c87b269d27d67f889f494a329441e34f8d803e42727aac6bb036a078c0c883c094a3163c155858d012d0086398807110f6342c52a8d5b14a200847aa4f89991e447a7aac07110f6295468587310c8213847aa809f0ae6) (ReplayFast.packedGroup 6 0x36a41968dc515b6127c22d8c2d0e9624b2385cccb1a12339c34b81650b0217dc31286150d6642a43648af102a60cb42118dc510ce127c3d18fbf0e1517de2c08ce70566055485d44bf900e059434b816b0b0207a40d08ba305c62db425f87c510ce101429b8bd5179e1b245de89a3142a286c5098a1d143e2aec66588b5129630ec73e89cd113a0cb419587d90c26185c2fb8a092a3a0adc1138f6506ba081256dc6f5044e5472300c38727b517de3648a1512960cac1968a131cfa339c69a8ac9150a2c145e38d830bee4d4c9c487712ba917de50a88b508ca17dc00689990c011f665648a85160a16642cb8d95019e17dc5e390c1167e0e0492e92af116e445446283cd184203822fbc465001a39044c98bef216a0a5c3d48c50897f05ac34b8ebd084612fc72b8dc3164a3abc5ab44bf82ca1a5c0b5858103d206841718ebd0846218c43387e70f462f3c5ea89a3142a286c55d8ccb18763abc2fb84bf08b626742cb86112bea0dbc11c94f2897f2f545e786c92c32352427241a185c616040b581a117463fcc25f8a2b0f7e348440583811a262cc20d0c16b05c616040d084bf0d2e1efc0b2886708464fc43ec8581229112fe4038a1519ce1c7415941a183d205ac171869702ca1efc43384231d7a1f642c084bf0d2e05943df886708463af48248de51016287c44e8a15199634d45098a1b0a6e10145ea8b6d177a2b245428b0524762f1c5f48cd3064a0cb419586130c2e2b6c59f88bf217e38844558d11118a1194565859b0ed603848a98315062e1fe45f7856103412b6e56d951c9bcb0e0c1bb8381164a2d5c59f8d5915b60422669cb6d177a2b245428b0510162fa450a8a1b1426287c1958ccb19ce22748108597255e11ac23291751a22393471088bf167d12fe5ea8b6d177a2b245428b05100e285450d8a131996339c6d387270e3a1ca48ba923b178e2cfc747894b1cfa334c23588bf065a574c2cd88ab04ce231446c804701c107a60b582e30b0205945328ae515522e245c28b93171e2d7425f89a3171a53a49c386190c3637940f4838306ee0e0458a8b4723122cba0f4c3d11016289c0f4877526b24b0a6f2d149172512fe2c0869702ca1efc4338423205212fc6f287d98fb24ec26f2cd131bc912fe38e87291bc90b8e2c0816b0d2e0594625841b0f46218c3f087bf0f8a20d4853816711f2007c1e383c91eaa0fbc25f820104063abc63085fd0bee52e41718371070e202c0288a1514363a946658ce718765864963944f0b2e11ac74a48f982ce107c1e0416b82d6059447c416b8d2e05940b5926f1886108ca7b9475002a27fa0b5d06d02ca310c0b54d83900e285469a8e690d92252c195832d143e227450d8c3b19960e0445f92af00ce2664300925d22291806509890b0cb24c3c0d0416b82d61b240b286970c0217346c1926f08464fa49e44601883649ba0b5c16502d621ac2e680731b0618046e15077888636da16ac2d5056933662508cd8a0db059479a4fad81b61662669d02119a639a20d0ca1d139a284c48586590b6a06843504eb384a65112757c10b2425394601e80390b6e2ab2726c25327e5336632a85b2980300f401c92dd15590a8e00a8019002e4f24151917f24ae27fa5f9c46b1d1e36dc1038af9819e4c2a56dc24d0ca1215e2358db68fcb2dfc2358bc48fab2e245f98bb48d3f18442cc469782ca41da33fcc61045601ea33dc3cd182114a636188a682cb160433f868102ca14a47ff80bc8b4f1c7c3f245298d0219fc0b28017220e00544b68959006a054c33d94550b0240a43298eaf0b4e295c34f8ebd106a4f24294869715f11a7e0b2867f0d02169c52b8eaf002e441c00a896d12b200d40a9867b28aa16048148653106a4f242e6917f0d2f0c9493c8dc306ee0f2c50a8a13143a287c75992b5199634f448589cd113a0d142da85b301ae12844ea8105080e232c982906c8c1345fc66c8ce28b4f0594340867f1e6e45dc42b885d27b907ee01c89d482cb160433d85a703f6059434b8103049e160433d85a702ca1a5c88f810283f707ec0b245a78cf605943e886810cfe4cac12d91790e2907ee3e8886b03f5059633f85810f8e059405e8c0110de1c9418683031a961c647ae84d71bad059633d86530b021f5403981650c12040c2d38b990d3e55c47f98ea714562c5c690880b07024bb459845a78faa19ec2c086090206059403986530d3e169c56d8807066228545098a1d2562339c48589cd1d0216d4aec8e4d17722da45ea852915f1393624f84a11996342401e8ce705d21b244a580bf1b8a393430a934b105a493430a901d1b2a22cc1f18e209c9b02fc07e82e916da0cac2108e3706d204041c48b249b8b2d8c5de90bb1b520cac6bc861d2c852b6e5328ae515522e245c794e9171a2d745c981e910160e041c18b2f25da2c520f4ca1514263484673890b1e8a36a43ba87731c42252c2d9832d065607a22d3c5810d3e1f5433d860902061f1c32985a71576464c405837115b6497a55dca151426339c7408abb17722d4c9818bd495771b249228abb1b1f1854b0b4abb969a39f45b14601942a2d445b383251b1e3942171cae5171e53a45c982e31715169e5328ae515522e245c794e9171a2d1c5c983e106ee370c5138a131a421dd43b9890b1e8a388449885b306520c9c0f4c49f181905963ea85810cf6)) (q (ReplayFast.packedGroup 6 0x3022d3c5830199134e3928d5a88032c5c74d8b98819b1c946ad8e810e4a2a9c10e8a0910ea21ec2c280c7019603346bd807b0de212046c2838b0bea0d547648d7d0801033643d88750e4a2a9c2c2858f140a3a0443790130196031c10e8077019a05ac3f585a70f461f6c378838b1afa33f42438355080a41a41e48bb310a228f451f89cd113a1a74269901703ae2c52269cb25167e55245b640cd90f621d43928aa70b0a163c74080cd0196031c10e84d31d061c44764882f1ca53b261cb8a4f20b647b2417c64703ce066c1a691bf288e17d2269c48f10f621d43928aa70b0a163c5028e8110de404c06580c7013a12e46c2838b19fa134c1aa8405125a0f243b58bb3109e28e451b8ced19ce16cc4178ba29d2b027c1914e838e2a19443e180148b4f05ac3e085a69d031c942c58aa69cdf02b409540c18e4a1bc43e187c12456282423c847d0032015403d8d850716030473785891d0539be0858e948fd705ac3e087250e2e39bc74087bf0f4641045048bbf1b0a0e2c6ad82591cca1f6c37895b90fd611e423e8e8300aa01ec0edc10b03b63a5607781408fd7116c5de838b0fd6043c6be8cfd2afe28e47a885a31712165c30894fb1e2d3a0e2c184790be93a067ac87db245539ae33886b49c3f48bc77883c095d7570c03d460d8c1a13043358b9517923d4470f8bbf1cd6084c5758b409cd73d445e48b95098219ac70f8bbf1cd6275c6354aeb8b36165c06e8615164e2bac5ee4e6b8d86165c5eb86110c2a3b645ee4e1f9c3e13043358b95179224f44eb8e6b0dd22d041b98213244231aa735cf511c5e2c9a726c0bd1765387e1f083cb17ba19045b74e03821a53d26f2c22f00f537160ff941a8757094c1d547e789de15fc2c287e7250a481a6c1c93d172a37f41928d5d906a2dba6a4cdd3063203646084cd38926125c5f84c478b12204c1a942d787c20b5a60dc0692849303e39690e6825f04bc9068def15252fb6271859a95b71e842854ac3886e10e418b8e1e9577071434449d5912625fc2da85b313aa002425245298a522f5a346c4ab08f213a2344c68902061a32324c5330c91288e5028598942f201c5ec4a059e2e2ec24ffc21f04960a224d1c317080e454a49ac37d0652380a496c7210de124a605d817f180d23e62c185851409052e07a83970bd24fac0a5486786460bfc18183be860b220c378809f060a219c3fa48838de215443ff886789b6425a41ac13d17651fbe52f859a8fdb02f45b047e582062d82292c78d0dee08bc11393cd0a4a01ea3a5c879259919ae5ca91e917910a8e3f28b9082070a8c081866b0b02448c05e42a385461d2c7da81028f0f1e1c55987f68c133cdc05186088bef3e6421085f68fb31c8c91547978c3a3042151c1030cd60a8c3a589288d030c946fe42a38e9644cc2c3874b0f2e0a8c340850e85470a8c3ec874b0f2e040c33587ed0d02217c43193c90032028c79b8015002e515452b87a3080a0f444b68959006a446c1b5837110162fa45138a1b1c6a0cb419585cd187630b444347ed8e96040c3358f328fb31d2c081866b1ddd17363b987751155143e00c8015002e27fa1dcc1d908790a8e3cb874b05461a0460d42a38fb21e5c08183b92512330c2e682a317f50ee63ec8797106a040c33588630c56143c2ab94e3077239aa3ecc1030cd6218c31581bf29f6311cac44797820619ac3a5842110c51d2e43981028d031a0450b463389ae1c620b2c01921e9040e08181650c66285a385d53d15851a5e22a84b8820718cc0818581017a1a5c0b28d5d1ffd18ce4378102897f21bc43144bd926a16da081c58702050e963cb87f882d71c74389410382ca16040b584bf074a040c3e4885f0fb205ac25f81650b020e9408186970bed0e9625f816b0e8e160434b81650c661d2c3e7850510be16344de87d90b1e50e4784870b0ed61fbc3f68fd7097a220c4058a1519ce3fcc1d28da910cd220e1b890191d06490a433c6b31bf50e965c98b05150a2b245de8bcf16da2f1c1d28b568e1714143e7809d0ed23e44545858f2a7a1c2a1d2c8071426242c50d8c3b142a34f46658d35143a1b041bb832507960e923ecc50518b6220c55f8ad30e291d2e0b2869702d6160431984bf1e021634a7b842314450e968d183a51c511c2e60794e28c6705ac0b28ec88bef3e643e48423023512fe0b586970c65093e36192ba834305441d9416b82d61a5c0b285810342093c5e6810318961f14abc84bf02ce3d5447c44bf97b22f4c2c08b911776185434b81652af2429c0b3841f11f20f1c1e483ef051e08044168a2d17da219c4f887e10f460b9c630916a849f059434b858102d606845dd8bd9172218542fb824f097e2dac67b8a2b1ea2165c22d84232af21c2c38e8ada8e17108c91487e4849f05940b585f7080a16040d08ba117762e445ec86150d2e093c4e48d9517a62c045628a8116aa37fc5158a251ea232948d19127097e2dac211955b2af20a5c14c82950a6e44522fbc7bf10cd12fe0b282e38f7e312a127cbd90b022e4430a8ccb19ce16646ff882d105233dc0678b55079245ac5b5835911f2089ca8e9578834316040b582e3049e068440341e9884651d400a87ea834307a425f82e302ca06844d1816b0b02285450d8a131576332c6738c3b1216342474082b31ca21c2c2fb86250c2a1acc85486c915e2) (q (ReplayFast.packedGroup 6 0x143e7668a13197e30240a98019002e00544c8850f0f463b724c8c40b1321143e60481531d9a287c44e8a13197e1224abc88471db2295c68a850f0f064e148bf83771e9e21e43158049108a1fdc1e48e989dbb006400b80151e2a264632089909db33b345098cbf002e006400a804501461ca438c87a3109930262449579100e284c65f8ed91812284c65f884918553b6679b80a31c8a213a604cc091db23b72778c3f11ef53b7679b80a31c8a214a604c019002e005432b8c089db312246d895789daf15ec3a084ec9d9b122440395789d93213483c92fa9ccb160405e4def9c5a517a244d125002e006400a80451bde1c942444d7d8bd635f271dc63b20a138b60818f4e9bdf02f47a74d7d8e7a48fa6aec7931cc13106367894a9857006400b8015148230269a09454980b0e540184b13972a18545ee45a79eba169ca2e4ab78b261a4455b8b45170630142ee88190e5a00145898b5a980b2e0c2c9869113ca2c4e09e8b74956f040c5ba4aa7872e3b5c84a81b920b5281e02884ee905f226425a82530e46194475993b9154e3e0c9db90708fd71ad435e819303c51f5677f88068cf7203462093828bff2bb40818b088a2f488c28b45a78afa01e419144e389a60286081816480870e2c018c1a70e4a44c473280310142138c8098bb115f62ecc58c804316c1138e2c385a6825f0f3c33d4043818239942718725008633dc518889d144a32fc5158f5107a2102c89880a1034e47240978afb0bb2014c2ff81d7238e10ec18a8deb165a2cdc79d8f15019e1e8c54982590e2917fe5ca8b9316ba2c5467b840b07a241340eb8a3106fe2274597843b04a64d122d3d131014239940d380312982030402184e3025e17fc52785a70cae1faa2ffc4e31c7504be5de8b89217628ac7a88ba70b2e1f545278e3a814300c42718e652262472402181a7018204f480985d9140e05945d888291456275c7a88b8716ea2ea45d68f3b08d61b0c0678e2d0dc900c60608e6509c61c948e48043034e00c40508b8917262e1457d8b1503ae1a744e48ce7140e3022050c0311cca138c39291310086069c09780a1177e56ec0d384e3105d028639281a7008644c473284e3006204bc0508ba515f62c9c0eb869d139203566738cf71ab9028639281a7008644c473284e3006204bc2ff8ccb1ea22724515882901aa3fcc57d80a081ab1c9406081a7008647248988e6509c600c40978f51145620b41e4813d06aa03540b28a078e4a16f4820464ba77a1d8206acf511456332c4e48b9b0802035407780e90c962e7a2ffc7250182069c02191311cca138c018812f0bfe2e6c503813d0b2e288c23580cf16e60d5452783c91dba1002503d00916bd17fe39280c1034e010c8e491311cca138c018812f15f61764503859f0bfe033c51b8ce71e8e20b2503ca07027a2dd42358ba8940f281c2358b1324ca45d2503cb1d24ca55aa2ffcafb0b3e033c427840519fa3e149068ab71bde437a097cbbd17ba2e8c57d8b2503ae1a742ff89c68063030473284e32262010c0188a4f025e2e4c5ee80cd0b2e266c2ffccbf202a2db409e8bb0825f00c452780c109c644c402181a7025e20d42d3412f8182069c02191312392138c01885ff140e289465f8a41080a33f47c2812e952344e42d785b3269639447b089d4940f1c94060804309c600c45278a072b224104247900916ca2d6c6158b5c940f1c9402180c11cca138c41683c9006220a409e835501de03a40b2864ba0821edc7fe8a071ff517fe5df9009105e2d8a018c5af018239942718725239244c402181a70bea2a442ff8bbf20122d8c740803114563d44676935b0b6a033c07e8d59152500c60d380c1176a1c9402188291d9a1dac5dc80310f6e4a546be88da8bff1c9406081a7008644c473291c909c62a442d785f5180a1a740eb8b27162a40245888e810bfe515c1298c970c961064741cf811e6d3a0612c8d699d0a0d9a2ffc0c3152633f406784050bfd30160d385af2392138c2fa80c10e4a44c402189cb13923d446738cf7180a2f245ca8b6f1d9a16645eb80cf0f6e4a544e1835721ce5652602c9c7197e2724673882d14820f2420283531f0a483467e8a9783fe030a548c5af164a2ef45c981d70d3a272c7a88ced0b32023c2d980cf01fa123c1ab83551ab239dc54844e3981e069c2c08ba70182069c02191c922623c6c54385cf0b02404c2718a970d3a075c58c4a979396271c46a8cbf109e10149068cfd04b203f454980cf1d01138e5a08b2717060dfc0eb80470d3a272c46a8e2509c604aa3d0d1350f423012021cd690b020e2c0608d69181e2a5c3928d850b9e2a1c78d9131034e404c5cb8bb31d063a1412c858300853a0e1c5920d19fa096407e8a93019e3a044688cbf1216212c7d085b89d032c64599837f1ef135a61c58e650e4a36140d38a051ad217745278e538b1a319c12c941a9ad3069c1c58e651c762812061ca930186437a604cb8b1d9a2e3a428c87525b20fc441f8d012a7a0634604482f827a2e9a3f5cba31736575c5c28b731fbe3fca2d3c66b16de52dc6b48cf6834f1c940d344d39fe22f720b2cba917621db45d640cd970211ac5e340c181821c941c58f6481831c94066801d09a621ec2d38d850716439c060905f27624a1425a844f0966096c2fa80550de205940ed8d7a8183134c43d80cd0fb6) (ReplayFast.packedGroup 6 0x9f43c18de10c221dac67082808a5f0f0420c835d14ee1c52140c5d90c7e4e8c14087ff0a5e1ab23ffcb2916562c348be8b2e8ebf2adc5b846ad8d5a2d2a297c6c30a5e2e3a356c2130dc227744a1819716c118fe2d78bb9169a2cd46ee912116c514be5a5852f16762c34361875e8a5f084c6688b1885032efc1408b9489b731d487f419990ea356a038c875107a20fc0cc881909b601ec16e87ff0d5a152c2f284d720b601c473b8c6689b721d40cc80790c7e190c2958df11db23d641fd427d90ea1cc43c984db103620f441f819905ba01ec297852b1e7209f46f844db8f261cc443a87ff103220f441f86ad278606642a5807b09b60b8479c430591060c1437950df96ca569cab583d12675282e3998a0aa1772cec3b68b36a1631b344a581f70e0d392e31d8e4a8c932104324883e9dcf040c5d44cc79dce3b046638018a14f2d245a5865702062d6284bc65306262d2a846cb5902062d2a83fd0071e6d41e600f91f8a0e311f403d506f838e1a22836c0bd1761416e41e907f107d0c16182904985b60c8a64ac3230ff129be07790b08a4b21e45378df1108a15e488c400f808a1e2496b8c95001e06642924c038f3e300a6f4cde91be119de268949a8ceb19d433b50319ffe2e52814c48f1131400e2ae86889fff040c5c34de59bca0d4a7f9c78120dd19de33b801891f315640e2801890071ca41298ff106e20e3c47c836f01fa2f6c38b8715091e29dc08992df174912f625e880291f33f7c7f8838f17b60e345e48b5918562f5c36182530e52101438b87151eea2dbc1e58325126624c44a48939075a38a47cf828f040e2e5410288f89fe3094c39490e49fbf094c3948fd7870e3a14a2b4fbf871a51ba7dac01f28353e962f08c7e9f4322cc7ccc92512a93e4615886f11eaa114499240e5825204ac05b80e49f1b194438b941b2a4a3e327bcc7bb0f7a00627b0c33b068e01bc1a5832907be49627aec1b9036e0dba7aac7630aae1d9a7a7c5890b0e149e3b187690a4e14227a3c38b06a60d54b2b83c50afe03da79bc58b0b120252799c3e127593c7620b93009e13501443a864325b13bfe04e95609dc305cc7264edda0263b5a76cc13d1aca191a76bcb4b174e225458c4d5f9abe218c8018ebd8d0a0062722cfa51c3d38b61c593310136070c12e920c9bdf0ac41e24cf18f6210444264ce390e64c4a62ac5850b06025424192688b1f586c5ec4099a57a29d204bc58f0b1a025604a8099012e0062615c2530e5247ea53fc5ef190129de3e187c100311ae635d86b90af617e252bc4af1fed28365f788931822280c94e87b2931b2c5c5988b73170a008c5cd496d97b23ba45ed495982062eba417c38921291e5e2f6804f1dad1c2e3c98d3e8a67077c35b450f9c82110c2cd44899d6620bc129889918aa070c1b5444790960bf442742d9803219d477041e7884600620d9c9311272065e19883cb0686065c7ec94e48337111c599419787522e2a0a9c16f03ce066a062c8750189046e1c58354818b0fc442080c5023618c409e40c587e220fc4208533008a006c0a98fc700f648b406292a082a701d40cb8a7682370fc441f88410a66011453f82d91ee201ec3858197040229da051d2a90ec101262cc8b86808b0fc441f8841192a33c43cf818d2a7a089c0d9403fa836115c38b4019803237ba01ac61d0ee620a200cc0a31e6e005452b84892af2143c67183810032284c65f80170f46046a00cc489101655e200bce451099005679b80a31c8a1224abc850f19c60e04716945f101e284c65f884d008a005437e8be8802b1bec7168489002a005c00c95790a1e338c1c0945f101e284c65f884f109a34646158045272651544c680490f6225b401a866117de054c01f89590f2e40c42bd93610bda2fa496e92470d9a1b2c07f8e408f2f38b4a2f84892af2143c6718381101e284c65f884d0f62346400c8017002a00d44b6884f18564e4ca2a8661115a23cc4c688b31436369c4ac8ecd25960e044078a1f113a286c6d38a1519964abc8e881d91c420c6421e4045808a4e4ca2a4045802e006400a8ed9141a1224abc850f19c60e04716945f101e284c65f884d0f2e1bfc4008c2b02a61ec43d18d19109e345450d8da70df601144b6803f12b200d433092dd131a2fbc45680bf009225944678dc9020a3b34818857b09d2517422d8879012223dc75e861d09ed3b6624495790a1e338c1c08e2d28be203c5098cbf109a1e5c37f8019002a005c61581530f62213c68c890b1436369c37d804512da00fc01a857f28aa19842db898d115a02fc02488cf020a3a648188ecd808e1d323cbc801091255e4716945f0032005400b850f19c60e044078a13197e30ac0a98a1b18761bec022803f0e0e1e5c506857f28aa12644c6903100923a623cbc4892af220042878ce3070238b4a2f880f143630ec3838019002a005c5098cbf1856054c42687b11a32213c50f889d142a332c37d804512da00fc4ac8035272651549578499093e19844c690310e062fbc024857b22fe13a49c2845b1d7a02442e087968e1335dc3d785450e111c0e40083270652221c6e488b70f621c0a74cc5df247d302678e8f0c8a1f37bc79b80a31c8a143a304c9b30a3e388431082cd2759143e00c8017002a00d44ac896d091255e47668d210a1e3af4304899186ee4202304c25f0c11))))) (q (q (q (ReplayFast.packedGroup 6 0x662132cb1d161a403c58741ed89323cbc02e41e990ea50a2045c08b170d065e8f08b0c818b0314016887524c2065c99a8c4303cd065e062887524c207b40f484d719c2164c016873d0e4a1cfc13e86530cea17d46a3819700e107b60f484d7018a33842c9802d0e7a1c9439f827d10ea1904428826500e23bbc20d865310c21e8c79841e9818a21d414984d7018a33842c9802d0e4a1cfc13e887506ba342c1c8826503d207b2132c10f005a1c9413e8875297241443c187b9210e1d820f4d26109b612640f487a310be194c4538265169e0c945b241e9a0e6194c99a8c4329ee07a226dcb5117822ce498e8b6686bb03142c9835c89af043c016873d16e90d7643a83f7283e0e5c2968ce1021e00b439f9261085a0c8c82d852b0ff61f142948e971d5d0a4e777839108360da40e2883a818b043c016873d16ea043c016872510ea0a4c062835d17562ecc3ef84d71d9e4e145cb8a61174d135e08780c516c22ecc016872517561cfc599846b0b2621d458c837f0716351c26b8a8f0006175410383c9174e32c4a538f2c89af164c016873d10ea351c9c285f48527043c13e8ba910ea0a4c85e810f005a1cfc5998b4b00462c62149c10f005a1c9439f827d10ea2ea45cb8b3317562d2c235802304262c646588d0b13a6404c9b241978d4e164c02e89a91a7a09945a78b65163a0c941ba819684cb01744d68c3b1b4e26a469a849908d61b041498d63099631ac1328a62877b1e0c3b1435d84fa043c5d442938d820ef20f6cb9b16be2d24598900f173906ce5bc8b4516b62cb48078b7a821f00b43928e64811721d47848dec80e326345a4402d84fa21d40388783021e4b64a0f88410792359440d881906e218cc04585d9005a17c40d988472cbe07b41498b49000a2d7a149c84705d62d0c5ae8f4915ba2a8452e8b631622195c45180dd01fe04041a58939128232fc485893119f6335c22385b3064e143c5f741b39aca21d4087941f103601c440c808b0be218cc1b892d90f361e0c3b5827d0366040c930832309ae52e42978b6116962ccc5858baa83672d645e48bd716de1b0c0d9408b8c6621d440c881b1aca043ca0f92d901160e4413e8875052617d440b8313a512066493081e6852709f42ea8ce114e5022e319887510360dc440c8d6500e2043c42083c9283e4b643c1876b04fa211c1ae808b0baa18fc2ee829327461ffc1898b47171e44845ae431388d6564c4ee8943113a1ab47f28fd916210a4e4f28b70811721d440d8391011507b60f686c3000a2da2045c35d10ea206c1b8810f10820f24a0f8d6500e21e0c13e863310324b643b582e50bea022c5d483710d860a4c5a28b7116b6420c7ec429389b61d7c441408b8c6621d440c85f51aca043ca0f807125b21e0c13e8313017a022c14986a50606375a3afc6c316963adc9ab8b5c89b71b0c65c8a6309b62b6454e8a59168e2d0c587909708d60cac19686df13a632fc4858855275212540cf87ad17e10d76319887510360dc46b28071021e21041e4941f25b21e0c13e960d2a2a569c81786c30ebe298c205835d1685298e595832516511d7e3af8883961a2cbc9688b288ebf102c5a18eb716b9022e43a902f00e2043c96c878301160c4a319c8751032206c6b28071021e21041e4941f25b21dac13e85810b9e17842f4875f0c661f7e2058b608ebf359443a810f103601c440c85e10bca16041b887830ed609f45d485810ebe2ccc2c0941f1696160442083c925b2084c5b08df31e091d7ea5c86c317ae49843df8f351fc6169a319c8472026213c1b88a39147e22743568633176a2d948d38a9a8d5b2d346248b428c6724f4911819b2a59100659d8b2d29b62cc2140ca771b7e00620ccca630cea49ba087c0710f3621d408787df03322184181934f064507b68958b4e8333359408780710f360c8c7f081ec821f21d440d838f021d063643081c710bd043e0cc8875103609f4038810f0502100472c818c8a53006434487c718a506363cd8f710f0652e41b88d01031a30740348c390a5114be5a781b316c914a65b08b4b03670c940d9440190ea0a046708819103601c43cd8f7104fa1e0c6f083910be90a0608781ed80e21e0c13e94b9033221d440c881b06e21e6c7b88c1d1bc218443b5902f050217645a581ed1752404c2948401161a2cd444a8b2e8a532e345db8895163d10068098ed113a6276c4ee8c6f121624c469589cd122a598c193832922a210048e985b31c6e4ea458c41ed96b22d045e48bd103da3e5a140cba917562dd46fb8b86821f066443a8819103601c4680818d0f363dc460e827d0f063784034902f0a5e0a04605810f0bb2338440b965f0ebe1ffc5a584db864a0d765ae80231621043e14080710f061e6c60e80691a02063443a881b0a5e40bc0cc827d046e20640c98f711bc218442fa84d720261a1c15b810f0bea10141ae86330f46215451c8a3d19da27342008fd30b650ade5b7832516b10a0603887830f3601a4680818d10ea206c297902f03320dc440c81931ee2307413e8de1050217d415b84d7a4c21efc79a8dcd0032071c43042b78bea08dc80986872cbe136c087c5290956135c3fe8dd714ee1c4415b81c9040a010608780408a533fdc53b81c906c21c5a26dc40506ba18cc3d18fd309b614a45d244db89b642aa319c6330ff90a063cd8f71183a) (ReplayFast.packedGroup 6 0x3123cdc55520dd008e3cd8b1100461fb439291b88f37008c3f68c811b41008e01185f1162217ac6d04023805a2db43f6872518a62d7465c86fb15ba2d6c01181170bde17745b18b5f10622d940f1879b10de28ac5128a2f202e2dbc7a88ced139a290467d8657081a2a42418cb63005a2db46298b5d08d64d2c7a88a2b0f3700b45b68cb90fda010cb0b4023805a2db46298b5d19721fb458880531b56069c5a18e17134a250c418879b004520c63f68dab034e2d0c65c8b1118a62d7470b8f51145626944a1802d16da55cc0ca8831040e40ca6d5cb111b432d8c0168b6d18a62d7465c87ed008651dc5a14d9f8bc232026c6c1cd087935c61c58367190a070c9da4d65871609641b38c85022b070c08a4ce18bca411a65cccb918a62d72668c1ff046132e62c98cb90d2200b435949a78cba269a056c0ff01a6166c0568126923b17bc48e4cb98fda1c945b18cb90fda05bc5b0479b8f36065265cc54d0fd918ee2ee863a98ff1cc463f4c1b9f2a28e467689e30b72363469146458c8a306c96b4c078d8234d4488868b1a6a34f48c592752402301a647ca2b134231d632b8a39233e24a44594c6f8cae28ac51c8fbd23be24a42238c128fdb314c3f6412d9b9604b2633c5e9103d314e2c08b60989f152417888b2989307ac79b4c478bb21cac6c24c1d88e23ea42b343f987f22c36113858492d7187c4b54ac390162854673832f8c3a0cbc0484a739af200d471092c525ce2132514c17d1f31288e94e95fc9253103c7be48558cba4cdc34e481382fe167a3f4c32901ae0d1a3f2c67510c51f5626185968f9f09642c2474b9cde1662323c37f15850ed687183b48c771f3c42a45fd904a29ca2c5c59314450ace41282b28a57161458644ad804e24a20f2c6150fa906561ba8f3282df161c729416d82a641120b4c7b71ff5058e31d874a8043040c01040ed8f921d8204ac0ed012905760ae809482a7058c04a411182220252073c0e7012903ae075809481d303a404a414f82d20252063c0c70129032e0658094816b02d404a401d803a05b200dc01b02d9045600d811481f72cfc1b28b8081f315fc2c58f370b1217f41b5836925de204c20d94f7201a03e46c48c4701f61f94621950a81f712b42ed85c881f33cdc2fe836b04060da4a7b80f902a6108c2c58103083605bc202824b04b215fc0a780fb19c607940ca8141028a176c02a4195820606545d782370206307440586c914262d8473e8b4a832b2e3c5dc8b210a562da20a9c78d1ea903e62fe83690846162c081841b06d63cdc977900d29ee1624409857f00ee06541a987e5110612b42e485db01f2054c62186468fcb317c24386f70fd2135a0cac5fd06d63cdc977900d06d253dc20d858b0b12204c0ca835718860ff20a7cfe9029d17f679b858b0206044c3f2841b0bfa080c9f38fa28fcb28a479b857f021a38c43f2810d0afe040c58c81031ffe42945a54a298b7e3cdc2bf810d1c622564514814e983b2d445e68b8d163e509caba8b669833072c35b4be181e218f46cf4b0da1da114c84e4b0b977a075c5924af782b23e6a55bc6110b592a9e54d82d99d82108c16c4aa1844e081254dc87110c621843e886748b0b16142c1809494e736a435949ed96262efa0afc15f0129279680c9573144d277611095ca935b18741f08a1f113a285469e8d21299a22cc9d088ef0c1207624c6c47922c5228e00c87cb11b5220e2e98daa90eb1e8c7894855821a0e4402a93a7154e53d2428c0f31ce520ee92d834a87e719141f98c191ee220f2322c8410c8a3f1a3ffcd7106851fae84083e113d91f3e1c8810d1b423cda3e6c1c7189d1e7e2588e771e6d1e6e10392028ebf03cc93646bd8bca4642356cbb71c662efa353c5cf285d1a960ea86a08d2f16042974399980a0e62342d15b0dcd0e6629783990c9f136c2f280530b9e1cb411a463f94ee1c621ccc5e907324bc2319c3990bde4bc211ac38f04a6480c6f58fb505b608d22a6c5eb190114be60780bc8a5b17ac029452ba0fa2d4a26dc38f25e112fe129871887f70e545f0435d832a0b841a783fa84cb160409e4249883e00620f1c71f205d06cea018f710f3e4b6a0a7c14f1e6e0e440d988c300a906ce2ee857f0b160e44701414f829e15fc2c38ba7170e00b45d88b4b1a1e2c62011cb5d16222d6c595802316c9053e67281e30cde19cc00c8c8f1e6e06cc124814e8367078c33786730032323c1ae857f0b0e162c2c48f37005a1c9439895e32a060c440d941e3990621ec0f14237846e444c587423786ea0dfc59441e3805a0d742bf85d5103a0e3c40c85890a5a1724089852b0e6200642c38f3703c601d411b90012bfe06ce25f94b909b62e1c0d982650a5e2d5c59f8023178d09961328b1083c7078ca0786bd0af2193a295c5d50a5615cc35a452f94da2ac45768b4b17660f6c5b0452b8baa15fc2c3852f03c61af4295802d0c9d14be0c985730d7914b625d854d013a1faa1aecf3706ba21bc26b94f689b72e3426d8b7a89af1a0c97544bf9e6e50547a7435d8b16162425f86850d06323caf142938f9e1f4400c427d82b20f1a0f4c0bd170d043e184919b0d2e1f32062c02f0f923cfc0e3868915ee156473d408b8afe2e1a016c0c5021e022c0878b61018a043c5c3810f005a1c9439f827d03d22ea45998bab201e2d2a0ccd28903ce)) (q (ReplayFast.packedGroup 6 0x209405084d305a619f40db90bb1bd60e648b588091da2286c5098a1f0d2233d465f889d125212dc03f8317081a10f471a884d0b820bec3d6827514fa011c60a44b79012284c67d8cbf125219f425b8ecf07ca386233ec7770ee62f0a25bc809142632fc4948a1519ce209428f816519f63b3c6bc85811c7506de0db8032896b2094271870f13f6295c387867d096e123c1698825203600641b7836705d203f425a810d06e21c943948ddd22d642ec02388091a5a286c5098a1d1b4e32fc69584cd025245a428c89891989295e387867d096e123c169882514ae406c00c836f06ce0ba407e84b5021a0dc439287291bba45ac85d8047101234b450d8a13143a369c65f8d2b099a346442781290a3231f4662c1791d9d295e38789fb8226227e7c18f368e1f19f425b81b7104a10144fd8019084610642698a570e4a1ca4387916b217637ac44f8809062e285450f8ce7113a478c6df4a5794ae311612c8f3694af06dc38a49fb880a06dc41282e904b6108420b84d30e2a227e4128729113e1c948b5489f904a37ac0db8809142a284c50f8e3519ce32fc44e8dbf1a32209c28f8f211d9d19f60db8e7b1e6d14863378673003112fe39484be836f06dc72983ff904a161c0b241b7836e0e66392882505a613040b78164836f20943df84d30b5e29dc3e187c10f460b4c260916b0a421db44038a13197e2204426884b1cde10140b28653036e5452169ce3305a60d863e08a5685a70b4c412858d02c90b4e71982d3104a1c9c73b809702c90b4e7198361104a19f46f590bb0e4e1dac247839907fe15ec44f916b13f60e246dd8c451f060dbc05a825b0e2200643fa87f910e60c5419184d305a60b746628153078533161f08cc50eda35168658b68998b0f845e18ab914ea2bd45b295a721be1dcc840832525f624f46a2895d07aa31048a04c45904a227c8b585ed0af619f4393876b188a29dc9b88018988b36ec1f088251bd6077c0e386b70c2238624fdc825091e0ffc44f916b0bda15ec1b0867d1bd61c9c1b4836b04b202c43e681df08321adc0a2861101d255cc70c489f90f643ca1ffc79f1ca6209433e8deb2376209444f4399891e38cc3cf8e53104a19f46f583ff0732227e8b5880f1426242c0b2810309a63a5c2d943999cde209402183991b751afe2c0816487ff19f4028876b104a15ec1ff889f22d636f42f5887b1b3e006492481bb0d7e122a44fc6530af60d84412867d1bd61c9c3b5889f0fea21cc40784d3142632fc427840506de059412d866d00310ffe2bd867d00a2377424783610f3e394c4128deb0e4e1dac1ff916b113e1fd43fc8873062a203c2698a1f113a27ec71d85df188a10147c1836906de0e6c12d8095206e0c8a622c43d02ca072c31386b693f7203c50f889d25be47944b581010cbe2b0c767840d087a10dc08c88271c01227e1b088250cfa37ac3d187bf0e22134c662836e87ff15ec2f5887b1b3e31121b0c79f1ca6209433e8deb0e4e1dac1b0848f095e12ac1ff8051113e45ac0218dbb13f636f42f5857b10f6367c47c8c45a492376435a49fb904a39bc1ccc399004609940b2489f81fa4b7a1ffc10b207604221b0c79f104a19f46f5872713f6042c02887130e2e1efc1b0882501fa394c393889f1afa3a64529916b1c760ffc22d80910c2257d40b2489f904a134c74b889f101605948b586bd1e1127ee53b8ff68f3f1c9c3cf467d8cfa0eac729467d80661efc41284d30f461dac4fd819d0cfa0e3c8b583871b760e346ee8371101e386c5098a1d0a3e32fc695884d10961014206865f1c463b3c07e8e4693f719f41c782531f021c9c00c8a77063e1fe43fb94410af621f434493b28cfb094c7c087271f0a325c0e1801914ee0c0c7488c4509b21fe2290c825098214844058deb0cfa042c6ac83771b7519f61c18ddc8a4320145098cbf109a212c2028653175252bcad381b782ce48bc72f85812a7e3e0cb1d89fb021606dc29085f90d6d19e633e867900313cce3fb85510fad0e66412816507320cc4348810305d53cc65e0876d17950e66412873f0142134c1cc8e5302ca1a9c29743998d223a5c80486151c7620940b283990e7e0e741c78c671bba46d4a7f40a1904a028278dc82507223c6a797c8251be53c6e6f98f1b178252e44129167057221bc43d8e3309a6470c7378e5b0afe2e6a784c1031db302f4021813d0a5e0bac01144b5896a12dc089903b02213b4674b8e6f1016284c50e8d21197e27347a2909f1db2408c7684e6f9cde2ed276cce971016147c509861b19f63b464058a13197e111c4948ecf9d6e2f0c3bc8ed29d6f1dd43b68ea29d2f16bc32b94af1cdf1db45dc4e598eda1de457e8a23179521b6330886c9ca72e7c3b68b9a9c772e3c3b68b8a9c672df43b68b789c6336c46ba4e2780e605926f5cdeb06e238c459f838106e645ac5ab803105720154713906c9c6337ac1b890bb07020dcc8b58dbb00620ae402a8df31c4f03cc2f4904f029621ec9364e038b2637ce05e81649bd737ac85d837f1bb936ee6dd8b4e9bd72cfc1bf8b249bbb2c843b68b1c9b9b19d443240c9819206f400d40c9819206f400e4dbfa76256426d5c32124e5368634d869d0a32389a65ccd770f5e4bfa629c8791c752a463918072941f201c67489de92871ebc65948318db64a3a3f6c5990b2e449c92d40c5941e) (q (ReplayFast.packedGroup 6 0x58ac9a64983803e142244dc773198920ee11c921c906b598c3d8840d26e91f9e3bb889b216518362ba848109dd14ae2cb845b0d3633542d944519c261e246e586f108a2120423c809f1516142206ac1730c1a03545ac80c11c9903560168bdd0c1a035429583e10fce27b46ff8a2b1b063aaa3f3ca350906324c2f287370fcd1ffe109837307c237fc2fd87ff14561de41948327127a20ec96a460d8c1a14ac0b988348fcf50cc3f34835906a54c2306c0d51dc2311c06a8ee1149e0e2c54380c681ab05cc295802d17ba27b4726872500862d641f080d5145620b206acb5901aa2e0c2958f510c1a52dc22d909b1f19035606a857f1729035606a852b0b2618ea06ac57f172a14ac5df8b83164e16bc5a08b0915122b340168bdd13da260c5e4866b01aa073a4c1c52b005a27b45a0837f177e075c5ca8b83008e1cc406a88d318de04ac07e80dd16b2010c1c590792661073e1bf81d7008e234c486895d130627248948c6f0256073c26590d10d3a02dc08385450aca232c4678c11115a4d5417c85c081ab00b406a8bdc98df075c1bf81288a5705cc29548179a6e32c2295c87b0a56352c726452b9c9a31bc2f785d50e4a010c40b8f8d04b214aa63ac7a30e252fb65f68ba49837160c2c282b10a123d5460d40c7871635940634c6f8a9a3b82284c7630ece155c2844c1b9a4e30561df8419082e0062603c09f01361a3a5f6c58717652c3658686f49583040407f8bf0954f4e94241858503fe1bd254dc39118cd2a5e34b8bb2950724a44be93a89453103c0e6946c8ebf34d46658bed0dc5052e1cb85e902961d7a44dc89b105127ee1c58fec93d311ac56548c38e3e1bc243fc5d50b9e161c78b48718f6e1d8a411c4650dc50f9e1f3918124411f8e1b98317081a1eb476447c781c6001c90446bf9f82479c3fc4423a13a1bd437881ff0fb63c8a036c0790f3a01b2124c67504910e8e4618f36831b108c63f818d084621c467986bf10c60c443e287e30746006235fc18d09c71f1c33a44b58622560a0c6c8710846351c2718871096a3b9c2118103154e063440e8023071e52e45a5816526ae2cca271c42319010636a39818d24be0062063ca931b12031ca25932889a7549437a442389a6108421180190cea21c497544d389a6138a33ed0fd1b99138e54d8103175a19f408184e3175519f64388cea89c7008c2f085ef02061b24271837107162d2c1928e7d079624e41a28b1901ba2e1a271c6fb0bc217bc2f584e304be00b401181030cfa1cc435f8b4b241a33f454b8a8e8d7f1b2412f83311cfa373c4e984df175119f6438881a89c7040c7ce8b3289a721c469d87e4846b010c11a445f8f8a09261248862873321ec2f0882285a7209422f8825073245ac1698e0287332094271803b900a0b4c4128e27007638cc2698e6f0af6201c50f889d142632fc50d8c3b142a27ec16994b90ed620941cc90bb1bd619f465c8c15081e4cdc426843d0f462a0a33ec825100e28546738d7908bf1afc71d439989a639bc1cc838308be3772269c9fb100e284c65f939f142a339c33e8aff085e5314767442f881e3ee21ccc25f13f6201c5098cbf273e287c44e8a1b18760b4ca5c867d287632e41cc840f09a63b3c6ee806100ae0f940e98fa0873327ec4038a13197e4e7c50f889d1b3a19f42178e35271a30447678927266e0e62269c38d04be134c6dd8807142632fc50d8c3b05a652e44fd8cb9273e00ec719867d081e0ffc7678e6f07ca186c70c44d3900e284c65f8a1b18760b4ca5c89fb197250ec9cf8a1f113a28546738d211b3a19f41f08dff1cea26442078ecf11660184514445f807638cc1b883771b760ffe02789ff0af617b479e84ef089e03a408481468487032c063814680770ffc01d40a1904e165a01dc0a1104a134c26082d3007645ac4fd94b91b3a19f47298807093221fc50a8a1b14264aec6b68da7187632fc485824321622454a6e8af312523c345f780bf12ca390427b845f11ed245638382fb0e011c3e2078f208a770e24928403b904a00ec0b241eda6ee20b201dc03b0b0e394a01dc82502ca20940f68e6f0a7600ec6dd838b13f6126416994b91b3a040c2698c1b15822bf45e187791cb63d043d88f4b18e914ee32b84e283db00ec6dd82d3104a21ec6a385e11be500ee01d88250d2e059201dc9fb104a42ec6f581ed007608f411d853b1bba1c3c5e18af5122a138c24c8af3135e279c61d840f193628ec8ef8ecc922b27ec16994b9104a059408184d32386396a387c04707c227ec24c82d32972367433e876b104a1db43bc821315fa47fc603890d1306278413b84cd1a0a0c542b087a30ff621bc43d84d318de39ba29dd0bb13f607b411e803b05a62094a5c8d9d1e361db457e870f209e21bc43d8d2d09a639bc7a091dd191d07b6169833113f61264a5c870713c234d40f68d2d0a7637748278f1b1c7611aca6c453b85a620946f590bb13f61264a5c870713d224548eb833123a6279c64d8d2b13c2339c33e80472496523c63e82750a762f0c18b8eb71f7a3b32696c82510de21ec74b84d283db0b4c4fd94b903d903ae07581468d071a0c75e4cc58eea3e5468a920b15e5305616994b913f650ec6ce867d1d9e396492e8bc294af18e496649fb85a63cc2387c2d31e5d12de43984b59eb619d442f4399863610f2169c4b51ca6) (ReplayFast.packedGroup 6 0x2b442f8816f15d91d3e016870596020e042a380a9014a202450d8cf504ea08e48fd45b98ec61fdc3c382ff0645151e2dc87250a8d1a061b98ad88b7316e43928b008b73016402d807d00fe020402b871d1d46097c4048a1b19ea474c88682070cfa16e41ac467d8792202468f8e748b73033c05280a7101a285450e8ccb1a5604ac56880f315ca443c3938ae08a8f0e04580452b909a212c0d8841115622bb45f744118cbe2e5a1eacbdd2a3249fa1d9d1030476358c2a384a286934c4434e40d5952e0352161c6f3035308842c24177a02614aa043c173066207cc0bb8bdb03520bac3488d3d07ae0c946628345010e2d04104909317f22b34014868119ce1c14416851f0302224494189b9206a18843678bfe83530b0c12f81a8858707cc0bb817317b634f467383d7066220b4af583d482ef339c38283d7105a147c04382cd00521a044a383250816556c4a28177115e27dc4a582cd0db21d3c3bd429d8d92235a0d4c3250d02021c0148ce707ae20b4382851f035106860a081450bda0152043cd3d064a0f5c1a480270d02251c6738705105a147c0c080870daa0684448928311c6252c3a785b883430c9467381f302e6251c8c78f1f1065021e69e832507ae0d24673882d03021c1428f80271e0a05cc340894b010e0df40688ac5178a49dcae34087864a252c673870505a61d1c69e83d7069220b40c0851f004e3c140f981730d02251c1988087178a2ae45e492830586463c80c8c2b07662f0405c86cd0d96222c44788e3123e0682043cce707ae20b40c087050a3e009c3408947064a48449078891115e238c463891f0f8e021c14e41a99522252a043cce713be1c144a3832501ae252c0a881a9010d0686208841315ae0682043d55b128a021c56b41f3820605cc5d78ce707ae20b4382851f0bd221cc34089471a7a0c941bb8e291296329c1a283d507ce4a040f988ab25061d1c85486cf0e9e0b4c1d683b3080a02e44438abd0f7e1c7433e4bf18d921b045d6878117512a8e5628a8117e117a62f4810302e634f467383250e0a1dac5d48baf15460ddc6388207219e42a45d54aa38bd2040c67383d7105a2e9c7de8a6d02e62ebc382851f0d0234f4192894b06ee0f9c94145e9820605cc34089471a7a339c1eb8325175e29b45d38bf91f7a1c1441692111caa147c30a8c11115e22ac493891f118a0ddc1a287c71012347c95f41738bd205cc673870505a6251c353876b0a512a46166945b19f914a60c6886f193a1ee44308405038e556c14787650aaa15fc29445e98bd200845d946a78bd200845d985e919ce20940c6819a8bd305cc0108e650206200c06a41738bd2040c01086a722ca34f41eb8825064a2a44081817295232e544f685ef1f3d1f367f187cc8bd300845d986a719ce0f5c4128331031a1c14416876b140a17a42d18aa30de21ce411b491b9a7a31c41038ff307ae0c94653868119ce37fc5998ab116322eb43828fbd0a3e4f8c62091428d4f1cc469e8ce7103e0dc43828ef918e116e61d683b30352435a244c5e118fd07a61eb8325068a31c41988a9f216e53920cdca051bfd00864a38ce717ea102c3b5955b051e008436a82d3091221c40f48581004216e436a8d3d033516e639f86a71f4a16e2353c73f0d4d16e639f832519ce37fc5fa876b128e102caad828f00421b541698871128a05dc28f918f108e1a0469a8331073a404c5cb9015147228fc67689e3113a2a6ca1891a5235a126436089150b723d046998ab11632040460944899a7a339c1eb83250b264c0c6fe848910e202f2244cd3d03362e9c122c6e9163100866738dff128e102c4a2817717ea147c3b58325231e1a0469e8021194e31c4457820713ee1dec3a382d3219e09142c980bd2a6e2eaa122cce717ea0c944a3840b231e37fc28f8681128a05dc69e8021194e22bc638955b120207bc10c825f00ce26ec6738dff128e102c4a2817717ea147c00286910c4100866738bf50ed637fc198837106e612240108b2f046e2cdc2f482448043339c6ff8bf50ed612241ba8371128e102c4a281770a3e556c192918f07ae209439f891b0dd235cc1438c6717162814548802092374a9c4fb877b228a1d3c499448986ea0dc469e8ce707ae209419285932606246c24483a9163621ec52a44898dd228145da80bd19121224548c8991d66230c227906092370dcc1988237166e2cd42f78c7e810f021c0a846818d022b942c08aec91af12643d288d6827332b409c48e19436369c8a3468199ce37fc2c98d3d0c2a2bc457688e1160202f434080dd15a217bc48d8c7f15e9246e69e8633148e2b52340c593017a020403f807d00b6015c02c83d7064a0d141a483710d022b442f791bf1d46084c34b8ad48d030f5c34048e198e62b5419283d719ce1c143b5880515da34f4665894b11c2035c1a482070db22bd454890250df12386192894b19ce1c1403f807d00ae251c69688e11236054456b91ea9a5b0c944a580591a7a23fc7148cfd8db247c2639cce70bfe1c1403f807d00ae251c69e83d7064a0dec20583452ab6251406b81511296238c6398ad6956f2adc6ff4cf3996a4ccc84a4cd5871203da662c0d516820dec5ed497987062c9a2b8c2cb2baa38841c2826712f203fc2b892de99631294845846e99271b1c623c32b126100be01788591ddd227e086889e9517)))) (q (q (ReplayFast.packedGroup 6 0x11d455e8117024e0dc413691bf1c0a21ec2fa426d89922ae2093c4b1155a2aa423a8abd09922ae409380c11539049e01b803901ba049c13688d0899312c45568aa9006e00f4138c46b04e2132a25bc7951f9d0e8e1c683a288eb11d486e44b18b0e2ac223acab108ea2b1401c803d25b911d637d8e6484e32604136c90b239909262c08ab0818f1c9c6eb830319d5030e1c580c701864cc20eec5b3172d057676b8b86821f3bfc2128311021d05661298fd68273429c5a640ab85620aa40a9815909fe01ea054c09d1829029e0168bae814b1bd42278c5e8103187480f404d802e0094650804c80af005c01280371825005e5768581002e015c0ee8b00802f005c56a8057181e2c0203fc0fd192d017e43984b71eb61f14124405982ba01ea02bc05715b201644058a1f113a39d41e58add04da2c143208af100ae2b6402c801715aa02a405280a71016017c50e8a1f010234ac44e8ae9087a10149f28ad1025603742bf8ae480fb021c66f4057802e2b541c3807d00ae2bc402c807f0152029c0558a1d143e273444e86a1087a10144178ae90103195c2ff407f80b2202a03ecad1002e2b541c38059014a029c4068a1d1a5604ac06783550cfa01662ff805915e2029c055807d04e22ba203ec01715aa0e0c56883710745017e05380ab00bd016602c838315a101661b8805706ee2b6202bc01715aa0e8c402805b00ae01642f6807d0e5e01cc576407d809e27fc074845308ae13aa02cc01715aa12c457a805927b5016e52d821f0b09016600b8ad50e4604e44034057802e2b541d18ae9010201fc03e805b00ae01648608ea3096211d473944b195ca2b84403846b11c111d6114821f0bda013c333814700f603f4084857508ea139c13ac48f25b909c632b805f9d861a8200bc27116020e042ff807d00fe0164040805700b6005c5f58271160202a405384b1160a202450f889d00be1e8c3d28afd1cea10f41e8840515ba401c13a8f3715d109d62ff807d00fe0164040805700b6005c5f582711602202450f889d00be029c054843d1092029450d8cf504ea1bfc8f2433f8a06006202fc0a9014a09c458085ff09622c144048a1b19ea09d411c8a1f113a284c65f884d00be2b44202826d15b20e241b3405f80fa01fc02c808100ae016c00b8beb04e22c042ff84b1160a202450d8c3b099230b469c80a9014a33d413a823b143a34ac02f8a8d014e292440f8129016e16c4606870115e623ec4f986c10ef6086c19f8a26899317fc1388b0109622c144048a13197e213420280a9014a286c67a82750472287c44e8ae90a8e13245684547996a09b456c44c9815202941388b011012286c67a82750472287469580a71a9e04a2258c271160232341388b0109622b6433e80a504e22c048868207014e0d4c1ac8389019e1d3a258c25f014e02ac19884b11436287450f8cf5139a22748e98793099221e463644c98bfe097c2648af127162b744b78aec8993330c57644b184e2453a228c055029509c600b8e6515d909b61f08e7483bb02f4576406b87164c2200bc01716021c14103806a802f09c402c805b00fa01fc0408057002e3a8c382820703ba0164040805b00fe015c03e8ed3221a243469a9383111d077639287c6802f12c4580871f005a03045828ad904da005c53f8d9f15a22b941f08aab12be39d200bc4b1160209b4382820708a2030456c80170a8e0772136c0c10d01077622880c115b200b4582871f15c2097c05480a5014e09b411c8f231f1a1c5c24784c903ba173c2ee89cb15ca2b4446a91d48993030456c802d160a1c7c05280ab10321f6c37883e108b639d44af89850991151e584802d160a2434010854689631c14103805f06f6235a00bc0170e0a1c8438b81ff106501ae4038a1b19ea0e04886401789622ba425587210e0a097c00b8b010a9a00b40608af1160a1d44572806b0e2a426c0ff86ef0cee4d0c118406b8c2a1e8c3df806b16111d463908ce1154e1f6c3a840178e0a005c46bcad9044e20ce04b8aec802f12c4574848f0e0a081c05480a506f6415450d8a1319ea32fc485826d0b6e08e407e93b11b8e1e8c00b8b088e0b0164040805b00fe015c03e82711da61c1456c88331602235c5828945121e2bd24a2c37b0426137c6b0910c921f433c3b5883316021c1456c837b11ae539c58248d78e0a2b644198b0106f60164040805b00fe015c03e91ab1d46084c02f48339066223e0168b04906709c43828ad900b2020402d807f00ae01f4769883307c20dcc9968e749067020403f807d00b6015c3b5915d1d6d1c1638280431601207e1c28d43014a029c1c2812a8e9f202c6978ad08e0b0e0438280cf014a029c4038a1d143e34ac44e812b15a24d7c1e48e748e0b1c1456883850cfa0d62382c3811016287c44e8e75079219461c4835a83bb2bc458495d903ba195c43f8ae884e31c1402182708a8f194456e4451908e17fa138c45104e2435457a427195b21d3c582854723f608e413883e119ea25841b98e748ca309945764271842602a4052827088a3097c50c82070e9e2c1456c85470152029405383e106e6114421f8b0112be2574487817304da2b7411c87150ca21c5c60a8f75246513f63c0887088a30dec02fc80900be443209bce13026e300c3c486f11b96114429195511ee238f209bc13709f91f1e1b8837f103e) (ReplayFast.packedGroup 6 0x2e1c39c802d1762211c2088efb293a17bc5cb8ba7140a404c6ff8a25197e33ec2238a6a88230a445c3802d176200bc58c8d0f10f62e9a148c739005a2ec464c8b19071e315c3008cdd0bc22d2c5cb8ba707c241ec20282910b0900be402802f060b029c5d840d9a6624ed4065402f805e035452a8b3314da1cc440d902f1ab60dc458c8b4b07c203645d384e1091233945ba8b87172e011c541830514563d4446a893d1c5e119c8949201032a11745524305805e03545cb8b8716962ccc5368bf51bfe35e428f845f0fc62b5c18284110bfd117e36a8a6d175a15c47f982bb1e1e08c2182c7e315ae235c78885fe81b31cc440c881b06e22ccc01780d5100a29b43488d0f170e24ec8568b97202603645fa876b060903661f081d71dbe186c30c8a2b144a28bc49e8ced197e2734900819f088e10bc97488af0cf900be0c68ba7005e00b43988bb121de2c6411b83d101b22e5c8568b87140a20b45158f51269230d45a540d9805a2ec4017823707a206345d390ef1632075c398881b06e23c0c3cd8bad100a29b452a8c3516662d2c1928b0712362e1c469895d139224ec6e98a212096268c97480d9063217fc2818ad70c3215949334237804634ec22f885e805f08dc70283710e3e3f8c3e68c9f031a29546ad902f16962c644308d5f20062aec7c1802f213a008c22d85a3064a0f2c9208b86846f194c11b802307a7106c430855d21e20f4c0e281c113a108de52a8b33031a2e9c4028a6d005a1cc47818c35176240bc5a5823707a207cc58c8325160e234c4ae89c903ae2e1c82589a314424674350893b152e158c33e479b831a1e046638c9d0f7221843cd87609853034c1334c13a99e199a608cdc50de5211655485028f331e64422412b83ae0dfc63794530255303e2f0887b1a8d1146241920685730ae42284a359316140a09dc483146a1cdc90385ad18aa04ea096c781025930360798389288616123b4c7cb0ed1051e07983930bce013c9f681468afb16142bf803f84b200fa2a5cdf10a963a542be4af5890a2bd209dc13b00a1300e03a8f6f07493006247816a97ff1cd430041e78842079a5fcd4190b092fbe6d28a7721fa0062584c73322992c161418b58960310f416388b295fb2d2c99e8b60896f08b41c384b726292bd63ca86f895e3146c5744aed85962ba60c187c695cf33046e14ae585a620a2570c419245d2b765ed8bc929022f4256cc4ff109d088e1118229071204249984ad78eea1dcc2814ad592b257da184c01901620c245504ad1934235e42814acd8dde199a564cbab00ba2dd2562c3df227d2b067d58b8c957b1a042814ab988d631ac36f82cd15192a8e2ff850287331cfc1ca8398802f005c5514571802e4a0a01bc037002e15c255ac01724492ac601b80171581073e00b8037039d226e00b889a955b00dc00b9292955700dc00b8da08fff005c01b87fe8fdb005c01b87ec935b005c01b89ac9553005c01b8c4e954f005c01b8c8e9447005c01b8a228fd7005c01b87ea94e700dc00b8a728a1f00dc287412f802e04ba552c017006e450254ec037002e334a54cc017006e3d82506c037002e2832256c037002e12b2381c017006e1c0a4c8c017006e264254bc0171a91275601b801713a92a5601b801724b11fbe00b80370fdd0b5e01b801705ad182600b86088c8f00dc00b8646952300dc00b8ecc951b005caea4a5f806e005c88a4a4f806e005c71545cd802e17320fdc01703f5292601b903e948b005c8574a01802e30a21edc037002e0f6a4fbc0371a21260600b8037207925be00b92f292c3005c01b8d92929f00dc00b94cc928b00dc744488d802e00dc446490f806e005c962490d802e00dcb30474d802e00dc3a648fb802e00dc50048ed802e00dc84048e1806e49da46bc037002e4b9a45bc017243522ce00b894e915f005c01b93de915b00dc9594267806e005c13348ab806e005c52f48a9802e00dc5224893806e005c8ff4891802e2b9a447c0171c6d222e00b920a910f005c85f4833806e43121dac017006e0ed240fc017006e38fa369c037002e1b4a3edc017006e415a3e3c01722d91d3e00b803721091cae01b8017195d003601b800c8e2f00dc4454705806e3902377c037110d1a0601b8c0c8cfb00dc00b8bee8ccf00dc00b88b68bff005c01b88b28bfb00dc00b88928bbb00dc00b88ac811b00dc00b808c8b63005c4484575802e22ba033c01700cd151e00b88aa8a4f005c6084503802e388227fc037208513ae00b8dc889cf005c01b88a882e72ca40b98d16899717f441444c9806e23b2258d383178e2e4c91d80cd0dc511d63fd9463064509c62f69236822b0dac08a836684db1ee476082d91b990926642920d1a1604520f1c3f124621922093c7690aaa149a042cb6b23ca2d7a041c59b170d00f67008b92807329dca244037806e2b142588c00806f12c401b890b1ca100de01e8aa509c2234423a8abd007a2a9401b8039156a020c54e8a4f152a31bc6028a988107020c55488d1007a2a9423a8abd00723bdc8dd8a948107234423a8abd007a2a943958037007250c454d8a99152a020c6378ab4810700f42708aa4807b09242588aad006e00f4554808304e22ae2041c26d153a049c54a8aa909622ab423a8abd010a020c0f1802d10de21ec5648acd14d62ad2136c47501822af2093c4c10962)) (q (ReplayFast.packedGroup 6 0x2474547401d80622e9c0298b33005e2ea40168bb101b200745a5815510f617ec3b581290832105c7bc80190ae63db423a412980622e9c0168bb1005e2ea400e8b4b00a62ccc2fd876b10f6055469380d9031204a410e807b055248bc60b898301921ef4990421d805a2ec406a80d900a62ccc0178ba900622e9c00e8b4b10f617ec3b58155031204a45d588350eee1de42708b7506e6084c53681710316149c7cd8f1d04ba0d9c1c88b19008e224c4af8a2b145237fc33e87c7092e11ac40b418985ba3f9c201818b1e3905560188ba710f6014c599802f175200745a5821301b200b45d88a6d09c20dcc1f08b750bf61dac0aa84050832105c7bc80190ae61fec18a843712be342c4498b1882ab21ec7c983bf07820aa41578867025209741b781bd1ef2340c00c41298e4a1edc3fb401d871600c45d3801d0bc204a200ec02f00a600c45d3801d15263c3c2ea812990f6207200ec02f00a6006c1a78d8900622e9c43d891c80370d541a99657078a02a407b81890036007407440d981b22d2c5d6802d176200c45d380d50252069c5d540d9805a00bc0b28bad1762014c5998ba926fe137a018c69100a6036401182eb00622e1c348805302aa2c641cb82b882ab03540178ba9100a029c5d88043175603640118053166629b4a519091106a0dfc826865b0cba186430d8aa281b320140538bb1005e2ea40298b3301b22d2c0aa817782ca17ea0aac805014e03640188155170d0576803858482ab014c5998b4b005e2ea45d885fb0ed6306a06cc0d5100a029c5d88031170e1a440218bab02522eb41c586bd01b104a601789fb175103662bf91950b0a2e5c5f1897d1591030e12c809585623c9a018c6910b2602540168bb101862c6406a8a0500a62ccc06c837f03ae41345a58023071600c41c5805316662c641bf802f0b262a3c7a383c907da07b49c08f248187014c1c88d730e7a18ea04ac691100a2e5c809809516ea029c061411b88b21d82061c02f175211ac2c986911762281475692a31756010c5a540958d222e5c2c980d500a62ccc0178ba914da02545d5802d1762281445b8d751102290439e8bad0f4610143ef90070ffe2d2c6c285f1018502568dd86910b2620140539013140a010c0ae4053900a029c0948bab0e5a025408d8a05176200bc374815510fe17ac029823482ab05dc094c095023628145d8873f10f604a45cb887f204d04a604a811b140a21ec39f812921722dd2094c095170e046c502818d01aa2ec40178ba90dd22c6443d873f130e2d2c06e86c10c3a29b42358e4f1c5e35b43bc8f5106ea253a04ac09516321cfc1604095a69e09145a58c05048a2d2c04a83fb0b0902565d58129048a2d2c08b910500a60e540aa857f172e00b45d88499005e2ea4360869114da1cfc43789ff01aa404c04a8e5b1e8235c43d8821c848b045c0178331048a193c5d542458afe2e5c0178ba90d8204a43488a6d005a21bc5d880d520260f8483d838f080a10340aa836709323d0410ec239154e278c6b14129974e21ec094417789b62eaa094c5e12a4d046e9a7811b169604a45c3802d0e7e21bc43d8bb1174e37fc51789cd05822c640eb838f19ba404c34e4155900a2dd449d8f8a823704a45c3857f1eb204a45c3910516ea0e540178ba9172e00b439f839910de30145d88c67174e03548098bab1632075c24c90090d3a3b7c01189cb0792278c08d883b1ac504a60bb81291eb22d2a094c02f175204a458c817710422dd42358155174e00b49518bb082ef00b45d88155174e04a458c873f10de08745d58c05169637fc5158a2f1ea233b44e6824516ea17c41d58176848b00b45d8821d175630145a58dff14563d440178c2f17510876437873f005a2ec40aa8129163200bc5d4821d16ea09145a58afb172e404c756424588d626aa10ec129050e2c620bbc177172d05561228129825200b45d8412982522d2c7338129169605545ba8cc90bb217ac8098ba7072a2f9474e415582522d2c0178ba914da3d647338c0510f603545d58ba70d8237dcb28877902aa272c4e489c713c6339c65f8cb915a2243c217884d0f6217fa0aacdf70ef21b04b2881d708d63a6c8aa859713363d4465f8a2b121a243c9ce412981ba00bc5d4880502522dd479d86a9060904a606c8bb10662045c611827b10d221dc76e40d981ba1aa42cc406b8f464ae2017c02f00d621bc06a406b805e00b45d8821d00d61cc443d8ba701b203045a5842308b62a6c9518b8681b31cc40358129237a0362094c731153601aa06cc02f108e00b45d8806b0e6221ec5d380d9172e290451b8ce7147233b48098a051bfe2b248348b4a81b310141c88a9b1ae62e1c1b48b9701fa258c0aa89a880d700bc43d873100d603643a8857c81b301ac58c802d043a03644238bab05d6008c5d88b4b02522eb45d384110ed62fd45128cbf1aea0a42208cbab174e00b406c821d108e0bac0118129175a1b243d2948b16ea396c148c57f172d04a63c08c1a81b31cc45d381d7043a2ccc1bf8bab1666211c402838b1b0a33747b2933112762e5c80980fd008e12640948d9911a101ae016873116322e9c10e8bb1170e343c5a5804300d60a44113838b1c5a3afc06c4291843a2c645d3802d170e2ec46878b4b00861cc483c838b1b0a4cc42df85f480d71cc4035421d852208745a542918522) (q (ReplayFast.packedGroup 6 0xd742ff82e9143e22745098cbf142a339c2d7851f0eea29b430f85b111e600b45d78913104e457c4128a050c2229cc5d9866510e619d48f7839508720e5e177843e872b072c72481170d710d765c3861f14da2b5a182c4fd0f6e1afa172c5c106320f8c206816f087d0a1e50f889d142632fc50a8ce7121e140c293884d155223c41dc427b87ca1372012c025005209da132c38521b507a639984830bbe15ec62a8a06834f395c50f889d142632fc50a8ce719960e0c4948cfb0b2e17fc4878827088e2134554843682e728744e68a13197e21520a8d38d058a23720a4d2110a0504f634b801082771bbc4c7402d805a164c0a881a7027502f60ef810b029100b6008815110f64d3c13d802d04ca164c05e813d19021c9482980230baa0dc40b9957305a60b946d48a2b13ae24f40f48b4f13d22d120f4c593064a07a41d4427ba05a05420b9c7b723f641043c38ad31ff2316a016c01104ca164c0a8818d01aa02f409e802d0e3e008c13d95731486161c7c68259213643b4227905f0f4605cc14386a71a2d0a1e52c8b4516a62d24587840b1e2a584489d8a83147228fc30e877519da227424a864684f73e3c0a8426589c205420cbc32507b60dd4015924082a309ec00885931db100b601680bc825b0544060c8df0cf900b609e8781025a55444614003805a000a002c1971659000e06083790a9a03040018b25050e09ec5ee826506f2010c5ab800506b9000e13d8bbd04ca0de40218b57060a000a1c8c1530781030613d800304ca03045e3813d00460e545ab83250a5e1bb41c880c1178e09ec132852f167e0e54376813d00462d5c19280bd172603345ee95a506e60f2c52392d5127e252461883ad21920a3c3b58870872b099402180bc87232f1c5ea923b23b212c20b7c16f03b10e3e46b8502871726242ff8cf882df177447940c186f21c7c060816f17610de613d8e6500050d765b6813d000504ee13d813a869f02dc0fd430584f62f741828b92827702f400140c18182161c5d840c1912e03041c58b57071e09ec6448b25172613845de94c1112a0bac502813d16d9030613d813b19122c945ee8a870ada2e4c5de94c101822d5c44a8a05060b04f4970802282771cdc1bc830504f653045de8c89164a1cdc8c88d8528662d5c22880bd172604ec44a43058bca41b209dc611140a179409d42dda1824cc20ffc1ff04b90b060238c6e85731e546ed42a7923219f2145c18b01910a2606b80df157909962c08010846b0994008412b808e268c11a812a84f7040c00842498c863dc431882a7130508761bd821c848b0e34084836a846f15d44954235919a199a10ec21319b507b61f0834b2442033c371845b156d03ae027838d03da01ec53d8477043a092c08480ea843b0a2416d828a83db11fc2b584ee839f402c55d8689037605220c4c38d1fa905de0459010825304a40aac011175e0e044058a1f113a2ecc20785c114da28546738d79142632fc494808902aa18742d888c70a4e25ec99b843907a22d842ba83c9087a0c5442687a3109e06bc3298d2111da2d2c4138b97143a34ac50d8c3b1a6a164c12f8189163231f4092804704d616540bb8b750dce252c2bd911d17522eac3998bf10ff106262eb810d105e0e2465a85c928d20d4c9998227003505560088baf0702202c50f889d081e17045368a1519ce35e469088ed142632fc99b843907a20554426882914da16c4463806713f2149c4bd85750f4600445d7880b143630ec50a8e0102ee1b5c8fb894a82ef2e5c0088baf100202ec47280e1001607dc0f8836516ea128c383911d175505560088ac3175d052e28e8596825300445d78381101628546738d790d222ecc50f889d142632fc50d8da7172e29b406c8663111a27144df8317273e103447a83a717561704426843d00ce1e8c0ec861d223a20a45ba8519094d03660088baf0702202c50a8ce71766284c65f8a6d202a213c425844716c210143d180c7169603642868035261a2eb47c98f3681b310145d98011175e202c50a8ce714da243c1f18a270eea41fc5d640c7901628546738d791c3626b45fa40a787c64e8451340539016284c65f8929142a339c6bc8cfb1a42386c4c88bf5081a26b2018c74107fd00be39387bf018e517200ed0a10023014c599802f175200b45d8801d169605dc0298b33003a2d2c0178ba9005a2ec4001886f031a2e9c3dc88610022106c011401186e6084c54f80110bf624e48af876b194a14a200ec043175600bc5d4802d1762000c437818d174e014c5998a6d003a1cf45ba80310046351c1c580a7163203645cb85cf170e28142358cf719ce073a06cc1d706fe0f4406c86190c3604a44af89cb087210fc4d192e908120c6455141298932011c0eb837f0d8223544c289e31c4a31bc8b888d9122a082c55840d987a233dc76f81ed1456194c20289e310ea2192053c0310046014c00e873d00aa2dd4001818d005a2ec40178ba902962e1c502846b294900c6021800310de0e741e98236803b2f9c001c01d004603540298b33005e2ea44028a6d014e2ec43ef80031696084c19283730fd5000e0188ba70006303c5c3400380622e9c0d38bab09c22dd406c802f17520e2c00140d9805a00740188ba700a600bc1fe838b01b20d741708a93270221ec6a385d5049103660188ba700a60e2c43d81a7181e) (ReplayFast.packedGroup 6 0x21cc2e145d599d21492157c2af1f0d170e33a84e324bd169627e8b4a8b070e2409080f726150d763fb86ab0ff103662b68bb1050a00445d78671176619bc29084210ca6202469c85a5142a103c3ef8ce701b22d2c6ff8bf50b860a2c15782ab175a044446b858306b90a2e60a828b078d170e210852106de095479b40d9884214843388bb300222ebc2b68bb1050a194c69c85a5081e1a44a288b330b860dbc12d8bab0f5e15fc06c8b868adb15b42e7d385169515b6096854f8c822d82210c54f084215b22dfc1d925e916b62bd87330ff915b62a7809f038e194c347856d176516960088d0d175d15b60088baf061a105c5b0812d202a2d2c51c8cb51a42395c58c454f880a19d45d9865319fe0072271c54f09c62eca2b5cb4b025a2d822a7c7a300222ebc3298eca8a9b3bbc5b04509aabe14222a1c84d03621b047898edb19722232297c1b105f2223227dc57b0e661fd2055c2f50a21016615782a90156006427d91a100b114463aa87570d9e14442a08a3509e9149614284b0834f00445d782851012285469a8ba91222339c5368bad05a62b9472a852527050286023849915221ec465e884c806f0a140088baf14da069c10580a1006e1b1461945298eee149a292ce1515d9127651c8d2109610a1624e8285170e13f60088baf07020e0c27e8b3289bf21b42ff4285893a0dc4292828528fe2ea2142c011175e137c08b849d0862149412f869106e200445d78a6d00622dd423588071e32574c50a8a1b0c3a339c6d389a10a4e0a12292c0110a4a2eba218c011175e10c4292c381166510c624e8431175200445d78525170e209450290c1019e36d2218c011175e2e9c2928b87104a28145368807142a28746658ce7139a494c6fd8777105a0f94218859700ce11ac4cc83488a4b12740088baf070613f602d8b1889bf0e0c58c44dd8d8232e4511449d80222ebc1bb8b4a88eb0be4609441d976621cc1fd43f59fba2ba21f6c585170d05d61df83c707ea0322096c3cb064a0e740088baf06ee0fb45d987df15ce3c5480a8d19017210e421b933715520bc446085dd138210b450a81791a7a251c3318345076a44dc0ea81d722c102e61e5832512be257449e8947068a0eb489b82f7035602e40ba812c87db0e741f68653083910b60088dc3175d0fb60088baf06ee202450a808707fe2ec20bccb61142a021c5d883ed0ca60ffc0088baf06ee2d8419283cb142a34f41a28a1f113a284c65f894717661f7c3308437087244dc0bc88ad0172322a20ec011175e0ddc40483ed96c228545098087197e2ec480a8bb306272d844358011175e49841ff83130d060fb4675886117561ee48018bad0d9210749f48b4a883b21ac1898ba700222ebc757941f1632184475343ed80222ebc4358313174e0ffc0f3885d0a9e10745a5929107ee2e1ca0f83ed0c222ea47538b19071210b43fa84750e823d5c78c441d83ce10140088baf10d62d841bb83cb1b86284c50f889d086e0c5420e87930f062ea492b8bac87ff49bc62181e6866b106c3e29003157607041ff421b80222ebc58c8e57142a339c6658593040e086c19a8bf516ea38bc3b587330e19086e36a832f00222ebc58c8e57142a339c6bc838314da127416585751202312410d449d8daa081c0088baf14da289c3b582cd219e15d42b88bab12021b2410d81f11295122e53682cd0b62231c29389970a06262c0088baf0dba1b5441281650db21db42c9880b1436369c50a8ccb151a097c2cb80a10b36252c30886151e2e02ec0d384a70d022e5c08b9089088201445ba85d30af64a345d584dd091e1274997848b00ee487c439812889bb286c61d8a1311ee359c2a184f6834f00445d78a27059a29b42d888c70a4e265c281898b0ed6202c50d8da7142a332c348882509be137436a876d0db2166c0b292bb03e202ec5468681094e13f45d587b721122dd4393857b0fea21cc0d38bb289fb284c4858a1b1876324424f84f711ed137e1668575120215c410d81f10da22fa226ec011175e29b451382cd0dba15d42b88901043607c436892ba89630044851432f80222ebc6fc8011175e18741978b4b06ee49c4405851d1b350cbe0088baf0c3a33dc5b0850d065e0dc41c18b19027e12c45d4432f80220cbc5d744d78c3a0ddc048880b0a3a328a258c77708da18747a9882881431b7405044a78b36574c07044a39016284c67d8ac31545125e83b84a489132e4c70d8b9081e329dc9d8406981e231542418efd0e421bd42448cd11fd62864698876b092e1e4c3a88dc7094616b431c806905d630545b589e516d9128e2f3839a81e331542418efd0e421bd42448cd1274a34c42d284831af61f740788a06892f1c843e78d6886c70d8c742448989062c3222fc7b70ff11146046895688471dac3c68a2701ea493a20fc6c11ac62454609441da4aa310a208d40127fd0ede20f841d00321f143c18c430aaa1d941db883e87ff21649d5836e87f7135c7ad80190d062b1a1f6c79310c2426439a847483c7507c081804507e2398c324842d03c654f41c9965687a71e4c8d5871d045e14921dcc829105a35e4167851d0ae10ea65368b870c3a149a0d1c437034610fa19acb8701ba00445d78ccb0b32166c22e8335100230fa19acb870c3e332c9a48d3d19ce00445d7837d14da252c0f8833506521a04304882a8733)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c4ba899925a611ca0a9c5190a3a580208ec011175e00245ba8809142a339c5c3869114da047441583c907c62ba429d8ab50a36580458c411d9012287c44e8a1b19ea209c28f81630f8e188420793a106320b3408e40e580222ebc0048b7500762ea43488a6d025a20245b08a151436287c690864119ce33d444e8bb11bfe2fd4476876b0a3e103420780e50f8e188410793a1063204764dd900511ea0762072c3e100222ebc4048a1f113a286c61d8a151a7a29b413d81812a760d2c08e88010652081c13090cf17562a74383403b848e07b40088baf050a00245ba8809142a339c5098cbf143630ec36a803b03822d843488a6d175603941e4882d02c60fb45f188490a8503960f68bab00222ebc142800916ea202450d8c3b142632fc76d86c11286285494e8ce71342287c44e81c116c21b5401d8b870d2229b4072882d105618440b187c70ed61014207817104f63e4c1e083bf0cfa17fc18a82a900b2259c492807b037615e412f85350e8a11ec3fc81531ef103960088baf050a202450d8c3b142632fc76d86c11286285494e8ce71342287c44e8a1d1a562e1c53683e507c2288c2a385751696103c99b88c5125614ec21e8b190636011c072424783822d840f686d500762e1c2c282b104b2091c1e48c1513ea1da2123c1c116c200445d781ed0daa00ec5c3858505620a144048a1519ce1a44536882d1056058c3b584051eaa0a2c1b741ed83822d843208bb0838300245ba8011175e2e1c3488a6d025a2d2c27e8809142a284c50f8d35197e22740e081ed07920f441e68bb10522091c28184691c96314c3b58acb17590a464948290848f3c5446b8c53175907b62058809142632fc68c90151e2a287c44e8a15128e34d421c8437034a22b417885ff155a23bc49281d903da091c28182c5271a0af4a0b86e0848f0bc4032831a83db20245098cbf1a32286c6d38cf5142a34d4050831911f6149c3618bde838304b45a58b8709fa102c00483cf0872072c0e98b190bc60e2402d80551dd5058e50a8a1f02c6339c44e938d1055058e50a8e3519ce54bc3e3400983822eac5c3800917521ccc241905d175a1b242bd85df09ca123c06c816317620a140088baf1012286c61d870115e61e8c5d988730b5a13ec16f8a56801303645c3816317620a140088baf03822eac2ef84c10d2229b43608809142a286c5098a1f19ce30ec65f889d048e0fd44158e190ef21ddc30887c7259a38d40be827b10e60bbc5d98cb9081e1f7c2058667011a25d449589550012098493e858510922f8a004cd3d19ce34d40f686e308de002400588e522150fd6348801101b22e1c0b18bb1175e07045d586c1048e0a144048a151a6a130453683c907a20f941f183e116c22d2c1fa8ee30ed61ddc281806712ee1084371846f0012002c474910a884314ec58c874700222ebc06c816317620a144048a1f113a284c65f8a1b18762854360857b0bbe29b410389d906b22ccc02880f5084213bc9978fc5091e2ecc6b38707122a32e41308a0d081e3632210c47708fe1422123c011175e0a144048a1519ce34d436a8a6d175a2b949c18e551fba2bb20e0cb8701b200445d7806902c61c9c5d88285038230ac0b28d1b17ea05645a5403b850a00445d78ba90d22202450a8d3519ce268401d41c181b22e1c0b18bb1050a1c9c008806917521a445d7802f10122ecc50a8d3519ce268401d81b78f9e47ea01dc011175e2ea45368bad00762b9472a8af1159500be2bd8873005d03660088baf0a9e0a14405865309c603642e18bb30a9e06dc0e08bab048e2ea46038b97084228545098ce7197e2684494844706ba2e1c7fb88f908533e0c2c2435d850a00445d78b9714da35e42514247850a00445d78b97180247920e0c1b70a9e170c5d980d9180e2e5c21084e30ca614945098cbf202a24a47ca8d7716c2111c5d681c104be3f9c1238ba90e661e041ae42478ca6153c2e18bb301b214945098cbf1aee2e5c4948447202a2d8427184211f2a2eb480385ff142a339c536929d15a20fb20e0c5fd1376023449581c1169606dc59987410a9e0a140088baf0b862ecc3298a6d070e00c458c880f142a286c5098a1f19ce30ec65f889d202a2d8425b8ba913420c6c9138a2283832ccc0db854f050a00445d785c3176603645cb869114da0f840298b87037631545d441bb9012386450a8a1f19ce4a7444e89a10c420c6c13d41b78a9e0a140088baf01b22e5c329880b1426242c564854f00222ebc1428b7510162854673842916962fd427181bb048e2ccc6158eb3036d06ee2e18bb30ca600445d7854f050a03645cb880b142632fc536869108522d2c0298b87142a339c5fa901516c2212c223892912162094603842109c62c642f185cf0a6e00640dd81c1038a387c91a45cf8df617f450185b30f66123c3a3816b007510a62e18bb30ca600445d7854f050a03645cb8b751016284c65f884b088e24a44858a1519ce34d421084e315921beca2b8b33048e2c641c48a8b0a6e15642fe816b14062ea42d087b2848f00445d785c31766194c2a7828501b22e5c4058a13197e1bec42584471252213c50d8da719ea285467384e30d22011c8c6874d0cce17f42478341140605ac12387b3175210a472a454f80222ebc5d8854f06ee173a2a7cbb10b862ecc32984b1142632fc80a854e8b87) (ReplayFast.packedGroup 6 0x2d8420d80d9175a1f240ae40d9818a2d840088baf018e03b45d882851016285467380d91752395433d83c9040e3f2c9fe8c3881b301a438e857c818b00445d78009018e03b45d882851016287c44e8a1519ce2e9c1ce85e9169633dc6d48a0501b2101442d9183018a2c64606816481b300240768bb100222ebc06385c7050a202c50a8ce701b23e0c12c8143157503b6076886b19d503b6063865308360c4a063c011175e031c1298b3307023cd40088baf19be031c12c82e316c2339c06cc009176233dc2c28a04818f0b8c5b087bf1e6a4ec45d88ba9050a0f442588a1519ce39546d48bad0ed617dc571855301d902866228baa80bf08b466687230de614c497b404d835e293a01bc1ad036216d2017c12d169500260088baf0012164c06c81c1050a00bc5d9887300be09b45b08bad07a200dc5cb801d142a286c5098a1f144e339c61d890b113a33dc0268439080a102443283990f7e2eac3648c90809b07040088009006e007450a8ce71af2164c0178bb300be2d845d78cf710e609b45d6828507a22e5c5138775075223c43088a13121603643488395149a16d40d28398806f07040178bb300be2d841e88873050a00445d780d91a522c6472b8a15143e339c44e8cf70c2200dc20281e7087215cc19e4037805e2ecc43980d910c500be0e0828500221a445d78037175a01342d788091436284c61d8cbf005e2dd43cf8bab0d924e7c68a8f951972103c446402f805e2ccc0088baf03820a144048a13197e286c61d8da7009a16bc01b8bad108e00240948d1913121eac2028d390a8a2bcc2668bab008e014e44f8b18805f00445d781c1050a202450a80091a7a01340178ba90e6a0e8c58c821b032a18045a5404d806e2eb40e0800914da2e5c00e8a151426339c65f8cfb125200ee2c88a72806f07041428011175e346c0178ba9006e2eac3c0874703820a1400880090d222ebc5368d79007634fc5a58dff17ea18742b88bf505920f844048a151436284c50f8d3d187632fc44e83e7273e068c65c80c6807700445d781c1050a00bc5d4803717562ccc404803b142632fc9cf8a1f113a286c61d8da719ea00246bc869114da0134202840f00a61e8c7bc884b220604742d78ac319f630b41ae852b05ca25cc38280a108e2034c6db411d972e223408993270e11014e0178ba9006e1e043b18761200e0abc02c825d07820dbc07e8053172e0444089833e80a700445d781c1050a00bc5d48037175600243488a6d00a64b745a5906514164c32026c011175e0704142802f175200dc5d588090076284c65f939f143e22743c08009109a17043d1876305623cdc5cb892906b900ee50f889d142632fc0e080091af20a142c98b610fbe0f4408e40378f021edc38e8c2b02d60c142bc864a805f07041428011175e00243488a6d1016285450d8a131996339c67a8c3b197e35e401d85af010201345d989a115a233ec494890f006e0d74539884f109a2eac17d8bad15520a1c6158b3304ca00ba026c011175e0704142880b142a339c36a80d910e6017c0268b6102ab0b4c6d4404d85b2218a01bc929144500be0088baf16662dd40e082850012202c50a8ccb007602042d78ce71af2284c4858cbf143633d469a81ed0d2229b437d802f176605544d08cfb06ba111cb328037050d00ee0088baf03820a14004880b1436369c3488a6d172e0cbc1238b1900762eac3cf8b7508d601343618db7175a034c6158833225e2cca026c011175e2e5c01d8bab0f3e2dd40e08009065e0a144058a1519ce35e469a81ed0daa1a447478e15034e122c615820b166500ee5cb81c100120cbc0088baf050a202c50a8ce71af234d40f686c100762dd47478e151892122a01dc6c100222ebc5cb824716320704004832f050a202c50a8ce71af228746958a13197e286c61d8a6d098200ec42389a115a232e49cf890f0bfe04a4427804d18f9091e0f68b4b03820a1400880d9175e32d408685d704723cdc2e48259268e2eaa0f6c1c107c20a140088baf001229b44058e1b144e285430f87791a6a34f4940920f25760ca454a83a11b6d07062b68bb082c7166419d859b0a36119428186ef0652438208ec439105610dc416938d075222b201dc57b176621cc2e9841d1cd6307c5b0400981b22e1c01d8009176604745a5812d16c221cc777411d970e00ec0088baf10122e1c01d8009176621cc06c854d142a339c5c3803b00122ecc9c28bb110e603643488a6d07a233dc97e816281cb4c342428bf8807700445d783770b49002624e8b8700762ea40728b3317fe2d2c0968b610c822ec40048b750d2229b408e8b190afe0e345cb801d1252286c6908da711da10142068f851756477c0ddc49902a717fc943874c823b00ec5d480e516662ffc5a58011175e04b45b0864117620f840048b750d2229b44058e1b144e285450d8a1f02c6147c69e8da7113a1034207811d0c121f1c31085ff27420b344db8989069625d40918472823b0f8403081d324ea3edc4aa8327124e23f410c40e580762ea40088baf00122dd45c3825f01ca2d2c6068b19101e28545098a1d19ce32fc6958153176204741f290e91059054e32083d318a61f7c5d58d15175904760088baf00122dd44048a13197e286c6d38a1519ce03945a5803b170e1a44536811d105a20a41e483e30a762c6402381530a8e)) (q (ReplayFast.packedGroup 6 0x1aca404179886e4e3495785030bfe4c6c178948082eb074401b843882cb002443581e307fe194c189415d805e00445d78009174e2e1c4038a1d139a284c50a8ccb022e00545a58bb314da0dc42188bb1018a2eac36081652042165c2cc894b08d6526405d83f116c20574460899501c207541a44165976600242188bb10ed61844730415d8ebe324c0ae414380222ebc0178b87002a2d2c5d983c901122ec40a18381166603144ec950f1756081c067880711ba28543b58ccb0d3e210a0a1c015005e02245d883c91766050c30884c482bb11944fb414380122e9c0178b8700222ebc4058a1519960574810814282bb285466592ab170d050e0178b8700222ebc4058a13142a00540448bb314da10d4235846516ea050c4598503192627dc06cc6c101b1050e0178b8700222ebc4058a15199634d400a808917620f245d983cd059e30dc5a58b6105761b54985950f2cae4e04599823315fa2844a838bab0fa612bc38d408980222ebc0048b87050a3c5c4058a151996165c08b828500222ebc004880b142a339c41483e314da0f943bb8547118a332c41284650112001c070858a8113339c41487770dae12b4700402f805e161200ac01517622ecc0a18088827704ec27a41438e8e00240968b61083621ac93783fb066a2182044cbad002a2ec40968b6117661ee443583b710c10056044801482532b245cb4015823a00545d640e386521bba044c52500122e9c0088baf142a339c6ff861914da3ef45fa87750aea24ac2e688c515ae254c08e83e1176603145d58a1f113a28744e68d2b143630ec69e859306ee04b4094834306960ca407181d71fca255492e8415011206c40d682c1128904a65368009174e00445d78a1519ce3ef45fa85cd11fe37fc30c87750a4e2b5c3b58a1f113a286c61d8a1307c204a45d486c9023a0ddc1038931064e0ca410c868124ba2c245ba84930e02577c3d38261034619f2094c5d51ca904764128011175e002408e4127824e196c33e4127942a284c6738cbf09ce212a07acbad0d922ecc0048ba70cb62eb43d2884d21b21d6c57994f305f2112427a89651121005600a8584818f1dd41ec8a2681573cdc1588f54805f00545d681eb00122e9c0088baf14da50440178bb1050a202c50a8a1319ce242c093861b0c3202ac2da85b3018e20ac1f18503025203d45d441299a6a29b4361894b017e1a042218aca81eb00445d7802f17620a144058a1519ce031c5fa8b4b10560f2474982270b5203d46bd86f6818f29b40088baf00122e9c0f58015175a50442bf802f17620a1409380ab1016284c485801f0ed60594a458ac90e3a3042055c80b142a339c32a8659018e02aa093c011175e00bc5d8828510162854673801515ca20a44168dff0ed60f245a58e93044e16a437b40ab9016287c44e8a15116a186c30c8695014e140c48b85ff024e209c055843d1552319428840ab85fa02aa093c3972585031e8e283d119ee36a496186190eea101c293872a805f00445d78009282200545d680c7176646540938a13005d049e0048ba7197e242c6ba884f0b6a2eac20280fd1f0503660628baa818f0074a08929110d62d2c6f6841102f100be4058dc30b4900560178015018e03645a540c7818e4a4401740d9825a106c5b040c780222ebc5d882851016287c44e8a1312162ec41428011175e005420280c7175600245d39411024e2ea436080d925762d841928b4b07a2460c21c92c31632072c2da8ac90bce0e2407e8aae824f287c44e8a1517620a140178015080a00245d3812716c207cc5a5822710a2460c58c41278562541c3c08f5481b300bc20d8014805f00445d78db1002a10145d98009174e2904a084015802a3c040088baf005e2ea40638bab01b22ec41428809142632fc50a8ce700122e9c5368bb3253a2bfca08919514822f8c4c08b6081b3002406c9195003a049c06c8bb3018e2eac0178ba91436284c61d8cbf0f061d8c80a87a316c249f40ba9326824f0364158820116c22ecc2c98011175e04b45a5812706e20e0c1ab80f31631049e0048ba700222ebc076c809142632fc0bb901481b321ac1f986450ad500be00a8011175e00bc06c8b61025a2d2c11380ed17620a1421193350de503b63c480ec81b300bc063801f200e0ac47c98f9b0fa20a4c0c594930f1a142424286f7044207fc1b7402f803e00bc5b090071f263e6c0c5878d0a1201e424280e520ba1f840d98402805f2ecc06c8bb10f0200bc076c249044e38f4242910881b30a140088baf073a00245d38809142632fc2bf8b970fbe290200ac01500121ee406c4015803e049c100900716c200542aa876101da2184094878f106e502c01741298ed62d840088baf17620a141e88a2681db002406cc57f0d0d005600f812704060ab40638bab002a07141b740c7818a031c2028011175e00245d980d91016284c65f890b282246542d98853091e1e8c73d40d980222ebc004837104b20daca0891951209031e7c1825901fa0d9c1b88011175e0024a08919523dd031606386530b8e2e5c0088baf01da2ec4142880b1426242c77a80ed01b22d2c09480c516c2106c2144129802200245d88baf023b0a144058a1519ce066a06cc0c516c2106c0088baf0012031c2e380ed17620a144058a1312162e5c3298ba701b228142da8ea701fa484c58c40d9818a) (q (ReplayFast.packedGroup 6 0x34f4665837714da02248f78cfb241e17fc3338163119a035c06e810480a7007420280530b5e005400e840d00222ebc0048ba700362d2c2168a13197e10bc50e89cd1a56285469e837714da075c6a0867d0cce23340448ef700923b540834089805e2e1a024cef7110e041c1ee93e2803b00245d3801500362d2c2168a13197e10bc50f889d00d62d84520884d1a322e5c3d18049163200bc0048ba700222ebc536801d170d01260868f371f0651a473d401d86ee2b140eb8fe5087a0f741788c490da5006e0088baf00362c641c18cab00122e9c00d8b1903ae00445d78383002a29b465f842f003a10340448bb11016285450e8a1f1a42339c4e6889d1a82029c2ff80491e8a46742814089802a32fc00e8405003601ac5b081210112212c3d180a106a210140358b6102420cc457e83f100360dbc7d18307019204846ef82b500b249aa050c01d080a01ac5b0812106622bf400d80c901424c2a064c02f01ed022665f801d080a01ac5b0812106622bf41f880150036211c04480c9005e160a064c009202602861008f3681130d541b480f7037a49ea00ec009174e0054217801b163201ac427884d1a32022400e8bb0811300245d381d700222ebc1c1801514da202c96190c7143a287c1f189cd113a10f41788049921a4e640c7401d80122e9c0eb8011175e0e0c19888251016287450f8d2b139a227421e843905e22aa41638925129a26541f5806302fe060c3518da30acd006e0178011175e00745d8838900d62d8400d813f0a1a1b540448b33070200540048ba714da2e1c50284271496202c0b98b97142a284c50e8a1f105e339c65f89cd113a10146bc90230b8229cc2b8401b81120e240358b6100920fc429d801a809302245998011175e00245d38ba91d8e284c65f8a1519ce34d41c4806b16c20cc400a8bb10092164c07981770b422a4c5f18bac81130e24198801500222ebc0048ba7014208b45d4801d17620a144058a151426339c65f890b0092164c0a38177109e10144178f85025101265d88009011100761c4806b16c20fc41aa853b019e355c308801d142a332c02440a1871201ac5b080a114563484292817b1761028652d80a106a502265028089105902860358b6100120f241f88bb1140a20b2035c015108e00445d7800900d60e041c18b33163200745098cbf202a0e8c809408ba23229bc575406b811600445d78009174e04b45a5806b17620054205839d108e29b40648b87101628545098a1d143e05cc6658947197e273444e8f15202a1e8c80980a101da2c641c48cb501f20754095807700f21434569815d086e0f3428188d727a62eb20aec40b115a10cc46f8527057a4612095c389223229bc6f240f9887210f435183c9079a0f3c55483550a06033c28a859e81db1e8c2058009174e29b40eb8f2d087a1a8c1e683cf062a2aa42b085030aca1e4c5ba80d98e661fe2050c011175e00540048ba70192202c5098cbf202a3c5450f889d011605cc50a8b87081629b45d480a103ae3cb421e83cd079e2aa4281846d0869028600a8847001200445d7880b142632fc80a901308163c540968b4b00d62ec458c8cb5074602841c488470012404c65a87a30df634546798bad04060ef2064c011175e00245d380150b2603b2045c011175e00542058d0d00222ebc0048ba7018a0f34205884714da404c32e865b0d2a202c5098a1f197e227478a843d05e219f4443808a818b102c63c92c1202901ae00a840b00222ebc0048ba7050a01161e892c31a19005600480451762149450a8ce7002a031467b4015802a2d2c0358ba9008a2ec45d98525142a339c0088baf00122e9c5b0841b01922c640178a05105a3a9c1e486530f2230e46258f0101ee377c7498f7281932ecc00a8b4b008a2ec42928a1519ce002406483c9105a03160178a04808b01ac5d4804501b20f245d98011175e00245d380c516320e0c0eb84b1143e22740ae40c5976600545a5806b175201145b080d902560fe4062838901f23c3c06580e905b904ae88c83c902562c641fc8164825700445d7879d08fa1bdc1168b3307021bc4103844100122e9c53681d7101e287450f8d5d14161c7469589cd113a18445ba8bab134610e435182c106ca08ec2048563156204aa06ccf071765011600a8b4b00d62ea45d9886b008901ae06c802f00222ebc0048ba700d62c6472b8a1d139a285467386d517662ec45028cf71d362b945b08653124103660088baf00122e9c0358b191cae287c44e81d7070600545a58bb301b20f241f8815d88721014189865324dd03665d980d90ed6398a06cc02f170e00445d78009174e01ac58c8e57143e227450e8d2b142a34d40eb8383002a2d2c53680d9040e241c1ac80cf024a050c36f846d08ca252c70081f1017e185c1338a8c82871b6c6db40d980222ebc06c8bb281930e2420d8a6f187203241b440d9818a23745d5406b828600bc5c38011175e01ac0048ba703ca2ec400a8b4b02ca2eca035cbb301b205740178011175e2e1c4038a1f113a284c4858a1b187628546658143002a2d2c0358bb282f3151c54a88c5094d01ae0048ba700222ebc8108a6d018a0e245d5806b172e32d44178239080a079ca408439086e4e3429b81d103aa0bc4551406b818a2eac0048ba700222ebc8108a6d192205d40bc840506d20d9c07e82390b6a) (ReplayFast.packedGroup 6 0x1cc45c8141033257ac0278741169a0e8c8538b49039e039c4038a13143a32fc48589cd1aea2d4c3c18193168e0a440a784ef013a1eec23b91b315de0422148c5610aee299ca0288888327164c2d98009091e163475240e781ce064a0e7c3a3052106663a092ed009e06641d181cf07fd050684685db0bda04e40a08193a19a2d4a0a0c5db169217b409c90190e824bb41b88293100e284c004890b0b6a03f43c194d5003210641b440e78f06013c3a08e1320ba282c1108479280a19fc084884301ce064c0a04293908e176c2f682918272090e6d88b0480e70a2c07695eb00e617b42ed85e7169a040e1218b4880e701cc08180088487109c5a3407381da57ac145901900e62d341d18b49084e472a039c07320321d04976804f06e202f479e829122fe12a42a98c5d0485040e039810320321d04976804f06e236c458286530b0e04e405e857b1e7a45fc27784a909f226f49ae429181da36c43d180732bd6213478a8405168600243a18f7880e700245a9828b07062c3c45c901906e2040caf5926307462d241488073168a061e5fe8d0680e701cc0278f3d0af617b49b084ef0cd2154c2ad845b051a54fc30786b7030e01ec24082d3110a2d3a148cb491c622d32145cb5706ee07b2001c00322ad0a1e0018488850b000c56e427b80062b52136c00312b1005e0018016810b000c0424265800646a2130c0030b1d0926001896c848f000c15142418006294211dc00322d508d6001965480e7000c039423380065902059c0030165086e00185f28433000c1cd420d80062cf2104c003177507f60018a8083eb000c5e941f3800621f20f6c00317b107960018b7e83c7000c5d041dd800617e20e5c003187907060018b908367000c5aa41a780062c8a0d2c003179905a60018bc4802b00b40018bbb17b22e4430a80ed005e2a043a38ba115aa05fc80480530012063c1f1801500ee1434280850302d22f346b6819b147228dc45b8f5119ce0ee49a5419b885e111c2ff418f8c2a20b476f8a2b144a075c0e88f5119da32fc67d85990b6a45640c6c44703f500560018615150259041f194eb080a213c6c08a39147a3d444e6934b249a1a6c2618539002905fe1f281d51dbd059624f8165185905de082849f0e2e233a0b2c9150f69053e3a092e4827b1d0402785ed26c104b60018bd917a627ac5e2412988a61bda093c7b5023b17f450141198006285a06ac5970b32036c54a404396862db470d80528047321c004400381da08d40118043000604f417540d1ac3a4052016c5870011008630580088007000c01680890042010c5a3402181a2000c016808906f200843198b148043000c11a8023031a0354010895d0e5a0f44205811706ea10dc18a84db0a5a381a068c003005a02241bc80d114fe2c52068c003005a022411a8023165e010c5a3818d01aa00844ae84e116e2102c1e88373086e0c5c21c8a3713520c941bc8a651452320c5c28d190fd60b5c333820901a2046490286ee8087010c1bc410784020b5207cc2a7053503d601780ed82060022050c14f001102262c0800881070824382406dac5e2eda035c02700520d2a02cc45b0a69014e0118b6a805f03545ed401d86ee4a6a00dc69b0d4a3f7428140158a4e4de2008c3e106ee386c4058a270c3618645098d210eea32fc4768527085e1034093400980362d2c0048bb1005e0472004c011175e006c5a5837700d600540048ba7085a28545098d351a7a32fc217801d17562bfc9cf867d1232014c36080590e8e01b40418327041a07f49fa829e810700540088baf00362d2c2168a1300da29b450a8009174e32fc217801d17564e7c02986c106ee3d9c0378b9715fe19f46658d3512620ca438284430dc615fc19c808280df4c8c447406d80b21d1c0088baf003a2eac0298009174e005400d8b4b085a284c65f8a1d139a242c50a8d3d1a6a2094536806d109e212c37f806f01120772037c6c106ee0c9c037820d0c9a4fd449b93890a3a2912036c05300362d2c2168a15241e00245d38015108e404c0088baf003a2eac029801b169610b45098cbf085e4e7c57f8667068219f450f889d143630ec50a8d3d1a6a0ddc536806d01122b14426881f0481022611c801b169610b45098cbf002200245d38015003a2eac9cf8aff085e1014609836f06ce097c98f406d8d820ddc9fa8151042a0ca442493890e0a110c6b34059803a2eac0298009174e005400d8b4b085a284c65f842f273e2bfc33e8919143630ec50a88b51a6a01ac4238bad1f2a38e42e582f301e9014e0088009174e005400d8b4b085a284c65f842f003a2eac9cf8aff0cce0d0433e8965143630ec50a88b500d62d844238ba900a6404c02c884d080a01b45d686c901120284064c5cb015709040fa800b1c85028612f839b1246172a044c10d21f20dba036c7890b123cdc05590071f224c943f08de280b3002400a8ba900a6211c809801d175601ac5b087a30f4a2eb43c9876305623cda029c01d1756006c5a5842d142632fc0358b61002a213c4258f95080a1e8c5d68be30f061d8c9358059078250142918fcd0e6a01b200ec01b169610b45098cbf00d62d8400a88470012007420280532026212c3d1808917523acc0178f0f2cb246aa044c015108e00240299013172e00742068011175e2e9c00d8b4b085a284c65f842f142a)))) (q (q (ReplayFast.packedGroup 6 0xb2430b826c85830fe41f8835506a603dc13142b980a60c941fc81b284d358746ba412b82560eca0cfc0a1078d04ae016812a831b0a3ca0283be82af00bc10481fd064a0ca40ab826d14723d448d1412b81ea045c134819f036606140f6827b02d21dac0c68a39202a212c0298003025635fc38e82b8831b07b413d81e3022e08243b58ced0b6a02fc16a8d7f058218440c68a6685ab02fc07e820903c60fac0f6827b0b26045c0b48053081640541c4812b031a28fc80e889d03da05a40fe826d0e16282c16482cf043601546aa843a858333b42d985391ea235fc30885970faa452c160419f830a07b413d81e302d208243b58331064a014c1ef899513e60cd401783eb0efe067c16a8a39147e3d44676889d0b6614e42b384c30faa166c34c833327410b560f1842f1482212c22384050f46000c1c58eb30e3a433c26082d52cb1067e194832500a60cd4017818d04f6078c104869b134e18444219405033e33b451c884b00061c7404b8a0b05a9067e194832703fa16cc2da810511961c140cf849f03ca0694240892c831b078c4e589c719da32fc67d886d03190fae28c851f0a3a570453343df864a014c13d81e3041249e4194832703da06140fa81fd0d020f7c1ee82c907d600bc19ac86b07fe0cd477943eb8336256c1f5840f03a210ea1f5c8c9020a235c7a68962833732fc67d819a87bf078c10481fd01da00bc13685190a3e11846c58a6684db019c4fc877e84d309ec0f1820903ea07f40bf8ad704d20f840c780f484d306cc30a81f501da0e24017826911021eac0cd418d83c609ec0c685b484d328e451b8f5119ce2f942cc882d066e06ca049c351012e024c749418587e609a41d981f504da00bc36a823b0ee21dbc104876b082a1074193832902ae28e47a88185066e0ce419980df055e4b520c2c2090b32185c157859a82af0cc40fe8d15109a10bc68c83eb084206943d683a90a06237c44383ed01be0f7c0ab818512b910763b581f50ede1dc436a823b04da0ecc13483f3082a014c01781b31afe107498580cf0ed635fc30882091d1628e45208423805a078a210c84d0f5a106a20ec05303660fc419f8262878b0cbc03d4263878a098c083441b885e346433e40a98136041c054441580a600bc36a81f5080a105420d81b31afe0fc41c4933d06a6595c197808a883708240fe83270652103c206841b075217fc2ee867d0a06238c44391a301be0f7c7a881571161106e3d5865b109628e451b8f51116a468c2ba8503123e1a0414d84f318a11056207840d080a164c02986d5041207f40d384110366037419383290182221c30b867d055e1eac32d96288183103c2068895082a196c0608156882b03741ba81d7081e103444a8e170e96196c4d2805707be22ea208c3f1267a048407b835506b20e1cb2b43fb8b062a3a1fac67d12ca1b0c6288e4308922bca1f9c3b303ea09b401787710ede1b0c10481fd005a078c13d8933139628e4494901d071e212a1f6c1b303fa213468c83eb0f461eb41d48503073641621f5c42f0773235c4264269876e1dac0fa876f0ee21b5411d826d07660ee436182688223515c6ac872904a63bfc08984b52076519408843d3988a32d2134c269005d0ee60fa83b9005e000c195832d1e2a28f44e683b707a50f6630b8fac87a700bc20581a5077b00b410481fd03c6360480e849f15790ee619281b3005e1b0c10483b9147228dc51e8a3f19da273444e83b7077a0e24016809703c60964a5d43bd805e0c940d9832b065a069c80e8e9b055e184442183c91e5a0dc43af43b9a02a0ede016827a876702240e043a983aa0744551439b83660dcc019820c8733184441c949881f703ec5924397974647940f643958d924c6ca4342a98d921e9c65941e983d20aa498c438587c6149a078c0b101e10de63938d68861b32d4186882e86c7078418286b686bf1c1c48a8c13000e07ea0bfc61b02fd0b5e38e82d686bb2004418435786be0d8a0edc38903b50026ad0800882bf057c00443518c6e00220adc15b001105860b0800882cf059c004433f8c0a002219ec60300110cbe31a8008862719b400443078cd20022182c62d00110bee315800885df18a400442e58c4e0022171c50500110b7e283800885bb14040044097812e0022035c06b0c1100960128a0085b3002c1d942d78f020c120cbc3cb032d0b5600f8c10805700ac54c40eb8bce03aa01ec03d03d903ee07d81ec8583145460e4289870a3742013c02705110af639984b6856b110c658427184e21392000c001156100c61c48030855f00ac54a402980522a32156c02b1491022e1c4808a8553179c5f042a78e422632151c7210d190a4e6dc81fc852350b40fa4243996e07f20e7c44f0ced039e80c820c817b013c2f680bd01cd050653b803281cf094c027824280e70ddc039407f8c1e0022039d01906e20e0c58781cf169204e40a080e700fe2d14027807304871cbc64b8e911d0501fe0e7807f1691073e1c18b0f03330e8c80c41938cf2002203fc5af0272361c5a88bfb20320dc4485807f0b6905062d781392032094c45c81411b0e2d120a0d01904a60e0c0398b0e81cf0ddc1c18b0f02160dc4a38836d06ee10641214073a0321d04976804f11720dc4039814101ce02f42bd8f3d10f245fc2ad85590fea426414686b50f063782073c3712032) (ReplayFast.packedGroup 6 0x21c2bd8135036509560c4802f080a08d44268053146e079c04381e5036615ec39981359a7e282464a40d9831200bc0d286c9026a105c181831100a6079c0f2857b01b104d643c81ed031200bc0d280cb8d9207f4065825503c9032e2bd87330de2114c13c87f905fe0c041b7836701960ffc2f6810d026a4d8213cc30b061e0dbc1b380cb07fe17b4086813507d905ee0578023031200bc00181a500ea07d43b5883d03da1dd43b9817b04ba09e40f2857b0e6626c427d42798d9207f412ac1e700a609540f18d051876278c51d91df011203d40e042559e6e0aacaab8255233204341ff41e783ce3c5212ec09b031200bc202841728c62134029857b147228dc04381e513c606cc68383091e6e078a0bdc189005e000c0fa81a50d9200643eb84fb03ca05ec202884d03cf28e44f18d05084505ee0c4802f000606940fa817b0e6a08340f3823904ba172c1018c3b14763c54029822582ce0f1a0f3cf5d06de1aec089810b0ac2078c0d38047053905ee79986f30de20b6c191845304f208840bd418990e6338c93081e70fc902be17a823b054202bc112809682b719cc2de86b6815f1dac01182f504761c7415082ef013a062404d8107015e3c2c4ce8075063a39dc004c31300fe056c8388008863b02744ce8711063a10640de83c2863b0c4c03f815b1e8606fc1b740af8e3a0bbc04d809d00660c8c3fc857b0af23c2c05783f285df29dc01990fd003215cc82487f885430bd4819823a837b06f41b7418985ea08ec3b590cf05ea08ec011876b05c2062415081a91e150a8617a823b05c2026c083822b04fb02741fe827d080506260c4871d0f3e36941fc82a11e1509f611a827c854302bca858d2708fa08d483c816c83d30d341b441a98e3a29dc019816b21fa236ca9284b31eed062638e81e90af901d601182fb004601d42b9876b0476062404f87c10e3a3acc3fc8c030645062601182e5004607d403a80ed04760694017800303521abc358818903ca07f40fa80750a6e03b401781ed0eea1dcc0d281c101ea278c001802d1a0e078a0c4c1f5034a03b4017800303da1dcc3ba823b004601d42b985370c2207f40f487330382098407a8f5105de0c1415081b304661d74202840f1c8a0c740c48e17034d0c7629b809f03fa1dac10687e31fce17fc3fc8ad70ab6037c2ce84e48543184411786f52aca116c758413f871204fa0d4c6c903da1dcc3ba802f0ae614dc04f861103fa1dac17281c104c203d44f1802d03c634140f287330aa21ccc30883051b563f9c202875d141208ca07aca2b147206a203ac07501e9092662389f680eb0fec03a8421082a07b40f181c10c22008c1778305049237fc4168cf703660f24029822f046a55941a98cd5245d09260fa81ed0492197c3308847145628947a882a100a609843a480031cfa1c7450481b2854307f411a922f02ce006417482a10bfe305456b930d225a06ca124c1ed108e40240298235245e059c00c82a1063a30541e482490f465034001442180460bec11d4075882a01d220ec5c908ae12ea20ac2fb004501d6011807506090ffe55089dd043101d603c80751bcd0fee172802287f31c745f743f39e1654940b5430585de0c1403d43ed89da156c9b043eb86260c1c00c43df8ae60c1c35d43c582ce0f0219ac15b00fd0c7e22a91ae85eb008c3b5887905730bec41e426d837e01fa0c2ce9b0411008e01180f482f701041b74023830a05ec01181b302d21dac122c22b219d008e0c281f500460224122826c833f006481d8fc1033d09b6106802d038208240fe81e304f60fac17a899b138e24e48d1826d0b2e0ae427f869b2272212c223838b09861d24453426d83fa1854581826c85eb32fc498874910950b061a8807a857308240fe81e304f62b62122c76b030a05a4044817b0fb206cc39181c1041200cc53b8f5f0de2094c44c844f008209141b781a7080a3dd483e805284a31c8c3e18251063e1c643fc81cf0de1063613d906282f707d40118157834a1b244998a39076e3e5207cc2f501f104ae286818d21b1030602383488047022409581a7004608341bf80ed0412075c0c281f5038205ec0d982eb01ba055c06085190a3e14746a84157859a0b3c6b793a0818300bc1048d0f065207f413686170182055a0bdc18502d205ec115c227012d05ee0c28169025607040d38023041a0dfc076802f0412075c0fa81fd0ed6433c0d2822b0e66079402382b9058207b487b817a858300bc2058053080a160c16042b99c1a34541e48a3926d20d62115c1a50382069c106837f005e075c0fe876b0df2116c0bd81ed0456383468a83c91472267c421422b805e101420583fb00a505ee3ba87730c2a08aa011c0ed005e04ac0d3818502d208240fa81fd0ed6008c3ba87730e6a05ec0e08d0f0c2a06cc3ec822d034a1be422d822b8b2e266c6658f51197e272451590230353243c68a417b830a05a43b581a91a39008e0c281690ed607b40bd82b90e6a06a457a9405004505ee0c281ed041204ac0d381d702d207f43b581c102f606cc192837501ba014c68e820704560b5442183c9280a0d2c28689411a7a335c4ae91a3274209b216ac351078905ee09581c1030a07b4076802f0412069c0eb816903fa1dac3ec822d000605ec029840b1e2a43044ec8a39147e033c1e491191ea2227421d850d0b32)) (q (ReplayFast.packedGroup 6 0x202c50a8a1d143e34d466589cd113a0a064ca8e6903ee221c28182810752159c21c846b102507de3b882c50dc1058e016801f17722ed43618b990cbe19840b18bb70d5a072e4038cbb2576285450d8a131a6a22d461d8cbf29e6345478a939f03ee22441fa8c1312322b3c14d4163803e2ed43618163039601cc6058be88397007c0b1825d16c62ed46d6801f1732198432f808917121e8c3d688d70cce0f7c0e58309142a287c665889d255d0f7e1c0803316690c264d9801f0d8602245c48a71104a072c5f48a1f065a0cac44e86ef0612119488c80910a1a188a0b1c01f1732198432f8089176a1b0c5c48a71104a0f7c16a8073169a072c5f48a151426287c1938ccb1a7a22d465f889d02c60c9c330865f0f5a235c424866711de0fea16ad41f07ee0b521efc01f1732198432f8089176a1b0c5c48a71104a0f7c1fe8073169a072c5f48a1514260c9c6658d3d116a32fc0b1c84d080a103409585dd0cce17fc4dc80e302c6119406f862301210ff600f808917120fc44038a151426332c65f884d080a0f040b0841104760e241cc43df803e2e64330865f01121b0c5c48a710f5a235c424866711de0f7c0398b4d03962fa450a8a1f064e332c69e889d07f7058c95780dd066e16fa1efc3df1b5e257a1efc3f1003e02245c48825061205c411d8807142a332c957837107310c265c48a7113661b0c4038a151a6a332c73485030c461dc4a4c83090dc10bee7cd809685030ea444386a28337195c3b8819b0a05007e1fd801f005e1904029828103ea000c17d8075270a06cc19281a50d92102c499894913de42ac89b87530ca60534278807e8503190400f8053003e21e417d91f502d209949c281b3050240e410642fd9a6a332c4a58e9f0dc909f601b845105fa09f215cc32507963844714424f81ba4f8c3f78e5c803f0fec43c82b9003e2f245eb8641270a093a18ec1af02a5007e43c801f05731e4c15c41919c72140a00fc641063a201c43c82fb270a0ff45098cbf29fe194c04b8e7923e6007c680818b032201fc1ef850a825f20345098c93197e34644268a1f113a285469a86c30f5a235c95d86670cfa0cb4377812f08ca10dcae98acb0592140a1e1c46b21110c760168641050210549c2901905f621e441e91f30ed60f2418e95a7081610845a1431d863a10841e18b64884310843618d45167510866a98a6317d10c765a78b531692296418e8b4285031ca417d8879107a0a043ee8032882b4e140448b8b16ba2d1c1e58ae7219657ec59787a300650ffe1b881312032325c085814087fb3dac3cc43fb90f20bec82843f3971e1b0c5c5428190f20bec420883d1a0206441ef86bb06260a021dac3cb07690fb67af809687870d8c4054199833204c20c4c43d26fa10e203cc78f031201e471e43b3a1c2333c95743918a3a4c1a127c2b7049d0d8e6d98a15142634f44a38cbf069b0ed478a434b88ca2b3218ec6c3100e36cc95d8a151426198432f832b065a34d465f86df1e2a11943d68acc8623119419480e3055e199c01b92ae861f4cf4a2b96570b060d4a185cd351996252c74f8c6a86130dc4162403f807e025a181c41907210c063488aac8387515c6ac81c3021d06263c7818885ff34e44c48545275d0bd673d8096823b04743d942ed905e1042170c22f15f10b6ea49836e81c70c9c07142ab891e107a150d28d16a10a761d181a684fb0be41424279951210f45628503155217fc176828483cf079c0b38f7882630e0c09841c98832072212ecbbf08162d8a12ac1f10051093620595ed29fd092eac394fe847734046bf4225979222145e8422187022cd45988dc11655085e1c08b40822b15fc2c2805b04960452101c07503ea07940b481c1048e37d44f441eb8eb21d543d584f483d30b743b341e782c2046c7fe80a083bb08841268216838b0b8c0dad325012d041e3e5810683131d8416e807a82f705840b6cdef012d04d632983628253013c39d856f0bda3f548058fb2820f0b8c3b040d986ea069a065c1e306fa2c5a057c49f0d0102a612c8096813f34140f2407580ea008c3b58e79047607d43b5802300ea39e40f687730eea02bc0c4802f0006032c04f80d90151027e065876b00ea008c0c481f51cf207b43b98775015e00bc00181a50ae6041c37986f70fc21ccc04481e50a6e027c36481fd0382554407a89e30e02341c24781e30a42157a083c76b004601d405781f51cf207b43ba8773031200bc00181a5012e081c0c4802f03d60884113820d036608cc1b983b30a6e1b240fe80f5127a278c1a581950e02009c0d3849f0926078c0f2810d1105032e3b58075004606240fa8e7903da1dcc3ba80af005e000c0d280cb015215cc29b81891cf207b401786c9020e1aec35a812903ca13ec2f68557036a01fa094c6c903fa00b40f184991a0a02244d789e10382339c48741078ca61574337884b09f6078c51c911103c902a60118189005e02bc0d281f5020e02a2065c189005e069404f825d0195041e3298019038e07141b78239284102a60578023031200bc00181f5034a1b2403a876b02f621e40f687750ee6036400c87d704aa02a43f8873303ca079c0298225020e04a437b816d04060dbc0858f5d06de1adc08985a303b902a60f68189005e07d436486f3020e04d402980a929260b840f4827c826b3c540f38a3703ca) (q (ReplayFast.packedGroup 6 0x2e248d5871d045601cc4058a13121600b404b8b851cee195c5fb4007800e00bc05b8003034a05a413281f5003e022401181c1005a041610481fd03c609ec0c684451aea35b405f8a39146e3d4467688b5204216cc1738753093e07e409d40b784f2001c13281f5003e008c01686fb005e05a404481c1003e08240f18121036609f44d48a3710da258c2d9884b109e111c24787a30f5610142ee839b097e0c24467820d022e04144ea80b7102909f610492791a6a252c17e832911561b82090c1e3005e05a404481c1024228e44eb8ced0b66123c4f481e50e4e39dc04b4279800e08ee00f83b6824340544278053080a0a02003c007100d006e3b889070dc1001e50e89cd142a02240038b95003e2efc5e48bd7003640740908b5903a334d471c8ccb0d86483c13c41218036001c5e48bd70d8604840b1ca13121628540448b9517920dc410b8383164e022c0168ba50ebe16cc22d866b091e1d0402789b48243001c00d8bd702c600b450a8d3501122e545e48bd11cd20cc400f8bbf143a273480e8ccb14261b0c5448ba5129647bc05f812116de0bb464981d1020209f40bc412197a2007c0448b9523ca127c8f780bf177e284c4858cd9142a34d45e48e69066228744e6901d143e227450d8c3b19ea2a24412839d02422c9c16a8b41159e08ec4544121820204820b1c01b0112001c00f8bbf005a285469a8b9517ae2f247348331143a273480e8a1f113a332c50986c315122e944a591ef23ca02fc0b18b6f0656200c5a080490a0605e44fb81011346126c2ff416397921b0c0b1427992960ca4157859b067252a200dc00717ae006c016827885ab0fc41c9950f1aae0d4c077832f0a7d09f650f889d142a34d413e42c5916615d4a3d427d8ee2241c6344279942a34d40448b9517922f447348a1f113a284c4858ccb003e2efc5448ba50cb23364176812100e604e4907827d1c721fb434a827882432dbc0448b95003e2efc509890b17a2336450a8ccb104a0cc416a82c5042e0e0c0908b2685db1b0c509890b19b228544a58a1b187622d46658d35065a0cac14b92dd122a107c0fd867d159e221c06a4297893e223c37782970f52263c72142c5942a34d45e48bd11cd2287c44e8a131216286c61d8ccb151209f40a892af1166140c1ca85fe82c72e545e4828117e6106420b8b8314ee1c9c46d40498d861dc4162401b800e2f5c00f80891006085c0168803168228546658d35172a2efc5e486c3174a252c00d81392346483c1948e3904260abca54401b8caa196450a8d35172a2f244018e691682332c3618a890662058c5c1872700922c9c1c4801a8093287c44e8a151996286c5ca8bc9151201245b7832d065622fc4d180d50c2e297a024c331143e227450a8ccb104a0e741408405255e01220b1c46b1d1e3a1c42b95d303e2084434980bb2c0205e2090c3930732355a024c1d716023082003c807000e04845098cbf00922f0c7ca8bc0809300b400f8a13197e0484003808929720124a7f811d02c62f2c7058a1d139a242c50a8ccb173e4e4466c805d2042066a15ac38906d908ee4598174833710bc4a5838b017e1a840eb81fa82c728744e6901d142632fc50a8d351f2a213c425842f14f2101446b819b05da058c5a8419b997e212c3d58f9514f210bc223901d1216332c69a8b9d056a01b208ecbb91f2a2eda024cb8f219a2e32003c007100d006e7408096800f007c090823b003604745e18089142632fc80a884f1096111c2178b65080a1e8c3d58281005a2d3c03985dd119e19f45098a1d139a40744858a151a7a29d45cd80491022258c08b848f03f612fc00387e9166e083c369411d900e08ec00d802d0242284c37d819b173e32fc4258447085e33ec08e419b942a332c684801f143a273480e8a13197e40544858d350112213c4258447085e10143d187ab11ae177433e88cf033601cc02486c3022e0c3c0b18b48861f258c5f480bf0209012650a8ccb1a12284c48583091692012458b430992c616cc07e848f06d212fc10c419b8d863424a2b828116562d7c810819b0a060b1610886e0809328744e68d2b142a34f40248e9a856b252c81080bf033607ec70a81d707161a8200dc23b024202245c7802d100e02245c28b8b142a284c50e8d35197e242c4e69015109624a45208b5d080a0a045a388d70f561e8c3618a650df638e400d85b3091e12fc59794e50e9e52a403184c305690a061f8830e84770484765801f02422ed45dc86c30f461eac3d6802d003e2e64403801f01122854509894b197e242c80a8929109e16d42d98b63080a03f405f848f06d207ec25f8117082208620e5c3f5159e0bca0c8c08d075224ac0c44121805a04820b1ce69032104860b1865d0cb6195c00f8b9f173643fc09094bf0f4a072a090c65714d202245c28b9b003e197432d812100e604e44058a151426332c69e88b5197e468c11d8f15109a57b4202840d0cce17fc0958503003a1dc4071846505f908ee039880b143e227450e89cd142a332c69a865714d2197432d87ad1092235c140867c8243022432b8b851736007c09095ed259e195c3d1823b00664fea11dc65d11ae196c3d6867d0816195c53482c48243195c5cd83df10160c245098cbf109a10140908161067e08ea1efcfdf27f50c2632d865d0f5a235c33e88490cae29a40448b85058b) (ReplayFast.packedGroup 6 0x6363c18e3d031a01e416e826d1ef104860108807143e22745e887a3023601e41a8832f107201ec09082f1087a075c593838904460d4a090c549045e028e32c8bec80b3001c09c801f0112028c205825d2b4e10342078a5d16ba01640398b43101606a450a8b67199602468d186c11016284c65f8a1b1876285469a8cb9241e024433386d301c6085441140598272102c5ae878302da2d9c3608807142a284c485812106e20e041c18b2b1622022c016832f05ba57b4ad7875f0aee0162090c40b027205b45b38807143a27345098cbf143630ec207840d037e407409041bd900e28744e6901d0c22527c06a418d8f0638f403c82dd1ef206f403f41218d821e0c65c8d390f4601e406ac351065e375411740a3800e04e43a3801f024203540c680a300e6201c50a8a13143e34f44a38cbf113a080495b8cf10256346420d891905722d3c0a8822e8403201c50f889d142632fc50a8b65168629740a88ac5241e3464217939f0da5028e0c6812101aa001c00f820107020e0c0518371000e008437d8783100e284c65f8f150f46046c03c8351065e20e403d83530452088c2e840a382721e0c5958b11100e022c50982dd032232fc32980a2840304e43c1880b1426287c65f889d04023c5495b812b19e2346452087a300f20d44197807b057608bc121c02d173508be2ff880b142a34d412186c12cce140a100ca13197e213c0dfc02d2bd9063609080070272007c0c68073101628545098d3d128e32fc0d48b5116ce0f2c1a69014835304e43db8157005a025caf68085091e39ea0c6c0070272007c0b68b67031a0e041c18b39163e022c0c886531b65064616e832f0f0601e403f8f79037e3aba0c6c80b142632fc80a802d297d05b63c187b70ec20cf403c40d58242007c5da801f000e04e45b18157176e1e0c4038db3142a284c69e8947197e3c5406a8073076a2d3206ac807142632fc78a87a3004201e41a8832f107201ec06a837107020d4c1148b3481ab201c50f889d142a332c360815125760cb419580d480f338f403b807881ab29c4308839901aa0e2458d4121803e02245c481211b65055e3c187b718561d8417582dd067a38f209cc78303ce04e409dc2dd036904e6a02816c81274084049412b83aa0f3c21c40938052291446e40918d824aea036c65b0cba0642011c2d904163a3a003c06d03ea00bc00f80890046001c04880530816024c0d9832502ae00bc104802d03c60bac8148d80812700bc029840b03ea024c0d280030d92345451c8a37147a22d44e6875505320a541db8f510126069420581c1041224cc19683bd016f184c63d4093845646aa048c06d03ea00bc00f80890046070410481fd000e1b5404981b301220694001802d0d92078c13d818d1aea28e451b82691ada3d4467688b50b661d4c24f8c6301c6165c4c7861309e90246016809081270224003879307e235fc197813f012501b6003801f00da2f5c05b812b005a53c2095ca3915ce34845a9880b0e160e0459d40b7805a0e7400f806d177202245c78bd714fa001c3c98b9f0122195c5e580b700e62d4c40591e524f228545098a1d143e128424f8d3d197e242c4e6889d1c1605d413e867d0cce2cec48c80e316060a7c90b86d2816f35fc308832f1d4e04fc590406d805a04ac03686c9016e001c00f813917a252fc87541398f26007c8d58f0b0456081c22d8073101628545098ccb1a7a32fc2cb861110860f249108b59169a429c141412b805a01b4364800701222f4403686c9000e024453c801f176e2e7436786d1100202dca5f822f00e62d4440591ef24f228545098d3d197e33ec494844700021b4c0fd83dd1fb502463c981a9235501b6016806d016e001c00f8ba502722f440488b6f02761c2c095413b803e2efc5448793042e2d044058be9142a286c5098a1d143e0cb41958ccb116a30ec48589cd113a497409d8175111e479209dc6590caa0a5c2db81fb07b2297c1e68462812301b405b813917a22e9400f8bbf1512001c3c9813b00e62d644058a151436284c50e8a1f199634f461d890b139a22748d18cd90402479424f827d168249740ba867d0cce038c58188870a4e493404841759b2a3a340ba42019016284c4858cd9142a332c8d18a1b18760e74544865904fa2d0492e845117d20c9c194806f0da64b741ee8c2103f504ee3c98ef11afe085c3088351065e3804170807a8273001c3c9801f235606a4115812b856e01cc5f4406d805a02dc003801f04020934039880b142632fc125880b142a332c6848a13121632fc095811d088e3e54425842f173a01b45a887ab17d2479405f81fb0cfa0c9c06e850e8257202c50a8ccb1a12287c44e8a13197e286c61d8cf5116a34f409c94bf04fa1e9468a939f080a06c4095828117322cc432d91a30cfa199c2938af32206229409d428197d20c9c0378af2849b001c100822f003e36c4125c24d049508be05b80070f263bc46bf861106a20cbc09f807b0ba208bc405930b142a033c61342018f26007c8d5822b040e01cc4058a15142634f465f81a90402212c80a80850f463002100c1391c5257b20d4cf0b0e3a025c12c91db040239dc38a81a91eea0b6a13ec79304f31cd41f6413b87ba2c0c1078319065209dc5108a9d009502de0448b95003e001c05b8eed1d962e24090c65720d502de0448b95003e))))) (q (q (q (ReplayFast.packedGroup 6 0x145a00fc12103c60834017801f135228dc003821303da21b43f18bf5145628944eb893d242a33ec37287e908ca005a00fc0071f5e07b2006c0ed000e00345c98b95168e0ddc5c5802b101628540438b5d01ce007c5c240e7968e0ddc4058a151856284c4858cbf143633d40548b71000e2e4c5a38ce7242234d45328b2f29ca4b8c7e196650a06125426f400d805a0032061c80b1426242c65f886d0945003609380e706ee00343db8c2b101a2854043812b16ca270c06180968257039c0938377025600344068a15010e30ac4068a151a6a1edc06e876b1f92289c1e4817b16b654b487d412b81520032093c0e706ee00340038bc7150a1d1c6158b3f0dda203450a8d35199634f40548b81102a31ac87d80df25020e441678a4481cf00344038a15005a339c0038b570f6e02a406e876b1f9220ac1e4817b2ae50376083811b09720bd2054c727015247ea006c0dd06ee003406e82d329cd003600380dd000a2f5491d80070516001c5e3869101ce04840668b81001a202a090c38d0179039e0038bc7150a2cfc376880d251648f450a876f0ee20c9c69a8ccb1a7a1fb4371896f0b2a060c75040dd96b2201c0168b49000e2d5c5a98b4f14b228545098ce7197e01c64858cfb10da2684539400581da0012020d03b0141001601680048057001c093401f8f6e30ac4e180c31e6d003e4058a151a7a332c06e859b06ba039a002c0070d2200140fe81ed02d206cc0e081a7005e0f6c029800f0ed601d43db8aef012d003e06e837507c22fd48338a2b064e0ca47a8893d1c2e38bc19d861f055d001600381311016285450e8d211a6a339c69e8d2b22a2007c6158219001e00145c58b95162a2e4ca7283e113422fd40209275126a0d0c3bb8b71064e151c34586ee800b007c0078c2b0262202c50a8d3d19ce332c01589df000a2f2459383e1049d0016098880b142a339c6658d3d185600ac4ef82190e8e287469591511a4201040028b37163a2fd40ca84d7041e15c2020c7b70e4e3fdc8fd90fd09560964451804106d210144c8402b800e00ac5e3400f800e1edc6158131101628746959151143e227450a8ce714262d5c5a78b59168e2c3c5a48b29001e26846bc8a8319f62b0c25187271fee243c17491fb0956191c451825907920c0cab9401f800e04c400f812100e2049e5c983e104810486401812080e304c44058a1519ce01c40038131101628546738127143a34ac8a88a1f113a284c4858d3d19962e8c91d8b2505a2572467d894b01ba483c19d846d062225bc20692ae824f001c5e3807185a62fd2015c007164a1bb4ae480dd0055007e0038131101628746959151142632fc50a8ce716ae2d3c5a98b59168e2c3c5a489a1150633ec5394005800e373c507801f100e287469591511426242c65f8a1b19ea28546738ccb000a484404080710426140c4368cfb2cca17fa007c007100e286c6d38a1519ce332c6e7801f169e2d1c5878b49168a2ca40078467008e56ac235848f092202b438d826704720d92090c00717ba2f245a08bd7042619ea073cbe912d60c9c19482ae81ab0ccc72740a3a3460742049c65b01171eac69c4085a9722fa203cc65723ca202c2478a131c121c4a031c169048e486202cc30d03fe32d2010cb6516ba38545ad401fa2e6039a007cb0f16524d445a2400d86162852003c0ed000e007c044800d0272003c02c82eb0042014a02cc78304f100860448007001a04e4007801f00e600b44058a1f113a28744e68a13121632fc50a8d3d19961e0c5b78b63168657b45af81a902ea2d9c7058b5d23462d9c52e8b5f010a56bc05b8cd9093e1ccc33e866701c6384c29382072531003e3c1800f026e1ccc55f82dd2aa238f486982c0801b001c00f802102d200340d980630272014c192802f081601640d2884f0d8240aa031c0210475016609c815700a5003601080070272014c0b4802f003e05b40d286c1076e0164286802d0816213c51e89cd1472069410481fd03c624cc6c08a611ada0cb4195849f001a26642b389a70d42075c4278a3919da069410481fd03c624cc6c085b5065a0cac0bb4059804200bc003816d0272014c00f840b109e28f44e68783223238f43088351030a01ec0d3838906a6088c16f8dca8043001c09c8747003e0224412805915122e545df8bc916de055c4038bd1142a34d46658d3d004201cc15b8b59003a43841e5834501ae25848108a448043007c02c8bbf01122e540038bc9100e28744e68a1b187604e45b7815717a2022c01084050812101c031901d00f218440de80d50d3614f46b34079812601e43d187bd050a064cad940798f0601e2031c13916de101c2048bc9100e28744e68a1b1876285469a8bd10d821d1c4128653012618441a8832f00f60aec0518d670a8a22442ff80d512d2265403181d50efa38541a440a38a92049a049c78300f206343d182390509022e02c8bc9003e001c09c8b6f02ae2f443608807042e0e0c0b18b270ca60644045402180422e545e48807143e227450e89cd142a332c69a8bd102722dbc09581510126028c30888391d362c9c1c4949881472f2454487830e8e209471e850d05ba2914794845b299619aa049cbc9100e287c44e8bd102a204e45b7812b0662286c61d8a1519962a243c18747104a194c09082851ace08e42a2818d0146035411e823f0125) (ReplayFast.packedGroup 6 0x5ee00381f282ef001c0f64175800e2d5a0b6c0071649058e0038b9282af001c5e74151800e2ef20a4c00717b9050e0038b808283001c5d14139800e100a09bc007178d04ae0038b3e824f001c5b641199f2a508451b82f320e903fe3bc852880c3339c6ff8bf50a3e284c65f91df12524e7c33e896712d21dec030862081cf1ddc30c8ee28193001c5e78cb90cce0d042fe899317aa546406440df9012284c65f8a1b18763b6c50a929d0d8234d467380cb143e227406f9337081e38d411b818881bf1b0465c8edb09ba02341f2892b1ad63862065c77910560b2c37040bd865a21b444785fd0cfa264c38284f7089901960038a8516da569419283cb15ce3c5480a8d1901723ae4387843905e22aa4492831b00c20194982916f02b900ae3db802b0ec5028e3db80dc81230a3c60a403381120012015c57b0e4e1afa00ec1830dc23f7416587c6800b03b4003801d000a07b4013c1c1046600b4012c007005e08240f6827b031e078a00ec00500e6001c00e8b471726201c50a808716ba339c6908a65005603b45ca8bf513221dac20281e705f500760028073000e001400e8bc7295a386c5a7401d800a00940488033000e202c50a8d3d19962e040668bbd241e215c810830b10021b1400e80268067202c50a8ccb1a7a339c0194091800e2d5c5a68b450c2a3a1a012c00500e6001c0128b93000a2e245c58b4714ca202c0158a15142634840768ce7197e2e54908827f1f7a149c2178991081a02a4486867d1aee2e32012c007000a032c0128bc7295a386a012c0ed000a202c50a8d3d19ce332c06580250066001c4058a13197e28546658a8517ba2f3c5de939f085e0242012c0051016285469e8ce71996032c01986fb000a032c26080a3004a0eac07340a3800e2ef44058a1d139a28546658a130982200481080a3000e2ef45ee890b197e53045d1808f088e33ec0cd4033a42200cc06f80bc8067202c50a88010065037e36380de81cf001c5de8bdd1016284c4858cbf142a53045d1808f072e111c907894b19f621b4225800113a9037e3628081004e050c1a34025800e202c50a8d3d2b6a286c67a8ccb177a2cfc376920f043a0d0c4a58ebb0fd2037c362902111c20094163802681474a340038801101628546658033177a028c5ea40cb800e03b45ab8a59169a2d3c5ac8a4b0c2a202c0b982d30ef2285450d8a13143a339c61d8cbf139a20b481183e5084e288c1508b48801b001c0f6915b0dc90016076800d000a032c0e040d78c3a1f9a065c169036600b406540d587d2187c73840cb800e078c01781a50d8207b40fe8d6d006626a44f08a3710da3b6c2ff80cb126624c451589d32422277c859850281971b040fe83270652223c00b85b7083e11940fd8213184a38ba037caf30b96345417c888e806734d46658ce7241e252c90889df06520abc1d0859a801f19846d981ad1efd00360068b47000a2b045c58b8d2062001c5c98a6520d6201c50d8c3b142632fc76d8cb9142a339c908890b1a7a4aec907886d0652223c51185b7083e07ec109837b24e900360768005001a003c5e48033005a01ba04ac1611f92079a037c007178e2de44038a13121632fc50d8c3b142a34f46738ccb1a422f0453a8b9b093235b44368467216201bc04a837707ce253a04ac91500c501be4038a151996119c509890b1e1a126450d8c3b1a7a339c507837d2bb603fc22e86810002140c1f389148067003c5e48005001a090c00384c1178e2f0453a8807141e28546658ce71a7a00cc36586cd06ee2b0c1f38067004e25dc238859a8067201c509890b197e21b45e08d6d14ea00cc9cf8063a5760ca41938807142a01bc0fd92dc8067001c5e392bb06520c9c4038a13121632fc4368a15010e2d9450d8c3b141e2f046b6837d2bb62b0c1568443185a245438394a11d4608e460980970576097c04a400f800a0034007803301961b040318806819729e45bd846b100e283c7438857142a187406b8ce7061623840a44033800e2e040668bcf0d820c2c50a8118801f00b40068377000a003c0198bd10d8202f64068063942a483c0314033901228545098d211a6a339c9078d91242200cc360806280672e745618cfb129d003e003828b000e00145e786c117462f74007800d101a285450d8a131a6a483c4a58c3b197e242c861886d0066097c15587968067001c3608a85167e1bb44118702801f0034002802d000e00cc5ee8b2706fa003a019c033141e201c50a8a1b142634d46738c3b197e242c6c89211001e0df40658b1f1ada21b4511400f900e28546739211241e018c40086c10dae003c58f4063900e28546739211141e4aec19482af1e564e22019c007150a2c945e78ba306fa1b044068be9142a286c5098ccb187632fc48595c921864ea423280e3273e199a006cb4f16b200145a8802d0019007e9c48f29059a0952006c00716ae29645a488071ada285450d8a131996339c61d8cbf121656ac4368a230ef2171446e400581da00b400681b302d2001400f87b71856083400381ed0bf61dac06e401f8152001600681c1036605a4002807504ca007c01981e501aa018a019c371017a0dcc106401f801a09940fa8075038200bc0d98169000a007c12382fd146e039c1068253028200cc7df87a30fe5039e00381e504ca01d40e0816903da084c40a8063066e)) (q (ReplayFast.packedGroup 6 0x405478a8929064a346405c8eb908720c5c55488ad11f623bc035816d1016285469e8c411e0a4804041406b8d22045c04481d90766058a030c02d0022010c34880332ae601f4030880b144e28545098d210ed6339c69e8087197e242cb0b8ca916be2d6c5888991219e24a420682071f8601ac24a85fe80c355cc01980691016285404380a900c101f638e807d0112202c50a80870206018203ec71d0af601a42f6807d0f02041c015845f04a20c8400c8305062614ca03ec07d00c329745ae8b5f02ba2da2021c03300860e740308177036600bc0d2802d03c6038c0fa807500061b245fa8a2b145a289449989f1197e0c9c173892923be213407c828f080a0aec1df83c702c204e2071c781012a071411a82fa80c3010c04480110d2200cc0308bd1172a05245448b5907c200b45d284d71016386c5138a151436284c50f861f1876242c44e814b17ae1b242e68ad72152244c071816f893e479496f81af192219920a5c76b0daa1d1c0e281b5252e15c416e801905764e3403d840515ee025a030c0430112018452c8b4702ea2d440168b49101628545098a1f1996339c65f890b113a56ac436939f09460f8c5138775271a2d4c202819a80c30224008803300c200b40a58a7902ae2f2c5c68b9d07c20576561880b144e28545098d210eea339c67d890f1321052e0a5818d0282061440586c91436284c5f48c3b197e0c9c194892900dd052e34886d502ba20241f08a151436284c50f8ccb19ce34f461d8cbf113a34244ef8bf51bfe4e7c387851f11362e7c2b8814b19f6029c08b816e82bb1a445328b85171e202c1f08a151436284c6738d3d187632fc5fa8dff227a24a428f87c703020d14193832900dd052e5908571059a0652030c043012a018453c8157101634840a54061802200cc3c08043038a4a5c00c819d005a0254044869100c2058c0a0880b1ada285450d8a131996369c61d8cbf12164e7c2fe899902ba050c1148f0d216247442b484c708ba00040d1816c82bb00440198781038a025439981a326d606a2030c6d50e8e01840ae880880c31a445c280611015068e78e80190626077c08581c882bb025450a8d21199634240a5c991080a0bea09ec57b0279010e0218149005e04765ac807d16dd010e04480110d22010c0d981a50382014c0bb8087146e25741eb832503fa03541ed840b1e2a1c3c21c8d190f6205ba021c02d01120044021817502c6049c0c9880b07960d8a021d573008629645a38b5116862d24205880b1c6a289c5098a1f197e2274678938d0185010e348807d2ae62d9c52e8b5f16ba2b0c40580431ada289c50a8a13143e348430f894f059a0b2469e8cbf113a029c0ca81a3273e05ba081c781230d018e0ab814302820754683818480c3018450a402782ba10da008c01102ee02240134025804a0702008c01102a22d341f08bbf14e202245c4880b1c36289c50a8a13143e348430f8d3d197e2274476870f081a00b45cc8cfb094617fc05388ef00d60762008c089035a018c019871d0296018c044880b023a05ec019871d005a040c50a8ce717ea1dac0e88e1b0c2a52d4532801083a31edc2dc411d811204740d6c20102910476044803300c61c7408e814b805a052a08ec02d0206202c50a81ad006630ac4058a13121632fc50a8ce70e3a344c44c811d14ee3dd441681671a4906b66739617047a1854120414b80f2050208ec615296a07445328fbb0cae29043d184e702d606b47d340638112018c0bb802f0412070430a8233002a000c1db8ee880c70224117811d011200cc36a81d702962edc5a6815114e22cd41f08ec71c32285450d8a13143e187430f8ce71a7a30ec65f889d17ea4e7c387889b0ae200b410783e71732065465c806282e705cc0ab41d783ae2e2208ec089023a05dc0d9802f0412070430a8233002a343c03a8003034e3534774840527ca09ea08ec089023a08be0a48bbf0403080470d8b58823b097c044823b02962edc5a68b8902a229c41f0880b1c36289c50a8a1b1426287c690861d0c3e339c45a8c3b197e22744c8939f0e1e10140cd86ad17720474364913d15ae29cc44589030a82348c303875a8337025417d414b8066022436a81d70296055c4058a15142632fc4858a1d139a05ce9cf802d016f2bfc665814103ce023c2d9805d109602dc37e819a8297202c50e89cd142632fc50a8ce7199600cc36a8615149622f40b9882d20460b3c6bc8a73029615c20ebc80b143e22745098cbf142a34f46738b4702c629945c6822f17ea3ef457f83e100224e7c21786190bfe15c446080a7059a075c70e423b8476097c4058a1519ce08f41208d8f00c909060b1808716b908ee5a6815100fa2d8a0a7c23b03ea01d40a78d74847f055c0f38f95030908f65a68175168655cc062961684771cd43c082c2829f365c5fa40fb8af61d04027814f01d6402c7624007800e03ea11bc007051500560038014825b001c0964043800e010a117c007050d08a6003862e8447001c1ea403d800e00f210ec0071bd5086600389ec842b001c5854213800e0982066c007019908060038b1283ff001c91d41f3800e0b420f6c0070c49079e00394c083ab001ca8c41d1800e55c20dfc0070d6506f600392a48353001cae44193800e56920c8c0072a15023e003808e831f001c6f3418d800e2a120c2c00717a9) (q (ReplayFast.packedGroup 6 0x4ac7638a1b1426369c65f890b1a2a33c480a8f151a3206143d18781005a046c3b0814105ba195c00880e3028608a42438f0d1522506405a81fa81ab001462681d527f1031e01381490326049c04e80050292055c5ff812b1d8e286c5098da7197e345467890151a3206143c0802d291605040a182290cae00446068a9102d902c618c82cd04ed011644180b0804f02740448045004e2dbc1e88b9515122f4434880c717ae1b240168ba51016285450d8a13144e339c61d890b01662b5c489816f0491031e00283d1172a2a245e886d50e8e00b462680e3174a2d045c18809144e45ec6048a1b143e147c30f80fd19ea22742b8938d06320b34202826f15be08e415a8b26810700143c08761012e089ca0c95670de5009e044808314f22d9cafc8b8d07a200b45ce880b15864bd450a8a13143e031c4a38cbf113a00440134083800a00b40228089013a1b544048a151426287c6658ce7197e242c44e85ab0106313407180d5022e036434895af16be2d74494939f1af2197c05ec4a30bba502405340839012284c65f8a1b1876285445a8ce7199601143488089013a1b5405e808329fe477c3d286c90b96345433095fb185a0be42fe80352b56264c44d84f50ea5038e00287330f0208ac37940bd813a1b544048a1b142630ec65f94ff01061b242e58d15197214ba041d51516d229f405e40458112020c04e808902f601140168005101628545098ce7197e132cabf876b0f461e94a788c4d0ec61d842dc94830e6647f206ac80b143a34ac8a88a13197e286c6d380d501b3102c05e40d58d222cac5888b5b16be24a49cf80470932477c3a6404596ce57e40228bb6818b2e145c48eed1f750276016809d031a055c0938149026e05043608809142a286c5098d35197e242c044816301722fa204ec02d013a2f445448ba516de2f2436083d1101245ec50a8a1b142634d46738c3b12163f746d48e55019602245ca8c930c3e324407f850313fa05944fb409d813a2f045b28a752b4e02f6404917b142a284c50f80c719ce32fc44e8da91a2a4e3428f8570813b02f453c8b672bf20f44404917b013a285406380c519ce13546d487770f8d02f601686c11012285450d8a13143e34d46738c3b197e22746c880cb1db6022405e8b5f16ba35e449484a2817b013c05e801109ba031e2058e34817b2e641e8840b0e1e0c0205ccc930d8230ec861832d10da599c678806f069602f2059c61f236d02761e8880922f628545098a1f1c6a18746738cbf113a135480a8f150e1e211421b408789962d8c0df890d1555020e5b7821922f501965db86eb278101861988004808712cc08440338f1604ea008c6610826213a002c011000a1bec11b803303660e6c1b983750f461edc3df8a77041a02cc0d38075005e3efc20c913b00a500ce00883ff000b03b4008800503660364032800503c6069401781b302ee01840088373041a00cc02181e5093202246b6808303ea01d43648bf51456289467689e3126632fc2dd8d23064e11d468a40838e6a038c0814005802204c40418b5900ca2d245a880610d22004408b9019070200140218b450932201c0078d871436284c32f8da7197e4e7c0a9400580220e0480c811701062d640328b4916a201843488005169e021c5a288070932003c6c38a1b1426197c6d38c3b197e3b6c0a940878bc604f43a080eb0c7a03ea041c37700210186032806103c608240d2802f036605dc008803306e608cc106814f004901f65cc8bb716ee2ee4356818680e7079c0a081571b0e050a032c01100ca06cc1b9820d06ea0a72032c199002101860398010809f339c8e292b709b9004607680108027106400940438e6615ec2f6813d0f2e013c1c6855b0c1a0a3403d81e1025100fe04e867302261072008c0110066010c01f8061005a020c04e8167046a48bc03e830501710186021803f02ee06cc0298087005e0044032802d0066018404e8a37064a07f438e840b1e2a1fac3d1820709a61c4a030c17700a6021c4ae802f0e3a15ec0308611060a084c20592fb0f460c541d2406180d20704017817700c2065c0d34065807e05dc0d98053010e28dc4ae83d7064a00bc0fe8033008600443488065018e184417281c104260354205870f25f640541ed946d15524e52063c04314ee00cc38e801121fa0064019871d0ae6369418387151d661e84389825900fe12cc0af8c0304623182030c57b02ee021c51b895d005e17b4205901528da194c60c403f8066010c0088061005a00fc041807d02ce00cc034880b142a332c67380b90c220c140f9882d07920a9404b40b982ce0c4c38e807f012e11645058adb0f0207740154083805a01f4032c71d007100fe016871d00ca00fc0ef8167062615ec2f686b715c20c12032c065005a01f638e803e80cb15ec2f682a706c21c74078819e80c3018408e814880c3010c008869100661b540308a5902ea2d0c0329573081601f42c9880b144e285450f8e3519ce2274b0b938d0a3e1f1a03ec40b02ea29645a38ac31016289c50a8a13143e38d46658ce7113a01f49c6857080fb242c65f8175018e2d2452c8b47158633ecad5886d09461f6c035c7ad109901960ba8b4300661a442d7880b1426287c65f889d07f20674ab9959d081610dc1788aac80c3010c37d8011005a01840c68141024e064c03283cb15ce) (ReplayFast.packedGroup 6 0xdc47f885d100b2007c38e80691eca026c02a8043151603c41ab81df03b606846bd807b01d211f47854043800a1c747b287c11dfe05ac02183688137001438e8f650af617b401c82a703be008608580e90289007e002800706e2003c00f8ff100b21744044805f042e026c02a8807142a00843db80a51516043c0ef810b03b60dac0d08fc904b2046c07440a59dfe0b8ca1c8366813700141b887270af617b41b080391d022a2c0ef810b038e10140a286b701d21844255871320821e8c10e8d4c80b3007c0038371001e3fc402f93fb042e02241c08064809f1ca404d401f800a003c003801f07a6174200fc1110009003e0038371009e003c2e88217003e4fec044805f000e174402c8087022e201c50d8a131b4e32fc8ef8381273e03e459680050e6615ec2f68a0b01c62824a7f813500f5016600380870526201c50a8a13197e0162043c381167101666738ccb000e477c1c08929273e2cac5978b370cfa36a4ad580fe807f0e04597401f800a0164186882f021a175c73983530a4210940dc83bb0b9203bc0c8803f09b2063c0ad400f800a013c003837104be007c0ab8149070605b401883a3013a050c0a08229026e201c6b6800f25ba1b0450d802798760d7a00fc007004e00b400f808712f200140038371100e285450d8a13187632fc0528c4d045a0a4487c954a814b001c1c18ccb0b56339c5888b17163a2c5426a80d8803f0014016802704be013c0038371022e00c404e801f00c2201c50a8ccb0b56284c65f894719ce2d9c5e88bc116f62e345ce95f907a23c5426a846719f656ac4948beb192605e417b832d0759007e4038a131216286c61d8da70d22007c5d28bc91706126478686c100ba324448a831c803f201c50a8a13197e286c61d8da7273e007c5cd8b7919f603e200fc061273e251c6738d35000e0dc4360929d1972029420583d1202a03ac07c8b85060235e423581ab003e0eba07cc691125206ea075cce71342332c2d58b7116e60366ad580b992521372052c00516ba2d6c235875e810f0e0c58f4079822a001202fc3810255013e003804f042e00b402f4065966a109c597405f8442001a027c04f0292064c081804f000e0e0c1d1816c809f009c0168005100e28545098ce7197e019402f957f009e1e945198c4d29e1013e4038a1519ce132c66585ab143a2734509890b197e286c61d8d350d821de43bb8edb1972021c0278b99171202e495d405f96de086467b4027800a001c1b8811480233644560801c800f03b4002802701f201e4008871d00d20524093805f032602244048a131b6632fc3298f150f4643f438a816b04720294103800701b20024182802d023a35ec3d0818b00fd036638e817b03ce36942d34079802203e40138149024e1c740348a0b00f603ac01c802d0282202c03c8a1302a232fc06a8f15063e036207cc011024e05240c98137020e050c04481631012284c65f8a1f113a286c67a8a151a6a063401681411252215c06780f9030a39a409740f9800a00440a481411252049c78a81430326009c37d874701f223ec09583172202465c21b8207008e0f24328816c820f00440a48193024e009c0448163005a05044058a13197e24a450a8d35026e0634054818503fe599c097410383ce36ca06ec5030fb60ee2008c0ed01ba004404480270206041c51383c90212044c08ec005001229bc6bd4113944e202c50a8ce7105228746958a1b1b4e33d4013801101ba041c34891511b52060c38e8b5b16ba2cac58883e30c3a019c4cc908908b6165437a8289040e10cc56f4009800a1c7483c8f0b2aa20022084c05f0009041e68d84ca8207001406e80110112009c38e907900d21dac3ec8f0b2aa2002408140b399ce02ca004c71d00d20c148678f0b00120bba081c17b1bd2152a06ec0dd0022022466f802185a634d4673882b1ec60f445b286c3004103ee3358fee818f1ca406340f98386001206ec01101f2202450a8d351996339c04480dd0ed63f244158005079205c41e88b5b16ba2d940108b2b14de119c88790fb0d8a30a458840dd804e1edc016801101b903e6615802681d70014390809704b2089c9d28fd11541026e7c283571ab101c60028097043e3622008c0ed002101a6504800480230014008857b004e1c9c034809b00a201c416b8a0914160a8c01c836100f6142c06ac30506260cd2038c0270112202c50a8ce70f3e02a41698a271ec601c46d48b6e80e3202c50a8ccb0b56284c6738da9197e2d745af807116c9026e0028027002215ec39385ed071200e4740809b03be3abc0858f69028a1adc074861109560a9c82082d31dc501a60028253070e0de2008c0ed000a05ec0138727002201a44058a151426332c6738cbf09961dac06a82b300be3c2c504845b1be252dc268957f01b31e8c0b540d58e4e1edc61590fd0fee2acc19140698f3e009a008c0270e4e1304034857f101628545098a1d19ce32fc69589cd01aa00448a880d92b220b4c4158f63030636a45b78b632bda2d944d0957f0c32111c3d5894481b31c9c0db40d5800a01a40a380f307123a0454940c782b20012008c0270afe202c50e8d2b22a2284c65f8a1519ce01a45938b11163a2c6c58b801109aa09fc8e280a91f76140c46b8b20804f03b4013409da8fe0012013c0270292064c093809d018e00140a4815701aa)))) (q (q (ReplayFast.packedGroup 6 0x149c289867c802300b401d8089007e02142608010807f00ec00985d1101a285469a804f05a63b8c0f694ad007e39a4062403f8076004c2e8880d142a34d46c88a13197e286c61d8d2105a64a7c1f18ee3297207b401f80b70379019e16482cd15bd00ee076809b29720b4c03c825f0026201c94f8a151436284c6908d3519ce22d461d8cbf1b222b9407881830c3a0f8c033899301b2039c01d86df08ca39fc14881eb03de00a206cc0ef179100ee04d82d300f200b494f825f100e285469a8d9101e20f8c6738ae50c3a284c65f8a1b18763484a5c80e701b2037c494803a81df39fc07792ba81e3004c58a8b95171603c45c64079806601e2078c38301bd03be0f8802880c3018416240059ef60012075ce93000903a60308ab881cb0af400240e181d20012066cd890009032e83c8004817b076c002402980c200a204ed0c1000902566ef8004811f515c0024087a61a001203ed38f000901de98a800480bf0184474405d86b20012026c06101c1012e1f78004808b089c0024043845a001201ec21f000900ce1c3800480430e24002401381da001400980070112008438e801f0085008600280210292001c009804502563b1c50d8c3b003e00b40318033027d0086002803d0042004c044804b17a21c74021404b8096004c0228021007a085c4048a131216286c61d8b83168200143488007027e00b40198ba517ae0174786925d05520132025c005007a001c0098045027e1e5402580050712085c5ca82191d6a0f247548354808741e404b403d800a001c009803d048a00143c08d7b07de05840778e93245900f60108013008a00b402180050112201c50a8ccb0b56287c44e8a13121632fc6738691022e001c09f8033007a2134ab689cf1af20e042e0805f00cb2e74436803a80bf1ec406192c8807b201c50a8ccb0b56286c61d8ce71426103c01d8401070200f201dccbf173a2e345e58cfb007500f6207840d100e285466585ab143e227450d8c3b19ce284c02d8d79007a2dcc9648b9f1a720aa4446405b96e22e1488b94e91a09010e002802d0042001c009804500aa0e2409f80770f2a012c021821b070249b40678059018a01f430a8e0080970014072853a808b00141c9809c807b33ec05e40218026001c00fc005141604fa009c021003e04ac09b805f101228545098d350112004c02281630286033409b81631d0e574c01e4045829232fc0a8842f02c6050c4858117005a05040f3808f10ae33ec223834e8027007c04481370042017c09581490026011201ec691031a001c02c81851cd201244b740138982058c4048a13121632fc50d8cf5142a332c69a8117000e0e74039801302ae05049cf86c119f621b42ff86672cce252c450804b00b601840b1818d007a165c05d846509d6239c0f8827280b720245098cbf02ae4e7c33e896712321a4450f889d143630ec50a88b5000e0e743118059030605f40c281d5087e440c63283f4808b007c044816302a2008402f8809143a2734509890b197e28540a4800700e605ca00fc0050712008404a8065000e00b400f8807142a34d4022805901f501164038a15199616ac509890b197e339c69a8691000e011402c82d31056007402d80050792242c65f88eb040e0b2c1ad80cf221e2dcc5be8cfb10da29ca008c04500220212022c807142a339c04380068023201c50d8c3b142a339c69a8691000e016416994dd297220ac70a8010802700141c48cb5212a04340098044817333ec4948a72812b001c04484c100ca00840168073100e285450d8a131a6a332c6738c3b121636440428bc916822e545d28bd11af20204360918b00ce15d46488993123e01644038a151a6a2f248c586c1143630ec45a8007073a0b4c5eb8fef1cfe497485a820b012902164038a1519ce001c042808780b22b92042c807142a34d46c88a13197e286c61d8ce71a421a44003805905a652e494f8183003a187407380cb010a021c05c93fa81cf52e45e08bc307c602da042c06105a652e44038a151a6a36445098cbf143630ec6738d21000e0e7473f86df01960214232854703e20e9c26480bf01b233ec49492dd09ba129206ccb9f173a02de65c80f480571dac01582d280e701cc0024065800a02dc4038a151a6a339c1c48064816f008400fc00501e6001c1c4853b15260f2400f80d880e71c9c039409585361d62039c03908323aba032c04f15ca52d42d094ac809f0164003404380ca2cc201fc807142a34d46c88a13197e286c61d8ce7165e2e2c01f8b89171a10bc41a909101ce010c26e4021804205240398031100e286c61d800700b200b40278062806300c40024073812a013c0168072812b00140a8814702c6052402783a302ae079c4038db3142a284c50e840d197e242c4e680b680b72f0c5bc8b9b12520f8c24a8a72803b02645c583f30039016600f809680430014003802100b61a4412f802d0062201c50a8d3500b2013c04a80fa809f00141c9804e812b0184169929f100e28546738ae50306286c61d8d352972537400880d71cfe032c70a802916fa2dec0f890a8803f001404a801e81b30b4c94f4021800a0e4c010809b000a201c50a8ce715ca52b44a881ec8137001c02cc097000a087c2674043921a05fa010c05b0009007e1588def261a1e140f4400781da001a007c0210009001e002800f000e) (ReplayFast.packedGroup 6 0x7d40188023800a07043608104802f00140168023041a005c0b44027800e48e46d4401781120704003800b000a078c0d286c1005e035c41a805300261d1c0138213201233dc3d78661145628b451285fd1266324c4c9832d111e005c27b84650899009e002800700160694360802f01ae078c41a90910c3e149c01380338cc2197c33e40238112008c0198070804f001c002800b03c60694360802f202a423c8048a390ef21ddc30f8ced1266140c2d9832d065602ba011c00501120704011802f00a606941d181e3000a001c08b825f02d21b0401881e50932035c6b680d10cc2009c195841f006e02cc4f04027800a05a4360892f004e12f201bc005001605a436080e919de107a011c00500a6004c044801480270014003802f00ea000c89d4011800a001c01781f500063b92005c00503f9001e0bb800581da008c0028149001602240b1801302da395c5098cbf02ae013c0c28d15081e4e7c50d8c3b0d9232e404689091f2a2bcc4488965091e172c0ea8a15116a332c0c6802d01560504031823f04be440c399857b00de09c40699024800b0014008800b002617441b880430199001600883710016004c00385d10086001403b83c9090a3ec494f40118022008e044800b000e007638e8097008a09640658e7718c200ec38a804b1eea0f0200dc1090e3a1edc16b905d039e1c4a008c04f0022004c0168809142a332c6848a1f113a28746958a131216286c61d800b003a2f445938bd7174a123463b80370046006a01bd25d072a2d041e480048047001c0098b270016073408080370a2610e48f792dd1e1a033c1e48659091e2e0c04e80eb00ba2efc399857b04c609c423c80a0803b202450a8ccb1a12164c509890b197e339c00e80651012284c65f806b142a339c6bc8a1b18761b2468a8cb9081e006a00ec809142a339c6bc8013199634242c98a1f113a284c4858cbf143633d400586d516422f2c5cf939f23be2b0c43680c30bfe0f8c0538971253e4e34202801d1676019c0588123023e36dc96e849f08e100760098043006601f41b4401b8bfe19f456b8ee3144e18741c240119012284c65f8a1b1876285445a800b0026001c027802d01122e345ca8a65170a3bb4a748b8f00b64e7c2e58af323be03144948c2d0e66039411c848f0af617f40288b2f09d2264c27584791c8602d414780450409002e076800b026e02240b1801302da395c50a8d35009e0614734818d002204ac024801d0036140a00ec03f0046002c0a4808902c6004c0b68e57142632fc027818500d6286c6d38383026e235c2ff8d390cbe0bfc0a0879f0285006e009801100a2002c095801b0046013c0ff808902c605b472b8a1f113a28746958a1519960e0c09b912903a6036c0238125028603f4393857b003a4abcae9831504d6101422d8e7f14a61dac7c4836e807f002c009816d1cae284c65f8149125200b40a040118046002c0a4808902c6004c0b68e57142632fc027818500d604dc50a8d351cd207fc50f889d143a34ac1c1818d000e0e7412f80111a32213c0fb803f0bfe249428181d3031100fe0c681cd035e4ce4030402380160524009816d1cae284c65f804f030a01ac09b8a151a6a07fc50d8c3b116a001c1ce8157044607542e58cb91f2a345444881b11232072c005801302da395c5098cbf009e07fc50d8c3b0292055c65c818500d63e5468a81b1011a2424111889112ca172c0ea8a15116a02aa00dc00b029202240b1801302da395c5098cbf009e06140358137142a34d473481ff143e227450e89cd1a560e0c0c68151042a008c2178093003600fc036812a80d71034035406d8bfe19f44ca8503110e0304894403f802605b41c18149031a097c008884d109e1eb40364023801604dc027818503fe004c0b683830112058c72b8a1f113a285469a8215003605240a88093142632fc2178a1b187622d4003839d02ae075476d8d75011a17f406483f5123e25fc011829a803b074c956843e80231014047400b81da013c169801301124a7c4038a1519ce2b940c18d350132284c65f8a1b1b4e22d401f85d100161a4400e861d07c6149c2818997122e262c016801101f6026c0098079010a2b2c85a839f01150046016804f05a6004c0088089100e285469a809919ce2b9494f800b0d22007430e8183000e0e7401f83e30a061744028809117922e945eb8fef247a4e0c22d81f100be294c05f827481230b4c94f83e3100e28546738ae50c3a060c69a8099143e22745098cbf143633d445a80110122026e5e180b917350246260929f07c6140c4c5852712f6004c028800707921bec04d86c31596116c2328a5303d612bc048409b997e004c5908b3b173e030c67d840d062e213421e9197023e048c24b92dc810b004c003839d11d601e4361875918b207bc707407996422cec1e18b7c8017013c1698089253e201c50a8ce715ca060c69a8099142632fc45a81ed043252b400586c3159601247ee8503131600b4aeb892911ae33ec014d0b50ea5002e0c182d3013207b410c94ad27061b0c1658fdd0a0600a44c5800b03de07aa01fc0c7002100ee0b387271f0218fc09984ab01410046076804f29720b4c01d8013011217444068ee3253e0f8c50a8a1b142628740c18d351876242c6958d91005a00445ca8b4117a22c9c1128bd7174a187492e85951922)) (q (ReplayFast.packedGroup 5 0x140e088d7109a28e44eb8f5112661b942cd80bb0416017a011c005003e099403a8017005a003410681a701da00bc04481c103c62a0c0b4840d003228ac51289d71ea233ec37285970cfa084401b4019800a001c0058405011203b40178003002e00b40f181a703822a0c006820d06fe007c010805300ea07d40b489a1105600d448783c90a6e30541e083c52cae00ec12d801880430014003800b00ea07d40e0816902aa102c89d8a2b145a289451887ab1ea222fc65f889d255e020406e401f800a001c00b81a7005a0034106837f03c60224001816903820164054805303ca091c1e88047015a007c3b58fc91b52009c342817114561b147a8846704cd007e0518002802f0014003800b005a02240e0801703ca091c08b801302d2007c0fa807504ca080c4f4921901ae393c30f8c310176013451688c7134216c200fc003004203b43db8c2b00b2029402a8a8b021e042c0ef80bd03420dac7e482590236038200bc007000a03b4009802f00060484015800f800a001c00187270bda00840398e810072014c0ef800f227612ac63a4013800e0014104808901da00540e0861515ca00465128cbf145e27340168007000a07041048615005e078c13d842b00490036063800381da0014003802f034a00b40f180130112070402c81f500ea000c36480110d2200340f284991ada341483989af13c2279c330840d1996339c64d874d08ce35e441583e300ad00360028007001a1ccc0168013011201640fa8075005e000c0d286c90022007c5058017080a105c12b8d4d07d613c4308807f012e05840228c60802f021c1e0816101ee025403d4011800a00bc104802507920042009c00b000e001401681e3001a1b5401781a500a60f4420580890382004c3a380170f463c543ae913b147228dc30e861f13c6339c4a38571231e038c400809e802f001402980890026020c0064011800a001c0e086151cda3534516840513e2473a006c005000e00b40f18017073a06940b486c1005e02240e0805903ea01d40018023041a424441a80d700520044330865f001a19f2014c0070016187c01b8575123e00cc08c4023800a001c0d2802f02d200b4044801700b207d403a80030046078c3608031034e2a0c6b6800d0cfa0ba420683eb1a2a353412b8097146e1844278803d19ce01fc41580f707920172006c005000e07046b6807503ea05a43608965001a00dc5728a2b145a3d444f880290b2d00de003800b0c3a187c293400d800e001403a81f502d21b044d083e3145a289409689f1197e0afc3a98f95073e0032018c005034a005c044805900ea00b40f18169038200bc0018ff503ca) (q (ReplayFast.packedGroup 4 0x14003800b005a078c04481c1001e079400080030e3a01a40068305005e006c00e800903ea01d40298d7b07a2102c6d4908f227605c45158a250ca6198432f87a31ea232fc65287a108ce037403f8295029a0ec2007c0050002000c38e8069141601ec017800d0112042400d803906c201d406a800f063e26740288a52801b03b400380050112005403a81c1041218540088828800300140038089002e069c009869102d20704006820d003e07d403a800103ca091c101804713d218744ed8c31193628b498b89a1006e265a000c005000e002c00f81f5002e069c016800d041a0dfc076802f011207040f18a8302d2008c2368001003228ac5128a311ea232fc44e92af109a17041c74019800a001c04480ed005e000c00b802d03c6069c5418013001a08341bf801f0042014c2bd87270046116c13884af046a12ac03a882b07920f041e28040800300140098017005a00342bd80030e4e008c22d8271091e05a404481c108ca007c132807503ea078c07681a7005e103400c8a2b145a2894676893313e233ec2d985b7109200040fc875480470014003800b011203b40178017005a078c0d381c115060034106837f003e0084132807503ea05a40118025004e28ac5188f51113a4abc04085c10a05009e003800b134235e401a8502804b) (ReplayFast.packedGroup 0 0x1da))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458773 : (runProg 6 (evenMask 217) (s2458773,get4 s2458773 0) p2458773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h44 h45 h52 h56 h58 h59 h61 h64 h91 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458773 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2927 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3824,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1531 u96 96),Z2306⟩,⟨⟨(R u7 Z287 7),Z3318,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z994,Z3933,Z994,Z994⟩,Z1731,Z2424⟩,⟨⟨Z481,Z3495,Z481,Z481⟩,⟨(R u71 Z1142 71),Z4009,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1886,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3652,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u32 Z1393 32),Z4111,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u121 (R u105 Z2096 105) 121),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3103 u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3866,Z875,Z875⟩,(R u91 Z1578 91),(R Z2351 u45 45)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3351,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z3951,Z1032,Z1032⟩,Z1763,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z533,Z3531,Z533,Z533⟩,⟨(R u120 Z1202 120),Z4027,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1935 70),Z2676⟩,⟨⟨(R u7 Z691 7),Z3712,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1430,Z4129,Z1430,Z1430⟩,(R u105 Z2144 105),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z919 u27 27),Z3895,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1640,Z2371⟩,⟨⟨(R Z391 u41 41),Z3412,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u6 Z1065 6),Z3969,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1799,(R u57 Z2490 57)⟩,⟨⟨Z574,Z3569,Z574,Z574⟩,⟨Z1290,Z4047,Z1290,Z1290⟩,(R u7 Z1973 7),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z727 71),Z3754,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4147,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2203,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3259 u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z3915,Z952,Z952⟩,Z1698,Z2401⟩,⟨⟨Z442,Z3445,Z442,Z442⟩,⟨(R u70 Z1100 70),Z3991,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1840,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z616,Z3617,Z616,Z616⟩,⟨(R u91 Z1356 91),(R Z4081 u45 45),(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2011,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z778,Z3786,Z778,Z778⟩,(R u32 Z1494 32),Z2261,(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3835,Z847,Z847⟩,(R u32 Z1537 32),(R u105 Z2315 105)⟩,⟨⟨(R u7 Z296 7),Z3322,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z3937,Z1001,Z1001⟩,Z1743,Z2430⟩,⟨⟨(R u91 Z503 91),Z3505,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1150 71),Z4013,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1900 u69 69),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3658,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1404 91),Z4115,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u121 (R u105 Z2104 105) 121),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3875,Z882,Z882⟩,(R u32 Z1589 32),Z2357⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3373,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z3957,Z1039,Z1039⟩,Z1773,Z2468⟩,⟨⟨(R Z552 u44 44),Z3548,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1226 57),Z4032,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),(R u120 Z2680 120)⟩,⟨⟨(R u7 Z700 7),Z3718,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1440,(R Z4133 u45 45),Z1440,Z1440⟩,(R u105 Z2152 105),Z2819⟩⟩,⟨⟨⟨Z162,Z3231,Z162,Z162⟩,⟨Z925,Z3899,Z925,Z925⟩,(R u1 Z1653 1),Z2377⟩,⟨⟨(R u65 Z405 65),Z3422,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z3975,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1821 u44 44),(R u57 Z2499 57)⟩,⟨⟨Z578,Z3593,Z578,Z578⟩,⟨(R Z1294 u58 58),Z4053,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),Z2701⟩,⟨⟨Z735,Z3759,Z735,Z735⟩,⟨Z1481,Z4152,Z1481,Z1481⟩,(R Z2221 u123 123),Z2843⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3291,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z962,Z3919,Z962,Z962⟩,Z1705,Z2410⟩,⟨⟨Z450,Z3456,Z450,Z450⟩,⟨Z1110,Z3995,Z1110,Z1110⟩,Z1848,Z2579⟩,⟨⟨Z625,Z3623,Z625,Z625⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),Z4085,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,(R Z2035 u56 56),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z791 u96 96),Z3792,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1500,Z2265,(R u120 Z2896 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3095,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3854,Z858,Z858⟩,Z1549,Z2329⟩,⟨⟨(R u71 Z302 71),Z3327,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1005,Z3941,Z1005,Z1005⟩,Z1748,Z2435⟩,⟨⟨(R u91 Z516 91),Z3512,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u71 Z1156 71),Z4018,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1914 6),Z2639⟩,⟨⟨(R u70 Z673 70),Z3668,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1411 91),Z4120,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u105 Z2112 105),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z3879,Z892,Z892⟩,(R u32 Z1599 32),Z2361⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3380,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1048,(R Z3961 u45 45),Z1048,Z1048⟩,Z1780,Z2477⟩,⟨⟨Z559,Z3557,Z559,Z559⟩,⟨Z1269,Z4038,Z1269,Z1269⟩,(R u70 Z1950 70),(R u120 Z2684 120)⟩,⟨⟨(R u7 Z706 7),Z3724,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1452 u61 61),(R Z4138 u45 45),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2188,Z2824⟩⟩,⟨⟨⟨Z188,(R (R Z3235 u61 61) u64 64),Z188,Z188⟩,⟨Z931,Z3903,Z931,Z931⟩,(R u65 Z1673 65),Z2381⟩,⟨⟨Z424,Z3432,Z424,Z424⟩,⟨Z1079,Z3979,Z1079,Z1079⟩,Z1826,(R u57 Z2506 57)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3603,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1316 u89 89),Z4057,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u71 Z1994 71),Z2713⟩,⟨⟨(R u32 Z749 32),Z3773,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨(R u32 Z1485 32),Z4157,(R u32 Z1485 32),(R u32 Z1485 32)⟩,Z2253,Z2847⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3296,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z974 u52 52),Z3923,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1716,Z2414⟩,⟨⟨Z460,Z3470,Z460,Z460⟩,⟨(R u7 Z1120 7),Z3999,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1852,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z633,Z3632,Z633,Z633⟩,⟨Z1375,Z4102,Z1375,Z1375⟩,(R u120 Z2043 120),Z2760⟩,⟨⟨(R u1 Z800 1),Z3806,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,Z2269,(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3099 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3861,Z868,Z868⟩,(R u91 Z1572 91),Z2343⟩,⟨⟨(R u71 Z310 71),Z3335,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3945,Z1022,Z1022⟩,Z1754,Z2450⟩,⟨⟨Z528,Z3519,Z528,Z528⟩,⟨(R u32 Z1174 32),(R Z4023 u45 45),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1921 6),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3696,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1421,Z4124,Z1421,Z1421⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3200,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3883,Z898,Z898⟩,(R (R u32 Z1610 32) u64 64),Z2366⟩,⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z3965,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1794,Z2484⟩,⟨⟨Z566,Z3563,Z566,Z566⟩,⟨Z1277,Z4042,Z1277,Z1277⟩,(R u7 Z1965 7),Z2688⟩,⟨⟨(R u71 Z720 71),Z3746,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1457,Z4142,Z1457,Z1457⟩,(R (R Z2195 u44 44) u59 59),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3246,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z939 91),Z3907,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u105 (R u65 Z1684 65) 105),Z2389⟩,⟨⟨Z433,Z3437,Z433,Z433⟩,⟨(R u70 Z1093 70),Z3983,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1832,Z2548⟩,⟨⟨Z609,Z3613,Z609,Z609⟩,⟨(R (R Z1320 u89 89) u122 122),Z4062,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2002 71),(R Z2725 u61 61)⟩,⟨⟨Z761,Z3780,Z761,Z761⟩,⟨Z1490,Z4165,Z1490,Z1490⟩,Z2257,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3304 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3927,Z978,Z978⟩,Z1722,Z2419⟩,⟨⟨Z471,Z3479,Z471,Z471⟩,⟨(R u7 Z1127 7),Z4003,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1880,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3642,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1389,Z4106,Z1389,Z1389⟩,(R u120 Z2051 120),Z2771⟩,⟨⟨(R u1 Z809 1),Z3817,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1526,Z2273,(R u120 Z2908 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3825,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1533 u96 96),(R u105 Z2307 105)⟩,⟨⟨(R u7 Z293 7),Z3319,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z995,Z3934,Z995,Z995⟩,Z1733,Z2425⟩,⟨⟨Z487,Z3498,Z487,Z487⟩,⟨(R u71 Z1144 71),Z4010,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1890,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3653,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u32 Z1394 32),Z4112,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u121 (R u105 Z2098 105) 121),(R u120 Z2781 120)⟩⟩,⟨⟨⟨Z35,(R Z3104 u122 122),Z35,Z35⟩,⟨Z876,Z3868,Z876,Z876⟩,(R u91 Z1579 91),(R Z2353 u45 45)⟩,⟨⟨Z315,Z3352,Z315,Z315⟩,⟨Z1034,Z3952,Z1034,Z1034⟩,Z1768,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z538,Z3534,Z538,Z538⟩,⟨(R Z1210 u96 96),Z4029,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1938 70),Z2677⟩,⟨⟨(R u7 Z694 7),Z3713,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1431,Z4130,Z1431,Z1431⟩,(R u105 Z2145 105),Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z922 u27 27),Z3896,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u1 Z1644 1),Z2372⟩,⟨⟨(R u65 Z396 65),Z3413,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z3970,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1800,(R u57 Z2493 57)⟩,⟨⟨Z575,Z3570,Z575,Z575⟩,⟨(R Z1291 u58 58),Z4049,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1974 7),Z2693⟩,⟨⟨(R u71 Z729 71),Z3756,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1478 u125 125),Z4148,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u105 Z2209 105),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3260 u123 123) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z953,Z3916,Z953,Z953⟩,Z1699,(R Z2404 u45 45)⟩,⟨⟨Z443,Z3446,Z443,Z443⟩,⟨(R u70 Z1102 70),Z3992,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1842,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z618,Z3619,Z618,Z618⟩,⟨(R u91 Z1365 91),Z4082,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2016,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z786 u96 96),Z3787,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1496 32),Z2262,(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3837,Z849,Z849⟩,(R u32 Z1538 32),Z2317⟩,⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z3938,Z1002,Z1002⟩,Z1744,Z2431⟩,⟨⟨(R u91 Z506 91),Z3508,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1152 71),Z4014,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1901 u69 69),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3661,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1405 91),Z4116,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u121 (R u105 Z2106 105) 121),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3876,Z884,Z884⟩,(R u32 Z1590 32),Z2358⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3375,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z3958,Z1041,Z1041⟩,Z1775,Z2469⟩,⟨⟨(R Z553 u44 44),Z3550,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1234 57),Z4034,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1946 70),Z2681⟩,⟨⟨(R u7 Z701 7),Z3719,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1445,(R Z4134 u45 45),Z1445,Z1445⟩,Z2156,Z2820⟩⟩,⟨⟨⟨Z163,(R (R (R Z3232 u59 59) u61 61) u64 64),Z163,Z163⟩,⟨(R u91 Z926 91),Z3900,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1656 1),Z2378⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3424,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u6 Z1074 6),Z3976,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2502 57)⟩,⟨⟨Z579,Z3596,Z579,Z579⟩,⟨(R Z1295 u58 58),(R Z4054 u45 45),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1988 71),Z2703⟩,⟨⟨Z739,Z3760,Z739,Z739⟩,⟨(R u32 Z1482 32),Z4153,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2250,Z2844⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z3292 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z3920,Z963,Z963⟩,Z1707,Z2411⟩,⟨⟨Z451,Z3458,Z451,Z451⟩,⟨(R u7 Z1113 7),Z3996,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1849,Z2580⟩,⟨⟨(R Z627 u69 69),Z3625,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4087,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,Z2038,Z2753⟩,⟨⟨Z792,Z3801,Z792,Z792⟩,Z1506,Z2266,(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3858,Z860,Z860⟩,Z1550,Z2340⟩,⟨⟨(R u71 Z303 71),Z3328,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1006,Z3942,Z1006,Z1006⟩,Z1749,Z2437⟩,⟨⟨(R u91 Z519 91),Z3514,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1158,Z4020,Z1158,Z1158⟩,(R u6 Z1915 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3670,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1415,Z4121,Z1415,Z1415⟩,Z2117,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3880,Z894,Z894⟩,(R u32 Z1601 32),Z2362⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3382,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),(R Z3962 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1784,Z2480⟩,⟨⟨Z560,Z3559,Z560,Z560⟩,⟨Z1272,(R Z4039 u45 45),Z1272,Z1272⟩,(R u70 Z1951 70),(R u120 Z2685 120)⟩,⟨⟨Z709,Z3742,Z709,Z709⟩,⟨(R Z1453 u61 61),(R Z4139 u45 45),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z189,(R (R Z3236 u59 59) u64 64),Z189,Z189⟩,⟨(R u91 Z933 91),Z3904,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u105 (R u65 Z1675 65) 105),Z2382⟩,⟨⟨Z425,Z3433,Z425,Z425⟩,⟨(R u70 Z1086 70),Z3980,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1827,Z2511⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3606,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4058,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨(R u32 Z751 32),Z3775,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1486,Z4159,Z1486,Z1486⟩,Z2254,Z2849⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z3298 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z975 u52 52),Z3924,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1718,Z2415⟩,⟨⟨Z463,Z3472,Z463,Z463⟩,⟨(R u7 Z1122 7),Z4000,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1864,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3633,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 Z1386 32),Z4103,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u120 Z2045 120),Z2761⟩,⟨⟨(R u1 Z802 1),Z3810,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1516,Z2270,(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3100 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z870,Z3862,Z870,Z870⟩,(R u91 Z1573 91),Z2345⟩,⟨⟨(R u71 Z311 71),Z3337,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3946,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1757,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z529,Z3521,Z529,Z529⟩,⟨(R Z1186 u56 56),Z4024,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1923 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z682,Z3707,Z682,Z682⟩,⟨(R Z1427 u96 96),Z4125,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3204,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3884,Z902,Z902⟩,(R (R u32 Z1611 32) u64 64),Z2367⟩,⟨⟨(R u1 Z376 1),Z3388,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z3966,Z1057,Z1057⟩,Z1795,Z2485⟩,⟨⟨Z567,Z3564,Z567,Z567⟩,⟨Z1280,Z4043,Z1280,Z1280⟩,(R u7 Z1967 7),Z2689⟩,⟨⟨(R u71 Z721 71),Z3749,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1462,Z4144,Z1462,Z1462⟩,(R (R Z2196 u41 41) u59 59),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3247,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z942 91),Z3908,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1693,Z2390⟩,⟨⟨Z434,Z3439,Z434,Z434⟩,⟨(R u70 Z1095 70),Z3984,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1836,Z2551⟩,⟨⟨Z610,Z3614,Z610,Z610⟩,⟨(R Z1321 u122 122),Z4078,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2003 71),(R Z2726 u61 61)⟩,⟨⟨Z766,Z3782,Z766,Z766⟩,⟨Z1491,Z4166,Z1491,Z1491⟩,Z2258,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z3307 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z3928,Z981,Z981⟩,Z1724,Z2420⟩,⟨⟨Z472,Z3488,Z472,Z472⟩,⟨(R u7 Z1129 7),Z4004,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1881,Z2594⟩,⟨⟨(R u6 Z647 6),Z3644,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1390,Z4107,Z1390,Z1390⟩,(R u120 Z2054 120),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z811 1),Z3818,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1528 u96 96),Z2274,(R u120 Z2909 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3052,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3830,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1534,(R u105 Z2309 105)⟩,⟨⟨(R u7 Z294 7),Z3320,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z998,Z3935,Z998,Z998⟩,Z1736,Z2427⟩,⟨⟨(R Z495 u27 27),Z3500,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1146 71),Z4011,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1892,(R Z2617 u52 52)⟩,⟨⟨Z656,Z3654,Z656,Z656⟩,⟨Z1395,Z4113,Z1395,Z1395⟩,(R u121 (R u105 Z2100 105) 121),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3158,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3873,Z878,Z878⟩,(R Z1584 u96 96),(R Z2354 u45 45)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3353,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z3955,Z1035,Z1035⟩,Z1769,Z2466⟩,⟨⟨(R Z550 u44 44),Z3545,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1223 57),Z4030,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),(R u120 Z2678 120)⟩,⟨⟨(R u7 Z695 7),Z3715,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1433,Z4131,Z1433,Z1433⟩,(R u105 Z2147 105),Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z923 u27 27),Z3897,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u1 Z1647 1),Z2374⟩,⟨⟨(R u65 Z399 65),Z3415,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z3973,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1812,(R u57 Z2496 57)⟩,⟨⟨Z576,Z3589,Z576,Z576⟩,⟨(R Z1292 u58 58),Z4051,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1976 7),Z2697⟩,⟨⟨(R u71 Z730 71),Z3757,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4150,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u105 Z2211 105),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3261 u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z954,Z3917,Z954,Z954⟩,Z1701,(R Z2406 u45 45)⟩,⟨⟨Z446,Z3452,Z446,Z446⟩,⟨(R u70 Z1103 70),Z3993,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1846,(R Z2566 u58 58)⟩,⟨⟨Z619,Z3620,Z619,Z619⟩,⟨(R u91 (R Z1369 u89 89) 91),Z4083,(R u91 (R Z1369 u89 89) 91),(R u91 (R Z1369 u89 89) 91)⟩,Z2022,(R Z2750 u125 125)⟩,⟨⟨(R Z789 u96 96),Z3789,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1497 32),Z2263,(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3839,Z854,Z854⟩,(R u32 Z1543 32),(R u105 Z2320 105)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3324,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z3939,Z1003,Z1003⟩,Z1745,Z2433⟩,⟨⟨(R u91 Z510 91),Z3509,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u71 Z1153 71),Z4015,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,Z2627⟩,⟨⟨(R u70 Z668 70),Z3663,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1409 91),Z4117,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u121 (R u105 Z2107 105) 121),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3877,Z886,Z886⟩,(R u32 Z1593 32),Z2359⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3376,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1043,Z3959,Z1043,Z1043⟩,Z1777,Z2472⟩,⟨⟨Z554,Z3553,Z554,Z554⟩,⟨(R u57 Z1235 57),Z4036,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1947 70),Z2682⟩,⟨⟨(R u7 Z703 7),Z3721,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1450 u61 61),(R Z4135 u45 45),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2169 u122 122),Z2821⟩⟩,⟨⟨⟨Z164,(R (R (R Z3233 u59 59) u61 61) u64 64),Z164,Z164⟩,⟨Z928,Z3901,Z928,Z928⟩,(R Z1661 u41 41),Z2379⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3425,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u6 Z1076 6),Z3977,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2503 57)⟩,⟨⟨Z580,Z3598,Z580,Z580⟩,⟨Z1306,Z4055,Z1306,Z1306⟩,(R u71 Z1991 71),Z2704⟩,⟨⟨(R u32 Z745 32),Z3762,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R u32 Z1483 32),Z4155,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2251,Z2845⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3293,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,(R Z3921 u45 45),Z972,Z972⟩,Z1710,Z2412⟩,⟨⟨Z457,Z3467,Z457,Z457⟩,⟨(R u7 Z1116 7),(R Z3997 u45 45),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1850,Z2583⟩,⟨⟨(R Z628 u69 69),Z3627,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4088,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u120 Z2040 120),Z2758⟩,⟨⟨(R u1 Z795 1),Z3803,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2267,(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3097,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3859,Z863,Z863⟩,(R Z1560 u27 27),Z2341⟩,⟨⟨(R u71 Z308 71),Z3331,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z3943,Z1013,Z1013⟩,Z1751,Z2439⟩,⟨⟨Z522,Z3515,Z522,Z522⟩,⟨Z1163,Z4021,Z1163,Z1163⟩,(R u6 Z1918 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3689,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1416,Z4122,Z1416,Z1416⟩,Z2135,(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z88,Z3198,Z88,Z88⟩,⟨Z896,Z3881,Z896,Z896⟩,(R u32 Z1608 32),Z2363⟩,⟨⟨Z368,Z3384,Z368,Z368⟩,⟨(R Z1053 u69 69),Z3963,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1786,Z2482⟩,⟨⟨Z561,Z3560,Z561,Z561⟩,⟨Z1274,Z4040,Z1274,Z1274⟩,Z1952,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z714 71),Z3743,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1454 u61 61),Z4140,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z2830 u56 56)⟩⟩,⟨⟨⟨Z190,(R (R Z3237 u59 59) u61 61),Z190,Z190⟩,⟨(R u91 Z935 91),Z3905,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1679 65),Z2387⟩,⟨⟨Z428,Z3434,Z428,Z428⟩,⟨(R u70 Z1089 70),Z3981,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,Z2541⟩,⟨⟨(R (R Z605 u5 5) u45 45),Z3609,(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4060,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1999 71),(R Z2722 u61 61)⟩,⟨⟨(R u32 Z755 32),Z3776,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨Z1487,Z4160,Z1487,Z1487⟩,Z2255,Z2850⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z3301 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u52 52),Z3925,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1720,Z2416⟩,⟨⟨Z466,Z3475,Z466,Z466⟩,⟨(R u7 Z1124 7),Z4001,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1874 u5 5) u45 45),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3635,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1387 32),(R Z4104 u45 45),(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2048,Z2762⟩,⟨⟨(R u1 Z804 1),Z3811,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2271,(R u120 Z2906 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3101 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3863,Z872,Z872⟩,Z1575,Z2346⟩,⟨⟨(R u71 Z312 71),Z3339,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3947,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1758,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z530,Z3522,Z530,Z530⟩,⟨(R u120 Z1193 120),Z4025,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1924 6),(R u120 Z2674 120)⟩,⟨⟨Z686,Z3708,Z686,Z686⟩,⟨Z1428,Z4126,Z1428,Z1428⟩,(R (R Z2142 u41 41) u58 58),Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3885,Z905,Z905⟩,(R (R u32 Z1612 32) u64 64),Z2368⟩,⟨⟨(R u1 Z379 1),Z3390,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z3967,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1796,Z2486⟩,⟨⟨Z570,Z3566,Z570,Z570⟩,⟨Z1283,Z4045,Z1283,Z1283⟩,(R u7 Z1968 7),(R u120 Z2690 120)⟩,⟨⟨(R u71 Z723 71),Z3750,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1468,Z4145,Z1468,Z1468⟩,(R u105 Z2198 105),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3257,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z947,Z3911,Z947,Z947⟩,Z1695,Z2392⟩,⟨⟨Z437,Z3441,Z437,Z437⟩,⟨(R u70 Z1097 70),Z3987,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1837,Z2560⟩,⟨⟨Z612,Z3615,Z612,Z612⟩,⟨(R u91 Z1353 91),Z4079,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u71 Z2004 71),Z2730⟩,⟨⟨Z769,Z3783,Z769,Z769⟩,⟨(R u32 Z1492 32),Z4167,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2259,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3313 u96 96),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z988,Z3929,Z988,Z988⟩,Z1725,Z2421⟩,⟨⟨Z474,Z3489,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4005,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1883,Z2606⟩,⟨⟨(R u6 Z648 6),Z3645,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1391,Z4108,Z1391,Z1391⟩,Z2059,(R Z2777 u56 56)⟩,⟨⟨Z814,Z3820,Z814,Z814⟩,(R Z1529 u96 96),(R u105 Z2303 105),(R u120 Z2910 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3833,Z845,Z845⟩,(R u32 Z1536 32),Z2311⟩,⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3936,Z1000,Z1000⟩,Z1741,Z2429⟩,⟨⟨(R Z500 u27 27),Z3501,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u71 Z1148 71),Z4012,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1895,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3656,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1403 91),(R Z4114 u45 45),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u121 (R u105 Z2102 105) 121),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3178,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3874,Z880,Z880⟩,(R u32 Z1588 32),Z2356⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3372,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,Z3956,Z1037,Z1037⟩,Z1772,Z2467⟩,⟨⟨(R Z551 u44 44),Z3546,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1225 57),Z4031,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z697 7),Z3716,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1436,(R Z4132 u45 45),Z1436,Z1436⟩,(R u105 Z2150 105),Z2818⟩⟩,⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨(R Z924 u27 27),Z3898,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u1 Z1650 1),Z2376⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3417,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u6 Z1071 6),Z3974,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2497 57)⟩,⟨⟨Z577,Z3591,Z577,Z577⟩,⟨(R Z1293 u58 58),Z4052,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1977 7),Z2700⟩,⟨⟨(R u71 Z732 71),Z3758,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4151,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2214,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3918,Z957,Z957⟩,Z1704,Z2409⟩,⟨⟨Z448,Z3454,Z448,Z448⟩,⟨Z1105,Z3994,Z1105,Z1105⟩,Z1847,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z622,Z3621,Z622,Z622⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z4084,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,(R Z2034 u56 56),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z790 u96 96),Z3791,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1499,Z2264,(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3840,Z856,Z856⟩,(R u32 Z1544 32),(R Z2326 u125 125)⟩,⟨⟨(R u71 Z301 71),Z3325,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3940,Z1004,Z1004⟩,Z1746,Z2434⟩,⟨⟨(R u91 Z512 91),Z3510,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u71 Z1155 71),Z4016,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),Z2630⟩,⟨⟨(R u70 Z670 70),Z3665,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1410 91),Z4118,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u121 (R u105 Z2109 105) 121),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3182 u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3878,Z889,Z889⟩,(R u32 Z1595 32),Z2360⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3378,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1045,Z3960,Z1045,Z1045⟩,Z1778,Z2473⟩,⟨⟨Z557,Z3555,Z557,Z557⟩,⟨(R Z1237 u27 27),Z4037,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u70 Z1949 70),Z2683⟩,⟨⟨(R u7 Z704 7),Z3722,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1451 u61 61),(R Z4137 u45 45),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2170,Z2823⟩⟩,⟨⟨⟨Z187,(R (R (R Z3234 u59 59) u61 61) u64 64),Z187,Z187⟩,⟨(R u91 Z929 91),Z3902,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1670 65),Z2380⟩,⟨⟨Z421,Z3427,Z421,Z421⟩,⟨(R u6 Z1077 6),Z3978,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2505 57)⟩,⟨⟨(R Z601 u5 5),Z3602,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1312,Z4056,Z1312,Z1312⟩,(R u71 Z1993 71),Z2707⟩,⟨⟨Z746,Z3763,Z746,Z746⟩,⟨(R u32 Z1484 32),Z4156,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2252,Z2846⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z3295 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z973 u52 52),(R Z3922 u45 45),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1715,Z2413⟩,⟨⟨Z459,Z3469,Z459,Z459⟩,⟨(R u7 Z1118 7),(R Z3998 u45 45),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1851,Z2586⟩,⟨⟨(R Z632 u69 69),Z3629,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4089,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,Z2042,Z2759⟩,⟨⟨(R u1 Z798 1),Z3805,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2268,(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3098,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3860,Z866,Z866⟩,(R u91 Z1571 91),Z2342⟩,⟨⟨(R u71 Z309 71),Z3333,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z3944,Z1019,Z1019⟩,Z1752,Z2444⟩,⟨⟨Z527,Z3517,Z527,Z527⟩,⟨(R u32 Z1168 32),Z4022,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1920 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3690,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1417,(R Z4123 u45 45),Z1417,Z1417⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3199,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3882,Z897,Z897⟩,(R (R u32 Z1609 32) u64 64),Z2365⟩,⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1054 u69 69),Z3964,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1789,Z2483⟩,⟨⟨Z563,Z3561,Z563,Z563⟩,⟨Z1275,Z4041,Z1275,Z1275⟩,Z1958,Z2687⟩,⟨⟨(R u71 Z717 71),Z3745,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1456,Z4141,Z1456,Z1456⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3245,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3906,Z937,Z937⟩,(R u105 (R u65 Z1681 65) 105),Z2388⟩,⟨⟨Z431,Z3436,Z431,Z431⟩,⟨(R u70 Z1091 70),Z3982,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1830,Z2547⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3611,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4061,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2000 71),(R Z2724 u61 61)⟩,⟨⟨(R u32 Z758 32),Z3778,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1488,Z4161,Z1488,Z1488⟩,Z2256,Z2858⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3302,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u52 52),Z3926,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1721,Z2418⟩,⟨⟨Z469,Z3477,Z469,Z469⟩,⟨(R u7 Z1126 7),Z4002,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1876 u5 5) u45 45),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3641,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u32 Z1388 32),Z4105,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u120 Z2049 120),Z2770⟩,⟨⟨(R u1 Z806 1),Z3816,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1525,Z2272,(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3102 u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3864,Z873,Z873⟩,Z1576,Z2348⟩,⟨⟨(R u71 Z313 71),Z3341,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1028 u5 5),Z3948,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1760,(R Z2459 u64 64)⟩,⟨⟨Z532,Z3524,Z532,Z532⟩,⟨(R u120 Z1196 120),Z4026,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1925 6),Z2675⟩,⟨⟨(R u7 Z688 7),Z3710,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1429,Z4127,Z1429,Z1429⟩,(R (R Z2143 u44 44) u58 58),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3886,Z911,Z911⟩,(R (R u32 Z1613 32) u64 64),Z2369⟩,⟨⟨(R u1 Z382 1),Z3410,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),Z3968,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1798,Z2487⟩,⟨⟨Z572,Z3568,Z572,Z572⟩,⟨Z1286,Z4046,Z1286,Z1286⟩,(R u7 Z1971 7),(R u120 Z2691 120)⟩,⟨⟨(R u71 Z726 71),Z3753,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4146,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u105 Z2200 105),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3258 u123 123) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z951,Z3912,Z951,Z951⟩,Z1696,Z2399⟩,⟨⟨Z440,Z3443,Z440,Z440⟩,⟨(R u70 Z1099 70),Z3988,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1839,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z613,Z3616,Z613,Z613⟩,⟨(R u91 Z1354 91),Z4080,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z2005,Z2736⟩,⟨⟨Z772,Z3784,Z772,Z772⟩,(R u32 Z1493 32),Z2260,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3317,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z990,Z3930,Z990,Z990⟩,Z1730,Z2422⟩,⟨⟨Z478,Z3491,Z478,Z478⟩,⟨(R u71 Z1139 71),Z4006,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,Z2613⟩,⟨⟨(R u6 Z650 6),Z3651,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1392 32),Z4110,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u121 (R u105 Z2093 105) 121),(R Z2779 u56 56)⟩,⟨⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1530 u96 96),Z2304,(R u120 Z2911 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458773 ok2458773)
