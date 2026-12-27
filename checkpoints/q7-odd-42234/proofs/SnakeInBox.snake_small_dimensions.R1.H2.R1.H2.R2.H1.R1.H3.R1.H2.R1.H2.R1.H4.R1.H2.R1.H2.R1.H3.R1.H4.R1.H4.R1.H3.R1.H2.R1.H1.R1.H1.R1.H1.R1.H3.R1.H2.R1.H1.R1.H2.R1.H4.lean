import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2448728 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 117657945423896) (lf 286739) (lf 286739)) (lf 3154468903) (lf 1794195) (lf 139654890193136)) (node (node (lf 270353) (lf 128656283091016) (lf 270353) (lf 270353)) (lf 32439015923739) (lf 140202699612367) (lf 3342661)) (node (lf 10404369013426501156891) (lf 13624713411) (lf 61030211084331) (lf 3375481)) (node (lf 99517413499043) (lf 129206509478091) (lf 69826438291503) (lf 12080701492))) (node (node (node (lf 565253) (lf 15301640232) (lf 565253) (lf 565253)) (lf 3691421747) (lf 14564384919) (lf 3514795)) (node (node (lf 1237139) (lf 126458199326806) (lf 1237139) (lf 1237139)) (lf 4094124061) (lf 6913024035) (lf 3391829)) (node (lf 12684861595) (lf 125907840344261) (lf 68727060930667) (lf 3383707)) (node (lf 127005338427555) (lf 14027432139) (lf 140203773452495) (lf 15704342535))) (node (node (node (lf 684626317392527492) (lf 131953475846196) (lf 684626317392527492) (lf 684626317392527492)) (lf 12148048020) (lf 6107521051) (lf 3522835)) (node (node (lf 47830433718291) (lf 136354743648356) (lf 47830433718291) (lf 47830433718291)) (lf 1564735) (lf 127558718357668) (lf 3539297)) (node (lf 10671579287) (lf 127007083520195) (lf 132507057873069) (lf 12214902838)) (node (lf 58827831861283) (lf 7449731143) (lf 16175177961) (lf 12214255633))) (node (node (node (lf 647185) (lf 109963645616186) (lf 647185) (lf 647185)) (lf 450585) (lf 1826911) (lf 3408169)) (node (node (lf 7896026205551422750854) (lf 139654620758136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 860289795624386718) (lf 136904835916005) (lf 3211631)) (node (lf 3422904355) (lf 119311039013063) (lf 9298240007368015970476) (lf 15704563818)) (node (lf 7315267629) (lf 7583965261) (lf 69826438225983) (lf 15704342545)))) (node (node (node (node (lf 1597573) (lf 128653061865496) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 14564368533) (lf 16913465584)) (node (node (lf 1319057) (lf 139651399532616) (lf 1319057) (lf 1319057)) (lf 11584834534455803985946) (lf 1144036915530088654) (lf 3375433)) (node (lf 120409073885339) (lf 1663171) (lf 109411845445267746617638954) (lf 3473785)) (node (lf 810742502000967812) (lf 129207314800843) (lf 132507192090831) (lf 12483354682))) (node (node (node (lf 1613957) (lf 16643981352) (lf 1613957) (lf 1613957)) (lf 3959873587) (lf 136903762043093) (lf 3178765)) (node (node (lf 46732801155093) (lf 138552827412566) (lf 46732801155093) (lf 46732801155093)) (lf 8389107765) (lf 55531981545509) (lf 3359063)) (node (lf 846764701413228692) (lf 8412670170696942895236) (lf 59930565189709) (lf 3506559)) (node (lf 1035923583015338118) (lf 15906513101) (lf 8855513644349823500462) (lf 16643981319))) (node (node (node (lf 630801) (lf 102266795671606) (lf 630801) (lf 630801)) (lf 34638307680295) (lf 14698504347) (lf 3162391)) (node (node (lf 47832446984211) (lf 131956831289446) (lf 47832446984211) (lf 47832446984211)) (lf 8523341871) (lf 1612349146651181094) (lf 3457381)) (node (lf 14966579351) (lf 127008023044291) (lf 139104127639757) (lf 13422862408)) (node (lf 129205167038635) (lf 14966989007) (lf 811059) (lf 13422362641))) (node (node (node (lf 1302673) (lf 125356808634426) (lf 1302673) (lf 1302673)) (lf 434217) (lf 8523604055) (lf 3227955)) (node (lf 720660063086346376) (lf 1144019320927797406) (lf 136904835915977) (lf 3408241)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 69826572574827) (lf 16644087928)) (node (lf 90673421238059478307651620) (lf 132505178579145) (lf 1720444884026638398) (lf 16643981329)))) (node (node (node (node (lf 1335443) (lf 139648178307096) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 52232641372183) (lf 3219847)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 105015911211163) (lf 778321) (lf 3490121)) (node (lf 120409073868947) (lf 55531042054213) (lf 131407546245323) (lf 3219847)) (node (lf 56627600613411) (lf 1053962173263995074) (lf 132507192058031) (lf 14362001415))) (node (node (node (lf 581639) (lf 102266661453876) (lf 581639) (lf 581639)) (lf 3959840787) (lf 136903762026697) (lf 3293453)) (node (node (lf 117110136283283) (lf 128657491050586) (lf 117110136283283) (lf 117110136283283)) (lf 139100906021045) (lf 1603336999258325028) (lf 3490135)) (node (lf 2080595991) (lf 47833655337027) (lf 62129722662989) (lf 1187845)) (node (lf 26940786663433) (lf 5436465227) (lf 1657386792662171728) (lf 17046683655))) (node (node (node (lf 1417361) (lf 119858981978166) (lf 1417361) (lf 1417361)) (lf 12282282134) (lf 1024091) (lf 3244315)) (node (node (lf 100615582834835) (lf 131957099724906) (lf 100615582834835) (lf 100615582834835)) (lf 69823216705567) (lf 128108608413863) (lf 3424615)) (node (lf 2214846489) (lf 8486466157489704943750) (lf 132507057823917) (lf 14362386518)) (node (lf 129205167022243) (lf 14966972615) (lf 16712016089) (lf 14362001425))) (node (node (node (lf 1433735) (lf 136351925076026) (lf 1433735) (lf 1433735)) (lf 8120606761) (lf 69825364451415) (lf 3522875)) (node (lf 972865490711117960) (lf 1441185969645944864) (lf 136905372803273) (lf 3506545)) (node (lf 24741763391523) (lf 8560262142083443769480) (lf 62129856897071) (lf 17046741118)) (node (lf 15906218155) (lf 1761493) (lf 17114718399) (lf 17046683665)))) (node (node (node (node (lf 1089541) (lf 13422362664) (lf 1089541) (lf 1089541)) (lf 3288703017) (lf 188022327394326) (lf 3350935)) (node (node (lf 10134659219) (lf 138552693194836) (lf 10134659219) (lf 10134659219)) (lf 104466155389082) (lf 6778806339) (lf 3178833)) (node (lf 270365) (lf 125907571876035) (lf 129758144315562) (lf 3441021)) (node (lf 56628540137507) (lf 7315497035) (lf 131407411994831) (lf 15301640199))) (node (node (node (lf 1630343) (lf 119858847760436) (lf 1630343) (lf 1630343)) (lf 11363464594523139899412) (lf 1117012018962530504) (lf 3244303)) (node (node (lf 117110136348821) (lf 139652607492186) (lf 117110136348821) (lf 117110136348821)) (lf 139100905971869) (lf 128108474179749) (lf 3440993)) (node (lf 10805829787) (lf 56630687883331) (lf 110016824881924623227781164) (lf 1089576)) (node (lf 32438747504683) (lf 5302214727) (lf 1657386792527724592) (lf 327697))) (node (node (node (lf 1679533) (lf 131953610063926) (lf 1679533) (lf 1679533)) (lf 3691421737) (lf 1024085) (lf 3309861)) (node (node (lf 118209782145171) (lf 136355548954736) (lf 118209782145171) (lf 118209782145171)) (lf 140200551866543) (lf 127558852591782) (lf 3391851)) (node (lf 88521290514576) (lf 1477224663142154248) (lf 139104127590573) (lf 15301910628)) (node (lf 1417261) (lf 1712209) (lf 208915598770236) (lf 15301640209))) (node (node (node (lf 1695919) (lf 117661166649416) (lf 1695919) (lf 1695919)) (lf 8120508441) (lf 69825364418591) (lf 3547567)) (node (lf 50029859659795) (lf 5033746499) (lf 1117024664621465800) (lf 3424627)) (node (lf 55528357437477) (lf 58829979639883) (lf 61030076833871) (lf 10200743943)) (node (lf 15906349229) (lf 1794263) (lf 17114833145) (lf 100065759117336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 119856968712216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 981902380739608722) (lf 17047716088)) (node (node (lf 401425) (lf 131954818023496) (lf 401425) (lf 401425)) (lf 94902964506261946789871642) (lf 140202699612319) (lf 3162439)) (node (lf 102815008792731) (lf 1614019) (lf 59930564976683) (lf 3408249)) (node (lf 125905692565667) (lf 129206375243971) (lf 110620845065368920025317422) (lf 12214255623))) (node (node (node (lf 1122437) (lf 15435874344) (lf 1122437) (lf 1122437)) (lf 3959857203) (lf 14967038103) (lf 3547567)) (node (node (lf 1269907) (lf 128657222615126) (lf 1269907) (lf 1269907)) (lf 8389107771) (lf 7181459523) (lf 3424597)) (node (lf 10805813397) (lf 125908377215173) (lf 62129722712141) (lf 3408255)) (node (lf 127005875298467) (lf 13758980293) (lf 140203773452463) (lf 15704580202))) (node (node (node (lf 900799099506311300) (lf 136351522422836) (lf 900799099506311300) (lf 900799099506311300)) (lf 103366241058964) (lf 1558297154224209946) (lf 3178773)) (node (node (lf 47830836387863) (lf 138553766936676) (lf 47830836387863) (lf 47830836387863)) (lf 4228341815) (lf 129757741613220) (lf 3375461)) (node (lf 12819095707) (lf 127007486189767) (lf 139104127639781) (lf 12482723845)) (node (lf 10994520702001000833058) (lf 7449862223) (lf 16175145169) (lf 12215001142))) (node (node (node (lf 385031) (lf 116560715481146) (lf 385031) (lf 385031)) (lf 991287) (lf 6376087639) (lf 3522857)) (node (node (lf 1253401) (lf 139654889193596) (lf 1253401) (lf 1253401)) (lf 1144019321196298414) (lf 128108608659657) (lf 3285391)) (node (lf 6644129827) (lf 128106595147913) (lf 9298240007367613317292) (lf 16107044869)) (node (lf 4094009381) (lf 7583965257) (lf 210015244632158) (lf 15704662122)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 14295802005) (lf 3162371)) (node (node (lf 1450129) (lf 117661971955796) (lf 1450129) (lf 1450129)) (lf 105016045559979) (lf 1004422578034032798) (lf 3408201)) (node (lf 102815008776339) (lf 1613893) (lf 13355938164705535279146) (lf 3506553)) (node (lf 1026915284114751620) (lf 129207314768067) (lf 132507192090799) (lf 13422362631))) (node (node (node (lf 73735) (lf 16912449576) (lf 73735) (lf 73735)) (lf 3691405347) (lf 119311441764505) (lf 3195149)) (node (node (lf 83417800140907063963435012) (lf 139652339056726) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 68723570810925) (lf 59930162274341) (lf 3408215)) (node (lf 1302559) (lf 8412670172895966150788) (lf 59930565189677) (lf 3539327)) (node (lf 1035927981531652230) (lf 15906480325) (lf 9372026984762365821102) (lf 16644104312))) (node (node (node (lf 630813) (lf 109963377180726) (lf 630813) (lf 630813)) (lf 105015642742935) (lf 122060489179290) (lf 3211543)) (node (node (lf 47832447049751) (lf 136354877866086) (lf 47832447049751) (lf 47832447049751)) (lf 8523341855) (lf 1612345298024710182) (lf 3506533)) (node (lf 14966841503) (lf 127008023109831) (lf 139104127639725) (lf 14227767301)) (node (lf 102816082649251) (lf 16040730831) (lf 24831082546) (lf 13422960712))) (node (node (node (lf 1433745) (lf 126456320278586) (lf 1433745) (lf 1433745)) (lf 434201) (lf 6376054815) (lf 3277107)) (node (lf 7969714099905612644488) (lf 4228358193) (lf 136905372803301) (lf 3441009)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 62129856929871) (lf 16912449541)) (node (lf 11879686315) (lf 1080978823360118928) (lf 1720444884026638398) (lf 16644186232)))) (node (node (node (node (lf 1597587) (lf 12080021544) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 188022797295686) (lf 3227907)) (node (node (lf 1812127763) (lf 128657088397396) (lf 1812127763) (lf 1812127763)) (lf 104466222637226) (lf 193520355377184) (lf 3162443)) (node (lf 837756402579759250) (lf 55531042086981) (lf 131407546245291) (lf 3375485)) (node (lf 56628003282983) (lf 1053962173398212802) (lf 140203907735759) (lf 14362402902))) (node (node (node (lf 1122439) (lf 109963242962996) (lf 1122439) (lf 1122439)) (lf 92484965266054652776169490) (lf 119311307448473) (lf 3326221)) (node (node (lf 99516339658901) (lf 131956025983066) (lf 99516339658901) (lf 99516339658901)) (lf 139100906021037) (lf 1603340847750348836) (lf 3391835)) (node (lf 4228112407) (lf 47834058006599) (lf 62129722662957) (lf 1187973)) (node (lf 2751782921) (lf 5436465223) (lf 1657386792662171696) (lf 17046757502))) (node (node (node (lf 1679505) (lf 125356540198966) (lf 1679505) (lf 1679505)) (lf 104465886920854) (lf 745501) (lf 3277083)) (node (node (lf 100615985504407) (lf 136355146301546) (lf 100615985504407) (lf 100615985504407)) (lf 105015911309487) (lf 131407143297191) (lf 3457383)) (node (lf 270367) (lf 1646665) (lf 139104396091597) (lf 14630469637)) (node (lf 837765199746654370) (lf 16040714439) (lf 16712007896) (lf 14362484822))) (node (node (node (lf 1695879) (lf 138550948364346) (lf 1695879) (lf 1695879)) (lf 335897) (lf 69825364451407) (lf 3350935)) (node (lf 1269787) (lf 1597507) (lf 1117024664621465828) (lf 3539313)) (node (lf 55528088969251) (lf 8560262142083443753096) (lf 69826572574799) (lf 139271)) (node (lf 12685025453) (lf 1794261) (lf 17114587327) (lf 17046839422)))) (node (node (node (node (lf 73733) (lf 14227767336) (lf 73733) (lf 73733)) (lf 7583703085) (lf 1540282755446259734) (lf 3416479)) (node (node (lf 10403094675) (lf 139652204838996) (lf 10403094675) (lf 10403094675)) (lf 1548349) (lf 6778806307) (lf 3211601)) (node (lf 499741) (lf 125907840311491) (lf 130857655943338) (lf 3473789)) (node (lf 56628540203047) (lf 630853) (lf 131407411994799) (lf 15301927012))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 103915996881045) (lf 977398781112287384) (lf 3260687)) (node (node (lf 7822122132367603810436) (lf 126459138850916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 851282596235411612) (lf 130307497435301) (lf 3473761)) (node (lf 10805829783) (lf 56630687948871) (lf 132507057873125) (lf 12080021509)) (node (lf 58826892337187) (lf 6375989323) (lf 16175194349) (lf 1187880))) (node (node (node (lf 918828892453732484) (lf 136351656640566) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691421721) (lf 696349) (lf 3326245)) (node (node (lf 118209782210711) (lf 138554572243056) (lf 118209782210711) (lf 118209782210711)) (lf 140200551866527) (lf 1071984270166769830) (lf 3441003)) (node (lf 88521156264080) (lf 1477224663142137864) (lf 9298240007368016167116) (lf 15435874309)) (node (lf 3288703019) (lf 5436465225) (lf 16980484285) (lf 15302008932))) (node (node (node (lf 927837191354318982) (lf 119860189937736) (lf 927837191354318982) (lf 927837191354318982)) (lf 1531963) (lf 122610245099727) (lf 3424579)) (node (lf 50031738740763) (lf 6644359235) (lf 1117024664621449416) (lf 3473779)) (node (lf 55528894308389) (lf 12175256455500821782594) (lf 69826438324303) (lf 327687)) (node (lf 1433647) (lf 1761475) (lf 17114833137) (lf 102264782405656))))) (node (node (node (node (node (lf 1204357) (lf 125354526933016) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 1744981) (lf 17047716080)) (node (node (lf 663569) (lf 136352864600136) (lf 663569) (lf 663569)) (lf 11584834534455804051498) (lf 140202699579599) (lf 3227975)) (node (lf 120407194837147) (lf 13624729795) (lf 13355938164705535475786) (lf 3424633)) (node (lf 125906229436579) (lf 129207314784459) (lf 132507192090855) (lf 12214919222))) (node (node (node (lf 1220741) (lf 15704342568) (lf 1220741) (lf 1220741)) (lf 3557187619) (lf 122609976533143) (lf 3383707)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 68723570860085) (lf 7181459491) (lf 3473749)) (node (lf 12684894365) (lf 125908377247941) (lf 62129722712109) (lf 3441023)) (node (lf 127005875364007) (lf 15906480331) (lf 9372026984762366017742) (lf 16107044871))) (node (node (node (lf 237585) (lf 138550545711156) (lf 237585) (lf 237585)) (lf 1499191) (lf 14967070923) (lf 3195157)) (node (node (lf 47832447000599) (lf 139653278580836) (lf 47832447000599) (lf 47832447000599)) (lf 8523341883) (lf 1892455) (lf 3391845)) (node (lf 14966579355) (lf 127008023060679) (lf 130307900350669) (lf 12483338298)) (node (lf 102815948431523) (lf 14027448523) (lf 16175145137) (lf 12482723857))) (node (node (node (lf 647175) (lf 117660227125306) (lf 647175) (lf 647175)) (lf 8120623145) (lf 8523604059) (lf 3309867)) (node (lf 84122774184073) (lf 1144019321196298398) (lf 136905372803303) (lf 3342703)) (node (lf 87650737709102135901454371) (lf 128107668906181) (lf 1957999) (lf 16107217008)) (node (lf 7315234853) (lf 101553901283135817486237712) (lf 210015244632126) (lf 16107044881)))) (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 118761551593620) (lf 3187075)) (node (node (lf 1712273) (lf 119860995244116) (lf 1712273) (lf 1712273)) (lf 105016045559963) (lf 1144036915530088606) (lf 3424585)) (node (lf 120407194820755) (lf 55530236715075) (lf 13355929156955920744490) (lf 3539321)) (node (lf 1026919682631049348) (lf 981897982156300482) (lf 140203907735783) (lf 13422878792))) (node (node (node (lf 188423) (lf 17046683688) (lf 188423) (lf 188423)) (lf 3691405331) (lf 136903762043081) (lf 3244301)) (node (node (lf 99516071190675) (lf 125358956118106) (lf 99516071190675) (lf 99516071190675)) (lf 103916399665325) (lf 1603340847750594628) (lf 3424599)) (node (lf 4228128799) (lf 1630279) (lf 68726792478765) (lf 57349)) (node (lf 26940786663461) (lf 1062963875027697860) (lf 9372026984762097385646) (lf 16912449543))) (node (node (node (lf 9887797121271134814212) (lf 116560447045686) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12752183462) (lf 745557) (lf 3227927)) (node (node (lf 84022336846697872777953286) (lf 138553901154406) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823216705591) (lf 1612349146650951718) (lf 3359079)) (node (lf 8191210140627843104918) (lf 7896134315035445444742) (lf 139104396091621) (lf 14228168788)) (node (lf 129204361715875) (lf 13893198023) (lf 2039929) (lf 14227767313))) (node (node (node (lf 1695889) (lf 128655343566906) (lf 1695889) (lf 1695889)) (lf 991285) (lf 8523604047) (lf 3506485)) (node (lf 972861642219094152) (lf 4228259873) (lf 132506789388489) (lf 3457393)) (node (lf 93469629776035) (lf 8560226109437932765320) (lf 62129856929839) (lf 16912523388)) (node (lf 11611234469) (lf 1080978823360086160) (lf 1720444884026638398) (lf 16912449553)))) (node (node (node (node (lf 1597603) (lf 12214255656) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 1540282755446259734) (lf 3260675)) (node (node (lf 3422740499) (lf 131955623329876) (lf 3422740499) (lf 3422740499)) (lf 104466222637210) (lf 6913040483) (lf 3244363)) (node (lf 981871590655615122) (lf 97926090784102505085681668) (lf 130857723322570) (lf 3391869)) (node (lf 56628540153895) (lf 1679437) (lf 140203907735727) (lf 14630469639))) (node (node (node (lf 1237127) (lf 116560312827956) (lf 1237127) (lf 1237127)) (lf 1482805) (lf 136903762026649) (lf 3162383)) (node (node (lf 117108525703317) (lf 136354072559706) (lf 117108525703317) (lf 117108525703317)) (lf 139100906021021) (lf 130307766132933) (lf 3318163)) (node (lf 6375858207) (lf 56630687899719) (lf 68726792429645) (lf 10200743941)) (node (lf 10920688686960707141640) (lf 6376005711) (lf 13577312605488510795824) (lf 10200743953))) (node (node (node (lf 1417373) (lf 126456051843126) (lf 1417373) (lf 1417373)) (lf 104465886920854) (lf 8389353557) (lf 3522847)) (node (node (lf 118209782161559) (lf 138554169589866) (lf 118209782161559) (lf 118209782161559)) (lf 105015911309471) (lf 130857454854342) (lf 3506535)) (node (lf 270365) (lf 44535120453701) (lf 139104396091565) (lf 14630821978)) (node (lf 1053937981860438178) (lf 16040845519) (lf 2072701) (lf 14630469649))) (node (node (node (lf 1433759) (lf 139650460008506) (lf 1433759) (lf 1433759)) (lf 991273) (lf 69825364451359) (lf 3375425)) (node (lf 32437539397651) (lf 4765294659) (lf 1080992019110461640) (lf 3359091)) (node (lf 55528357404707) (lf 1663051) (lf 69826572574767) (lf 1187847)) (node (lf 12684992677) (lf 1745091) (lf 140203773386943) (lf 10200875032)))) (node (node (node (node (lf 172037) (lf 14362001448) (lf 172037) (lf 172037)) (lf 7583703081) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 1220755) (lf 119861129461846) (lf 1220755) (lf 1220755)) (lf 4094124085) (lf 7181492323) (lf 3342673)) (node (lf 10805813403) (lf 125908377182403) (lf 1941613) (lf 3539325)) (node (lf 88858040197222780681601030) (lf 7315497029) (lf 140203773485263) (lf 15435874311))) (node (node (node (lf 40134926082057) (lf 126455917625396) (lf 40134926082057) (lf 40134926082057)) (lf 12617949348) (lf 1117012018962530456) (lf 3293455)) (node (node (lf 7822230220957683957892) (lf 128658162139236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1135011022429847708) (lf 129757943210180) (lf 3490145)) (node (lf 12819112095) (lf 98530627489893313900199942) (lf 139104396091627) (lf 12080685108)) (node (lf 58827831877675) (lf 7449731147) (lf 132507192107217) (lf 12080021521))) (node (node (node (lf 253969) (lf 138550679928886) (lf 253969) (lf 253969)) (lf 8120623157) (lf 1024077) (lf 3211559)) (node (node (lf 7895918115861830975622) (lf 139654083887216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200551833775) (lf 130857387475110) (lf 3457387)) (node (lf 2617548835) (lf 119310502125765) (lf 9298240007368016167084) (lf 15436128358)) (node (lf 3288703013) (lf 7583965263) (lf 16980476092) (lf 15435874321))) (node (node (node (lf 1187857) (lf 125357748158536) (lf 1187857) (lf 1187857)) (lf 34638710399027) (lf 140202699612375) (lf 3178821)) (node (lf 50031738707987) (lf 11880144576919061954627) (lf 1925227) (lf 3506547)) (node (lf 55528894341157) (lf 12175328513094859710530) (lf 69826438324271) (lf 1105960)) (node (lf 3288719399) (lf 1761427) (lf 17114800369) (lf 109961363914776))))) (node (node (node (node (node (lf 1335429) (lf 126454038577176) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 186922681532436) (lf 17047683312)) (node (node (lf 1187977) (lf 138551887888456) (lf 1187977) (lf 1187977)) (lf 11584834534455804051482) (lf 140202699579551) (lf 3342663)) (node (lf 102814874558611) (lf 1630403) (lf 13355938164705535475754) (lf 3449251)) (node (lf 125906229502117) (lf 129206509461699) (lf 140203907735787) (lf 12482723847))) (node (node (node (lf 1351813) (lf 16107044904) (lf 1351813) (lf 1351813)) (lf 3557187603) (lf 999917878962077846) (lf 3178761)) (node (node (lf 46732801122323) (lf 136353804124246) (lf 46732801122323) (lf 46732801122323)) (lf 4094074925) (lf 1876069) (lf 3490133)) (node (lf 12684861589) (lf 7822338331541218279556) (lf 68726792478821) (lf 3473791)) (node (lf 819750800901554310) (lf 14027432133) (lf 9372026984762366017710) (lf 16107233392))) (node (node (node (lf 368657) (lf 139650057355316) (lf 368657) (lf 368657)) (lf 3691307031) (lf 14967070875) (lf 3277077)) (node (node (lf 47830836371475) (lf 128658296356966) (lf 47830836371475) (lf 47830836371475)) (lf 8523341879) (lf 1612349146651181126) (lf 3424613)) (node (lf 12819095703) (lf 127007486173379) (lf 130307900350637) (lf 13422362629)) (node (lf 129204227498147) (lf 14027448519) (lf 8892402629997261095088) (lf 12483436602))) (node (node (node (lf 9961593105864873607174) (lf 119859250413626) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8120623129) (lf 6376054863) (lf 3457325)) (node (lf 119307280507029) (lf 1144019321196232862) (lf 132506789404873) (lf 3375473)) (node (lf 11208532131) (lf 128106595131529) (lf 62129856929895) (lf 16643981317)) (node (lf 7315365933) (lf 114912858317001) (lf 210015244501054) (lf 16107315312)))) (node (node (node (node (lf 1597575) (lf 138548666662936) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 1761367) (lf 3195139)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (lf 103916399583387) (lf 1144036915261587614) (lf 3457353)) (node (lf 120409073901723) (lf 55531042021443) (lf 13355938164155175485482) (lf 3187075)) (node (lf 1368103) (lf 1053955576194228418) (lf 132507192058063) (lf 14228185172))) (node (node (node (lf 319495) (lf 100067638165556) (lf 319495) (lf 319495)) (lf 3959840803) (lf 136903762043033) (lf 3260685)) (node (node (lf 99516339626131) (lf 126458467762266) (lf 99516339626131) (lf 99516339626131)) (lf 103916399665309) (lf 1603340847750594596) (lf 3473751)) (node (lf 6375612447) (lf 43435608825923) (lf 68727060930661) (lf 1105925)) (node (lf 2751782949) (lf 1695823) (lf 1974385) (lf 16912539772))) (node (node (node (lf 1286289) (lf 117659958689846) (lf 1286289) (lf 1286289)) (lf 12752183446) (lf 745549) (lf 3277079)) (node (node (lf 84023517546408279848181766) (lf 139653412798566) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 69823216705583) (lf 131407277777063) (lf 3408231)) (node (lf 1318945) (lf 8486466154191170060422) (lf 132507057823949) (lf 14362001413)) (node (lf 129205167055019) (lf 16040714443) (lf 3080313) (lf 14228267092))) (node (node (node (lf 1302663) (lf 131953878499386) (lf 1302663) (lf 1302663)) (lf 3557105689) (lf 8523603999) (lf 3391803)) (node (lf 972865490711134344) (lf 499745) (lf 136904835899593) (lf 3482023)) (node (lf 1351717) (lf 8560262138234951729288) (lf 69826572574823) (lf 17046683653)) (node (lf 12684992683) (lf 1080978823225868432) (lf 17114718431) (lf 16912621692)))) (node (node (node (node (lf 873787397950718084) (lf 12482723880) (lf 873787397950718084) (lf 873787397950718084)) (lf 7583703087) (lf 188022797295638) (lf 3326211)) (node (node (lf 10109040946669330530323) (lf 136353669906516) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 103366643761306) (lf 7181475939) (lf 3342667)) (node (lf 237595) (lf 97926681079912863791333380) (lf 130857723322538) (lf 3416479)) (node (lf 56628003266595) (lf 5167996997) (lf 140203773485287) (lf 14630838362))) (node (node (node (lf 1368199) (lf 117659824472116) (lf 1368199) (lf 1368199)) (lf 3557187605) (lf 136903761928345) (lf 3211535)) (node (node (lf 117110136316053) (lf 138553095848026) (lf 117110136316053) (lf 117110136316053)) (lf 139100905971885) (lf 130307766132901) (lf 3375457)) (node (lf 86441664369572614550798358) (lf 56630151012419) (lf 68726792429613) (lf 327685)) (node (lf 1400875) (lf 7449747535) (lf 1657386792661942320) (lf 10201735192))) (node (node (node (lf 1679517) (lf 128655075131446) (lf 1679517) (lf 1679517)) (lf 450613) (lf 696397) (lf 3522851)) (node (node (lf 100615985488019) (lf 139653681234026) (lf 100615985488019) (lf 100615985488019)) (lf 140200551866551) (lf 130857454854310) (lf 3359083)) (node (lf 270361) (lf 1477224663142154308) (lf 139104127590605) (lf 15301640197)) (node (lf 1053944579064430763) (lf 8781650092566125297862) (lf 8389500989) (lf 14630920282))) (node (node (node (lf 1695903) (lf 116561655005256) (lf 1695903) (lf 1695903)) (lf 991257) (lf 69825364418639) (lf 3522881)) (node (lf 50031738724379) (lf 5033730115) (lf 1117020816129425608) (lf 3391859)) (node (lf 55528894275619) (lf 58829174300739) (lf 69826438324327) (lf 1187975)) (node (lf 15906218149) (lf 1745043) (lf 140203706269886) (lf 98966247473176)))) (node (node (node (node (lf 303109) (lf 14630469672) (lf 303109) (lf 303109)) (lf 97318457409680) (lf 14564384967) (lf 3482023)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 4094124077) (lf 6913024067) (lf 3375445)) (node (lf 10537361557) (lf 117111747322053) (lf 62129722712165) (lf 3359103)) (node (lf 100617059360931) (lf 893005) (lf 140203773485231) (lf 15436144742))) (node (node (node (lf 79790579942186610048679940) (lf 128654940913716) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12617949332) (lf 1794139) (lf 3326223)) (node (node (lf 1237015) (lf 131956697071716) (lf 1237015) (lf 1237015)) (lf 1135011022027194524) (lf 129757943210148) (lf 3514795)) (node (lf 14966595743) (lf 98531217785703672605851654) (lf 132507057873101) (lf 12214255621)) (node (lf 58827831894059) (lf 6375989319) (lf 16175194345) (lf 12080783412))) (node (node (node (lf 385041) (lf 139650191573046) (lf 385041) (lf 385041)) (lf 450601) (lf 1024029) (lf 3309863)) (node (node (lf 7896026202252887867526) (lf 138555109113976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 140200551833759) (lf 132506789404901) (lf 3342701)) (node (lf 2886000675) (lf 128106595147973) (lf 8855504637150434525356) (lf 15704342533)) (node (lf 4094042157) (lf 62127843418185) (lf 2089087) (lf 15436226662))) (node (node (node (lf 139273) (lf 126457259802696) (lf 139273) (lf 139273)) (lf 33539064422427) (lf 122610245099679) (lf 3195205)) (node (lf 10404368998033204142098) (lf 13356277955) (lf 61030211084363) (lf 3252619)) (node (lf 88253503491431971867082756) (lf 120410416455883) (lf 69826438291535) (lf 12080021511)) (node (lf 4228259887) (lf 1794243) (lf 16980582641) (lf 116558433779736))))))
set_option maxRecDepth 524288 in
private def p2448728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8e38386a294530fcc3e746c78e0e1b1a346c7070d19289e24e857713c5289638387250bc9288e2b285b094430b042f24a1f866a287620984c714371b4c3574a1992ca27842f34a17811a022c28e85270b8e16143f14a1585820932497c4ef125d284e2d78606925f0234043892e8ddb1bbc3764a11866a283e1f18356941b0c241c64a0b89c6259a504c2c50bc9281e28f89c0940b15bc19a8a0392fe178a500c011002a100a047c7e30a3e023c4e046398c72019a4ffc335083127f626f84bc8d7b1afc35e49119222141a4fdc089010e10d44f849f9817e105a4fbc9e1099927d62d8871f8e3e27ce39086e693e302dc07849ef8112021c06a80ee93db159c24e84c688570224043826304ee1f0c3db80d5085603ba4f5c17b1241252e185836a8c4b1894160894a93d326242f1461d8da2187439285e2835b06b42d949e789c216b24f2c42d0ba5278e0ca84c8927f06542e584c9127e1bda4f0c72513bf1c1c36849dd8d561c5c37b49db84ea1eea4ecc32d06d5275e4be870093ab028c08a40c5818a105a4e9c21d0b6527462fc87ee939f15a42f149cd8802044a4e5c29b0bb927260a884928c5301341bd86930c51271e4c584ae938b068c26e49c3834613624e0c497095d1a9e16286a68cef17ec3f946238c4619da4dfc71f0c4a1b0c25749bd8aee131a4ddc569136d26e630e86c7095d26de23485e2936b11643e748eb84e61eea38ac8eb0d8d1b161f185b08c370f8c2dc408f811e186c4ce46a1866a132a305c5770991023e0b787bb02f61efc305860d011e1eda306c0b70481182e3dd817b0f7e05cc0bc86f70d8a1a843f187cf135a1f3c0b784970eea1cc403e845908b61fbc02686290c1a182c38a823d061e0ac400187c70462172a4d9c4590fdd26c629385d8811f023c13c87ea935b125c29483130959023e36287e3092e023c25685270a3e1fbc4d2c5ff0fcd1c5620384ab814a0902047c7bb02f61efc0b9817902de1dd4398807d009e1ccc25587cb086210dc3e78313061e116c02686290c1a182c001808f01760902255c7bb06221f3c4d684ab02f61efc38a86f702de1f8c24b89a50f8626c411e87ef05621f1c11485ca936317644d7c29b0479269621a80690eee090411e80b10536037412789a500d601a42fc82b105cd26b621684290f960c443e749ab8aca13524d4c497134f147c256460f8e22183a315c62b00cd26962ec87ee934725d41ab43998a1e141c1cc837a815302a420349a18c5201324cfc3110959267638185ce927b24f425648fd8c1a23f24cdc33508251bd637a85ca8bd30b142f446938e1e1a4a4ccc30107460caa4cbc167048126561d483a70979264e0d084d8932316440d084d6931f0d0c26a498d89ce135a4c5c9090b9d255e4ab801893131c944b0c7050b9d1a3e377868e927324e42e7495784ea1cda496c1a304a1241e38187358c3624b2354c6250d52104a00cc01904d21cda397c9350e25198621785d280331cec3b389070ba2255c39a80bf0e621cbc00f801b0032262439f824f04a2063c4c587630e6e08740da86610c361a843628977008603b405b896092ef13bc2748976931717444ab8735017e1cc4397801909e2010c07780ed024604f40ac498984be1cda483c9570e6a174c21789070e9d261e2348985858e179a4c1c335130311a44ae897f9252104a356c7070d5925f639086a8920f255c39a89070ede17e43b585d3086a25f2483c9570e6a02fc4bf85d3086a1d2c4a0890712b925fe16082c7049e1cfa4bec4590e9525ee49286c292ef25dc3ad4979829e03ba4bbc9690ead18fe24e83b7866a131a1dac3b5076d186603386190c7d25d636687210d1125ce2bf85e292e3153c02d46638c46198a4b7c9350d8525b60a5820f05cd25ae49e892292d3008400f893092cf0c8c25e45558aa615524b2c56f12c71254263496192821d2a4afc4950ade13224aec4690bcd256e1a284d492b3083c03d495784e61cda483c9070e3d0ede1db85e292ab1c5c36245558aaa016a382c61d0e090f0e2f383c30bc9254e297892092a324dc2f343c188260f042f1494f8ae6178a4a6c62512971c7c2f3494985620a524a3c55900b5251638b8714928710a42e9494180420074203493f8c361b3a353c4650bcd188631086a6927b101c364c6c90dde1a92336c6a70d7e19b249dc7170d4124e62f289378e0224d6390871e926724943804931892a12c2497c32306e51a463108690925b1a84203492b8676104c1e184c692531ab438387248d0b1bfc34249278676104a492c7210d99248e18884b092431254257491f898212fc1d5855100b5247626084bf07560c9a487c3d3121d246e2d183d300f524660e8851a922f125c28f8506922b161428d4913892e149c28249118e261b5e39086d6921f084c03d490d892e143a485c1cb0531242636287170e05066e06580c903351b4e37786d28c3f187c36449078c4a1a7a482c189098523e6001817d11f1240e15a88f49203145c28d81f9074a016a31bc16f02d918ae31b8611809a184431548ff8ace132247ec60b000523ee00188f9809a182c387862891ef1aa431287010b9d23d62a5854900b523ce16685e491e30aa42ec419b8332066c477c00300ce183c388863691db18dc03348eb8c3a1c62474c3010a29239e131827510292396131826d105d) (q (ReplayFast.packedGroup 6 0x15f45474ab782f612ca55ac58509a92ace351830b080d2ac622d84570c212abe1f185690b612ab63ee879d0c552aae27888dc9553064c0c888ee954f035412746838d0619f2552c21d0b6d2a8e46883e311012a7627084eb153a0f8c4644aa19252178a54fc49d143d2a7627084ef10fd2a6e24e85770cd62a6639185e2952f0f4c1a64a9589c21352549c21d0c352a4605a840c951f12bc47685290c210b3e16882cf0c550866114868683d305e414f8219037a07a207ec0fd11f51f5e1f1835881030214040849280f71f5c007800b001a01ea527c2230cd507a629581e88ebb1d74343c66b0e450ee601883b9062e000c3434a4d84ea09b4409497192e227be2328469113925c6455846311711ece22888b48f5f07444b8427987c20f74315426784ce205413c87f884cf099c13287f48f57215c29388528f4f114445c47a3864a130a3cfc20d042205b23cdc1a109b91e5e0e885410a2d1e4e1e483508f1f0f441a7460b893a182a3c6c45111611da63b48789858a179a3bbc7770f0b235c29388c48f031d7442c89cf10ad1df62b385048eef235c3b088c48ee328cc29384ac8edb0a8c4d84769930a21223b2c6b30ce61d8624b84ac8e931d244688527117d1d7616685e6891b0f542d6802780ea123a012c027004a0902244c48d00ee12223acc07300de123a3aac5bf0b8214523a8c14901b9010e04380428e9b1d3440a82610fe91d36139825f0ff11d26290852f11791d1622888ac8e2f004438b474180ae044a39ec039006e137239cc4950cd51cce28a81f10ac51c8626186fb82d21bea38bc0b10e23090411f81f503151c3e218870789d2174a37fc4310dfb13bc2e941f18a2a07c428d46fb83da062237cc1791241005e3b280168def1d4437d46f58e9a1be2377c7410ded1b8e3b686f48d7f1da437746b58ee21b8a359c7610d7d1ac63a486b48cf71cf435946798eba1ac2339c7590cf519c639c86788cdf1d14339407b8eaa19c2019c7330cdd008e01180328087008c02140418046010200dc07f0056006a007c00f00f50036006807a8017002c03d40178f4e005a37dc793002d1be63c780168def1e1400b46f58f5e005a377c7ab002d1b8e3d980168d7f1e8c00b46b58f1a005a359c781002d1ac63cf80168cf71e6c00b46798efa005a339c789002d19c63cb80168cdf1ddc00b407180e2005a037c06f002d00e601c8016806f00dc00b40338066005a039c073002d00d601a8016809b19cc02640038ce6000a32dc6730cb5019e35a80668c5f1b8c31746178dc6185a30ac6e30c2918ce37f86328c271bfc309464d8dfe1932322c7110c89192638786488c7b1c1c31e42fd8e0e0bf2335c7170ded19a638b86b28ccf1c5c33746578e421bd20b2c67902c904de33c8136812f19e404b46558cf219c2320c6bf0d6107a637781e88b971bf42e5463d8df2172a31dc6fb0b950bf633d82fc846719ac11946338cd208ca0f4c66703d1059632b8164826f195409b40978c82025a033c63d00cd18be31d8066809b18cc026462d8c5a013230bc62f0099000e30b80028c2b185400146138c26000a0cdc02d0335279601c8a4e9237159c31f43e580722932172c4e305c90cfe01c891a82ff007c0bf40cd805a0332067c02d019d0676017819c867b00c419e431780620cfa18ac021062d00fe01083148037006c01f40ab810a0f9200ec01d01550fbe27789e487db10bc4f74351811a0fb21a7c03906a10d3601c834c865300e41a7402980520ca2021c03300850fae04683ee843f02341f540bb804a02ea05ec0250179022e045821e808300cc020415b8112056a487c039121d037601a80dc81bf00d406f41ab806e06aa0d3c037034d038601a80e0864f00a4193418d804e06320acc08902b106a601b81a8865700a4195418b804e062a0c4c027031129ce0128a7294630e8c518499980522662546c059057d2a2e38f85e495130e242cc8514950f0e241eb46dd8dde1b7236cc7170db12a162a28515074612f20a2c1450529150629f854100b52a0e0e482928c6b18d40334a8183e20752318c04d0d6a18c253fc471082529f64b086ea94f714842ec4a7988a2223253bc68f06b1183e30780028cff1c4433f4a758a3e224a539c09b023e02f2538c16b052529be38f85b294db24a40624a6b8e5e1762534c46514cf15dc2f14a6583a20a4a531c5211125298623e85f694bf24cc2e749f38b621b364f986cc94bb16cc2ec89450dd1296e19084bc92e30a6414981211201189e03386350c4d15762a185168aa315444b8455b8ab601642ae46838e1e1a0a368c7070da2132252cc229059a0a1a52bc1a304a9295602b80550abd0b961a184d885c70b9403a82e294a70cd4528c5cf13ae106a512ca250da12756149829705aa2752527c34d078e0f4c2e34a4d85aa243a525c46709260ecc2094a4980ae016415d4a4781aa29240778363148d29260918159027a093a523c427049e09442f9896c948b052c1734a4387c6159c29085b09483090411e8127017528fe151886c923b247401484c08def1bdc2e54959806e256251ec2230442212251dc3111473172c256861f0df528de3d5807a946b112c184838e9467125424b88c68c6b1c3c31a4a3186020e3a4eec5cb13ba104a517c067019a18ec371864e945b0b5c12a4a2b843a16e2497c431125d) (ReplayFast.packedGroup 6 0x1cf22a8c0050aa115060028540948300145204555800a155248fc005123d2416002890480b7001402d4901800a240247ac00511e9240e00289029753159c54f4ba788e2178a5d2c3a307192e8e0908112974326242f34b9f83da074a5cec59709b92e6e002803311ea0ae42a585431733062c11e46f988f20b2c2f5417786260c3c0bb417392421be40b94b9782f205ce0b988fa972b166c5ae4b93866a2e462318412971f036c12a4b8d826a005a5c5c6ad159d2db60d4821116d92e262bb85e4970f11c420b4b8582a618aa5c1c4710bcd04be2318416825b116c4d040258b3a12042fb4009825a04bc2f340078b7e17da002c007001200143388007000a002401282690cf52e0610781a896ff159c5bec21d05522972549c7090dda2a4a116c22d0cd52dee392898696f308745bbc3e30b6d2dd616c8292812f029c04b4b738b0e18225b8c1cf05312dbe1df84c696db082428b4b6b839e0b6414c4b698ad217925b3c13b01c12d562748b5496cb069c26e4b638af618d24ebc9d708310ef61de8b6185ee0dea49fc567093a24fa501c47714052d7e15185d8840b08140f2862a96bb073c28b4b5b817e053c0744b598932126c47e4b5596aa005a5abc499093623ea5aac1350cf12d4e07880ed027605625a8c53d0a292d3e1b78b0506e52d36274834c96970c4c18788fa9693127450e4b47827e05625a2c4690ed127060be89c09687151c2a2805a968302dc11f4a1b8832286c2654b3f92ea0d6259ec307078e0d3a477c339067623ba59dc2b70572016a59cc29503de0a620afc20102be070a540c295052e082c5404b37892e15a42568b2993a623e64aa86e88a6f125c5948a0685d717a438f89d285570944126809905aa0372124c397007d05de0bb88f88407063c50a41ff855614dc2ec41ad8936089433541358a5e12542b781ad0bca04d426386cf13be251437585d905d616ca09ac56f035a17940ff82c10bc6125429782030dd61ba436389df128a2484256896912be17640c7839b0236078c09a863d049209343e04135806204d2101c56f035a178c29784910b6106b62b784950a5e1c9439187270d8e277c4a286ed124212b44b4895f035a176459081e302ba0e6c08d86310cb223c40bf41358c2204d20ffc56f0a5e080c0ff895f166b1b342d94b33890a16842fb4135877e04d447648ff893a23fa598c4b709720eb2597c00d001e00d2239c4730bc5280e2b9833314051c7639286ad082d195632a871c940f05ec503466d8cda101a596c5e3139e15bc4634b2b935225bc4e74b298c3e18ea590c085010616da4a3c557128d2866018802d0831272e24e866a8c9b0c4c2988ab681eb2c8407a845908a220d41f98838854313942e942798baa18120d6c95f0a5e06b449040f59642211c4228b2b0bfe210407a846508d22ca207ac813043a0b143de877f0bce1c9439187270e561ab433386ed0c4609cc3fb825f105e03d41a983e30086186c2db851d0aca15d42b48573107e145c0db8279029e054c1778b090c720a1441b864d0462033420b427993960bc207ac2c5043a179c395862304e61fdc39386ed0e46199c39289df0d8e1ef43bf873b10662c2c3eb883d107615bc2508a19092a2ae44af89d30b6e06bc299893105ea03d40a982f10542268447e82310c7903d61ee819304f22aa415080f504620a1a595cb21149a210a594c83707f220e2593c5330b651286250819109912be657c8516964b13ac3024b2388b2226a590c739163f09a44164b1d866a0d5a58dc33508262c66570835687c30f841ce85b08947128c30943318662104a3ebc4370df91ce639c82690fae2c5e22c881a8faf09a439c84510fad2c561f18818962712fc26184ef064d2c461f883f312e12c1e356841c95ff021413c4ae192fa1a2256cc4e10ba51ce6134873910362b64232846915d2207a56ccad9089a207a56cc2c50bce09ac111829d0e46199c14282870e4a1dec39b8ad915d12b7e07680ef0246056256cc6ad0446104c56c84170c7a0bec09881630c1e192c12b80cc8e7309a4570826915fe20ac16285ff104e088c2f387250e461ca435686bd04d61fd421a8739008620641f18b0715bd1ce621a8b0b0dfa208c39c882092b713a44ad4b0f912a2c3622688b2961710dc3834b0981aa10bc0774b07882e124c05f897882a3124c22781510c552c161e3821e9607010c0784b018a7612f257fca4d15fb09a44144afb8df6146257cc6fb097d2bde26f854d097d2bd6469849711812bce1f181198232124a1efc3df0a4616c2547c57b151d2bc60d284dc95df067c1264aed832a232a3ebc3f3103d00ae018802b0fae1e2a547c17b151d2bae2a185dc95d30fe440e4a798a86130a0d8c1b109991dce3df800b001e003433d437d88b229e207fc37d0d2e01343b98002812704c404980fe95cf00343384ae5801a1afa571c667050d2b862348adf87e22072048c091082d2b762bb88ca87b70f6c2494adb88d20fc44534ad98126105a56bc6d30c750f0623b83c095ab11dc4bf897295a721042b7883c95a320fc2b48840959f11a420b4acd82d6074a565c2c310bd2b261888406958f2ac44764ac587f2229a1f6c7c30f6e0fb43e944b3862212ca561c8bf0ad222f2560c49711452afe0e38516957b003c00580369577137c25f4ab98a620f842d84a8f892e))) (q (q (ReplayFast.packedGroup 6 0xd34019816709b1021e5c287e70fd61474207806d0b9e1c2437685b10aca1354183834c80f700f403e87db097a14745c28c050fce1f8c027c3e30ace27cc48d403d80fa1f6c3df87d313b61fac27584e10fce1eec3ef8335009e01ec2618185010e104c19a83e300d601a403686af0d1e0d6401e87b713f62fe41f6408780d601a40368bfa80f71f9c1f1851d180a1f8c48d89df0119013e4ed87eb0f7e1f4c03e87db09d61f9c3dd84e10fbe306c3f9805100a6013c2618c050bf21582027c07d0fb613ac3f387bb09c21f7c19a8051096e1bec0c48167009e24944be891b08321f8c05f85170aca13340ca82510f85013e03e87db09c21f7c19a84eb0fce1eec036806b00d212dc028818900221bec1f18089010e013c3448359007a1edc0d886d50c82104c20c8463017e01ec1f980bd01d106c619a83e30d120d64373891b0fc6145c2b281b10b6d306e19a83e308d215bc605c6a90dce2a925fdc46317f5301603e87db0a862ff2600c2d704992fde494895c97b303541284b8580fa1f6c2a68bfc93b315c4563494b94822fa40088bcc91d70d5c248899a8eeb0a942ec408d8dd628aa03ec06b00d201b447587b7011a306c046807d12961fca1a2c6ed14550236034806b00da1fac046808f84da1dca046c07d0fe62e143e187eb17fa173c380897d0e0624ec4aa85fb0fce23ac3db806b00d2014403683450bb60ac43ba8241014a02dc3e7840706160c4422687cb00f60fe43e9808d17b2093c128808f0be22b3428b408d811a021c05f80e713b210623bac34517fa01f43f98b850f8623ac3db87eb0b9e1c044be870312aa17ec253808d0112021c035806900da014c11d80e901e202fc06a87d3025e106403d832d07e62fe41ff843902ce0cac1b6877509e50d165fe807d0fe62e143e188eb0f6e1fac2e7870112fa1c0c49d89550bf6129c035806900a201b4029823f0bba08f45a080a50a3a157c0b787cf1592248422687cb0fbe01ec2cb8bf90346094426e80bf06892fae0b4818a970b098c3f546278562177200dc627003528a60e8851693ab0fdc1f880e093a301ac034806d145126ce00881671481252e3e7845913a1057624d815d095d1dd603e87f30eea1f9c046808709ba165c3f1808f129626a21a2c32d068a10643e949a58a3e16ca4c6c49717d51dd62c6898c8e6327842f5407d981601f447587b6855711345fd407d855630442b285df134a1f7c60e87e70ad21f8c5fb87cf1366177c60082ab182226943ef8c1d0fce15a43f187bb08d2129c035806916161f2c602807d082e02fc12782e70562275203ec2ab0aca30444d287df183a1f9c1f185df0ad21f8c5fb87cf0f7608742ba857308d21dd403e87310d5e1ab437686b90c36124c22d84570a662e12602c06b00d201b46024bf793f603d45fb87c6983b17fc3f784590f9e26d621a82a0934b304415589a50fde26d4035806900da306e4fd8c198ee609a43dd4c17859625721edc46d07b530562378c138596179a608c9db0fd5302624a84c885570aac60082c118121c943568c0b159e303e05f824e981301ac034806d136e1f4c1fc8c08981b06340b64c0b8f7e1f4a604c07b142f11942f142ab85561f7c24a87bf0fa611a42f587250d5a277c264818f0fa6300456780bf04a11efe035806900da0fe41f883ed80f611343e742ab8f76300425380510bca1c9439187270e0a251437685cf0fd60fb43f78a1711e2274c2ec84590f7e1f9c14d82a30f9e0a8411e823f0f8e27ec214818b02ce0aaa50bc52f0fce139450b49d580a2013c11e818b02ce074412889d5017e0fe456787d2980f149c24b89b1095e0a6c0b7823c9807059c0c543ed8bca1c9438285cf0fd61c9c376806b00d201b41f687c718060ac4602c2690ee5300e2ee85ff0a3a274c3f343ed980201a403585df04f60b9c2f287250d5a091412780bf04e62b3c1f64c018f86097c3dd4bff8a662682512c2c7092a065451284c8934b15bc4d24a8b8ad22a2c4e94bfd80d201ac03687ef1453114403d845914512fee03d8bf988020ffc0194b7b8d5a2dea5fbc06d00a60fcc1fb83f5071a246401941338bce04cc20b4bad842e2eb25fac2e902d60a625f9c0c308f2105a1e0c97d126a0f025f8c1d30a352fbe2f385e313422fb616482cb16c52fae28f89c697d3090404c8a4097cf173c48484b094bf297c48d4be582220a5a5f1c93b13392f8629384ae8d371a6c0554bdf88d218725eec3e3062216c447c84ac97b71a1c5c14bd98112021c077494f926a253a119c61504652f5e354870097ab0a8c4244bd385620a4a5e8c51f0a092f3e4248875144e21b25e6c2511702093a5e5c01301752f260e885189783090411e812717812f1e11e8bc5855a0abc02d4bc3848208f425f84c1024e0eac5e0c1f900b52efe28f899e977b10041ff86ee97771f0c006800b001e1bba5dcc4d709aa0d040d18038845b08b41158612976f02843a84bb5849a09440a380dc967b0dcc59e836e9767159c41f4bb19026097c4174baf848202745204bad843618aa5d5c2f508252cee035806900da0fcc209846300f500160028b3a965f00145974947800a251a5a1c00516852af60028abc8f2f00143cb47af800a1eba038c00500e11d66002875880df00140374035800a00d2039c00500e500de00280368073001401c473d800a) (ReplayFast.packedGroup 6 0x15dc55e4c7d905a09a44234c7b91b6238c45488d51186147c256896f137528ce51988bd093a22ea63cc459112d31de5e485a507ad31d61fc84b918ca00541938c6107462f2422585a50522133c0b64c7388d2229a638c6c30c3e24d438485cf11a62da44704c6f98ca181a636c8d1117e2364635c49717cd31a644f88a51352228a632c079002a0b5c2408c650c1231a427784b909c206ac1f9816d064e0a441d1844a98d30fcc00a8481133217c462e4c6788b2222a632cc6306fe2ff2631c44b051a1772630c4b9002a0c9c1d183a708960f5c148832909a205b262fc7030b9e216c12d880c98bb0fcc1958029074e0d7c1eb4c5b856a016a5c6cb8d0ce5150628b853f0a82270659d89c098b3051c0a0829898af083c1744c558a3e125c51c4c4f89da259a555c00d189d1f2e24e87ca86e314744628999065614541d388d706e2147c55540fd8b2e17da07bc0f701f931464cc836c884b281c28f8b2881b3069412a80d9084a1e6a32ac655050d2e3e16e82df001d03665c7825501b230d46288034971f0b7c5c74c538d0a18b2628c34909b9313e005800f0d6931362cd85990fa5312e06d82df14ae0fec1fe806e98930e2c5494a5d843a2972623c7d305ba1eec2fb4c458b3a17da621ca410176310602a818a987f0f1c1a64c3d8116279261dc185048130e60d28c3785ba093261ac5a10b461f4a619c04301dd30c6021843901d930be16b85f696c715f45b14a9f8aee2a7a4ebc9d70b9d30b6059823e9857146c0f881b098530ffc200867895070acc5414c2783de075a612c5770c3a182a54bc4d7152e1362205c40b0485308e020836a839b07340064c2183020adc1214c1f82d6075c03c879f183b137426b84e30699306613688368f47306415b82b90f45306660c89470bb9306e14b81430229306605c82429823138c0434c0589860c945fec5dd17f70ad4159805a8f47016c4a387a297f30e942b14be183460ba25e8c4971362149c4884bc787e22f0613a881c926f24dc504403380662f025e2c033178d2f0e0198bc2800b00cc00249478066251a5a1c03316851e5e01987968f5f00cc3d7400d80660032005c0330015003e019800e948f00cc5234551806615421f2c03307c9150601985408aab00cc2aa433f80660cfa48fc033123d01060198040921f00cc487405b8066016a480c033120123d601988f4920700cc4814bbf916e2e0c4714bb3806601ac005800f001a00e426d4b9f824a2d025cbc49717c12b96019800f15c928de0198481090628da5c2c2c711b92cee0198bc4966f00cc274836d06d210dc0204b2f806623d428b4b2780660ad4159828d00b60e142254ae78066003c5734b1b806600142a68a5a8f7f00cc12884d90f7e135a0a2c14b02892c6610881a695af2c6420c4acd845a18b255ec5eb13c23022398c56f0e62257a556c2c70bd52aa6019800b001e2e6a549c5190a2a08340e94a7d84362c9a337c033001a002c007866e9447082c0e94a0f8da61c9c2b789b693f711a450249f5879a0c141c64387802a0e1c0ea40d981b209524f9c01301b9276e2d185f68fbf05043ef49d189c6135a4e0c109052d26f62bb883e931f210c131882e833306540cc817e92b303d4418492f834a135a2f6c66b0e4617b2477c78910611fce4188229105d1fbe434817b102d1fae12b87e784d220523f1c14705c11f7e04f81128fb70c4450747d38066002c59747cf88b222421e2c841176620f21d0c3c50742087a3e5cad713d91f1e19a831107c62c644cd47c380660034007800b0dc51efe0a3890e8f770844035c03300d51ede28f8b368e7308d439c477189fa1dc239ac52b1381169e019811f00b516962d280790b4d08b62e4822c8cef177c07a401f803e2e5a0bbc01f02ed10ae01888ee87db00bc55443b98eb62ab218ec49717a10be617c83b885ef12744de42ab892e2efa124c2f7049106c61048acc811f05a45cf408d80660034005800f0cf1021e4c7807d8066002c007800d0e7901b6019895880d7003455e406991c62b3c454403380da01ac03480331831014e39a8a98807b119c2094033982201f43ed80330f9624bc3e787d7007a01460088185148100f6035806900da0aaa019cbfd006619dc01985ff0fd62e1401e835300a6173c3808935010e177415887c7058a25740284087806617fc3f5806b00d201b404740518fa60c0c1f88326806701f43ed808d010e01441a986070362138425f83f100650b3e2348b1a83631f7c3f383e3007a0c2c04681b10fa60cd41ab868912fa2cea0d8c3f1011b00f41a980530119021e4e887ef0bf23042028c7e7007a01f43ed851d180a12d43f180510fd6021c215807d0fb600f418e835300da1f4c1a683e314be173c3ef870909aa1bb451140878fd630143f1807d0fb600f425a851d007a014c1a9832705fe0f8c2e787090dda16c42b2856709aa1f7a028c053007a0d4c0468c0500a2014c2b085f90fc614743f383e307e2021c3e9408d86060c9a03dc45f059d00f601e807d0fb612f428e8b850fce01ec3f585cf15261eea044ca7d0b6101ee01e807b0fa61eec13986610f6d01ee01e807d0fb6014402984bd0a3a2e1460287e70fc615841f1807b0bf2021e04487e680f701f43ed803d097a2e143f383e300f61f7c1a9808681131fcc2b489f5137500ce03683f707ea)) (q (ReplayFast.packedGroup 6 0x9441744cfb99be1f0a67cc2d705b233742008ccb177633de1318ae499eb1164679c89314f62252678c45911bd2f3e4358bcf102d33be2d5807c95a32b444234ced87460c041934ceb90d615bc4374ce991c2234c44288a711962e2419a89e105ed339e46b852111b933961ff8ce3880233863718cdf88b21bd266ec077146232f2571cae30e05336e22c883499b303d443a4cc78152331c1ff8401194601bc1704cd780f20b82663c0a907fe1004638c03716ab00d4128474187e61d02557ca31060201ca3f7c7ef106126f643e88bd155e22fa484c9bd10790d7e1af82ff85fe0d323b2c8d50aee23323a0c74113321d9463185f301520ffc1fc84010eb11d96663874101521d944848c7116a93356005801699a71c8c2f34b8d880230a43718b8d0d69334601a8bcc96ab10041ff80290dc61ad45aa867298e302a43a08cc7121213c41ff802892131d94160830b121210041ff86b30ce6005c63889a892130c2c20083ff00521b8c35f86b30ce6139c2e789090ee11d964cc8cbd06160b5c6658bbb001e002c3e180290d6619cc29387650d86187c49287090b9e2b9427884e9002e2b9c0468ccf832a23fa666c26d1987095c42d4741933232f40548cc705ce266465e8ccb0e82330a665c3ff080201ca3a0c00f00161d041954cc988b2238a663c0a9194532ce04d8cb2997f31e446f4cbb813e037465980f099470ffc2008070934f230c46a89a711b51d263a485d899032f9c5d84c5f80ae016415e4c5d86be0bfc01440a987e602a212dc85904b6202a23dc71b16bd04d63a48c5f118502a623d8015015204d425c863712de0034087814b089628c41c281d1064e145c27184ed0b5925be1078777839605b231bc2d905b6003209ac0a908f60054160830b06562664014805917920d7c09a814b001a01b40e582d905a625bc31b84f118ba118451987771762179c39286c7095a1d2462fc8d50a3e236a31bc14b001a0b640e5806d0c6d31763138c0c8c6f0b045e48637198d25be0e5846109ce13a40b6816f12de179c39287050b9e236446088290f6e234a4b7c8c511ae31ac470413597920b04631844b021e0a44006806d04260b64169816d0f3605bc4b784f10eee28cc5d884b1026a1b0c46a8ca311992ec641088bb117a214c5c48a2793c2289a09ac4b10d8624d409a8bb1104504d609a8b8911a12ec664088c88eef20b447188cf11ae237442f8777032a1b0c49288fe815311ec65f836706ca0c2c62e84b909c60c8427784ed197628c40548606838f179c2f28b470ade3192054ccc5001a04f40a38cb7035605b40e3805b0c1217740028127176203ac62f893b149a225c054880c998b084c105851698bb11ec00a832b133232f402b80110226112c66283f9091d25be519896f17ce31724b7c96f11c1331e519846118ba12c4361861f126a1c242f385cf11c1317662e88c4998b00440898cc38be6112a660c81504e61fe265fc01500520c9c25c83a3197732ec65ec14b0286112a65dc00d00da32e6105816c996f0b7c16e800c996b01dc03c82e69967047c0894caf907a20dc4238841141e327a651c93517111a8645588cf0d42222223dc3f308f5290e48d86cd1485327e41e8837107e246c419447b88f601e403b8015193e12e4651837f07122c4c193836506ce13b46574907920e173a657c0110c12177400282e1184e05b41258caf196303b40778123017932be526880d04d6210a656c49d099132ae60c88a69953224c24e8890994f225442080a91015328e23d807900ee328c1734ca5912630944484ca3993e12e423d8077002a004464b811300ae047c09085dd1626090c6508a4d11bd32865268c78993f11ec03c8077002a0044195899900ae044c64b82e6993b11644474c978902112a23dc3f308f5322e45e889f117621f4630c33505ed25be46988c11196237c5c4896f0ee131765198c9712a22f9c56ecadd11a5254645e8577117511ee23d801512a213c4275802892a311ec00a82c118ba13b425c84df064e0e8c5e48c8b18c2118430186270bba0a2c0b6818f1936254464a8a4d184a234a64dca4d11c1326659188e298c311ec62e84ed07f216fc6304c958b9e232a645c4ed0902164c1fc8c6098bb11ec00a830b0656266401480591792139c64a8c5d19160634648c6270c05322e645846114660b04145816d031e180c3138c9112a2173c4698c2511953246648884698bb005423d89990b7e317264bc5e50e4a1b1c38284b10b9e23023e7c7cf11993256240859318b9324e5f388c49923238441688c502f62f9a645c5dd0c0511ee1f9847a98f7221c64588da98eb238c23488a898df11a444f4c6588d222825a3c8dd08d2229223dcc6f18ca005400882c118f613bc25c84e1064e31d402180570746118423d8bc90c0a189c2ee8b47017a0a2c2e880f102da063c6438c8d175215bc2f5872513be182c2668881191f0cd44514ba9975222aa646c82304e6201a645c8e3115223544668c89941e246a643c8a51693237446488d118fe15dc5a44c8391ba232461288d098ff232419a88829753222446e88d71752233a63dcc6f18ca0054160830b065626640148059074e2f241af84e918ee118423d8a3304f231ec31385dd031a0a2c0b6818f18fa31fc6418c85917a309445d4c838e62208c640c7b7118d31fe46488d1117e) (ReplayFast.packedGroup 6 0x35040898cf711d62384674c3f919d123ae09c8d41022633dc18588eb1a870fe42e78701126a25f468f8d4310c221ac4328d4588d2266a6a1c2c51a121e22475c8cf11120fe42e7870112fa1c2434788ab066a23aa6a0cd410226137c09c86069a83044c09c8cf709f21d541f98cec9a7f15dc4f44d3d954e252a499c57712660eda647cd1111a91d062f38c8f0e8134ee03587d304a5323e2bb8d168f031e04647886c9a7321bc39c88409a6f21b439c883e813f027c01a4d358d221bc2565cacb10e933a643882c519d134ce47088d7119e173c24e87090da61a82698c87308b2218a655c149195534be63988e0995705042254c8f939e21ba60fc46910c92d56676832716aa145428c8d1b00ae004469180770b592a26131885e86bf231c4408aa3191e0d5a09cc113027217ec2ee80a907f2100460f8a891746325423084810bde0d7c39e8cab09f134b645080c5100d32ae1908005149a21c446988291196210c12f849d0446216c33586ab1a5a02fc20b8caa9a5b0954035847b006d32562fb8c9508952a2608984b9015200945448515088a17da544c40104761eec0068ae7049a2a2260fc113027217ec0548483183e03f427c85dd06420014695ca4d1a2720a466ec269108532862db81e10b6132063ff82731035268e4d184cc827304e451e8608983f120c03a807709720fcc1fc84010bee01bc2d484e3099e0c9c0b68059183d28f62418a3c98db212c42c885510ae297c4274b1d9096213c1f18b1c82730fcc09c4b1d90962c7442a4a8984be2ef209cc1130152100409c802504ce167c529caed1945099e0068cfa82730fe420082670272182223dc19f04a904e625c84ed09be0c9c24084610272317c23d8d1314a621c446988851196229c42d8335093a08a44ee4a538b9e1c044be84590beb2244445899b10ed11ee006823d033e095405f8ca111be23344548a53110d099e003860884771e7c651413989023374371411388f6181c1f9811318ba2a22089cc8108020fcc1958029022601bc23d860700ea01640eb807706ce0d942ee899901520c2c241844b0bee292409c81410b52133c52b816d02de08ec63680f104ce17d2694c5b3043a20822fac8711182234c42d84970a3e17d2089c47b0c0e0fcc4cc84010656015c089844b18ba11ec24085ef0e7a13ca693c22910b53496114866a8e7b01f43cd873c951311ec0548a8909e5348e08981cd07aa112a68dc515041a1462659c0750b592a2607e8a89090617bc5ce8517041201f264ac3cf14613206304847b990211ea141c6670505324e163884899030fcc4cc875495db073428b410d8282043412a816b00dd2b8e0d88254947b02a400347f39966090a382ca3d0fe511ee054830b08f60fcc1fc8401065600a44cc805700b20e542738a330c06177414d8ae3089611845768d23031e09343b487250e0a32542e78829032a216a576c7f10f62231443a88e1119e20b444d88ab0b9e324c38187010cd6116c4be82311a36007a571c0f302261f7c03a806f03ae093c57181ab1a4605b40b78c8110522bb442d4c81946632045f38d189a47348c46988cb114e11a46124d238b9e1c2438086d3126a347c3058d2184ea208a68fc8a30e82257268ec24f049a00d40cf87d2859b0b344264d1b8672104a571c87511c2217c2e7822905862b8a5b3c0f10e2e2d9c0764d19858a21a268bc2c510d5345616288728e830b14436447b81520c2c1f98007005217ec273874119462bbc23d8d128e83120424187409a27237c132c82b04ca217223dcd1108f63272688c459112511ee29387710c3e1c2423d85cf10e1343e68685e513c2343a686cd0d0ade15a44634d0f8bca1c9c37685b71192220c452863f11a13436464857711a132065198c811925342e23488a295832b0444f4d0997123192543c4810b3a2a1a683ccc50392340628b8519071216b25bfc52116fd33fe1f182ce99f326dc4324cf789da181a66ec07119b9327e64f8840998f235444388a9119a246c46d493f845224fa4f3c3f30655262e278860492732174474c25f10551d063e18a37001e003400586b30ce6149c4c587608beb08a451c40a987e623a405482c10bea24e4200874109de0c6467c47419272052c3a088e9198a17d405482c119da14541ea800f13ce33fa49cc5f50e8223a466284b9198e02a416083ff0802340463180730d6a0e146768b1309c613b4572808d002e15bc49c45f58e8233dc2fa84450a2933de66382db05ae1d044748cc5097202a41ff84011a0201cc3778385162633da681cb3b048523a61f98cc70e8202a41608999197a100468088e90a2a17d41ea800f08c200a40398d031a0b13c427485ac91d3084c47480709a03112c148851899ff002c67c4131826218aa4f3c4eb13cd3376005800f19bd318e200806e96ab33b4193805915251d06054874119ba331c6518b550bba0acc15a805b07460c8418d8c6308c217cc6804cf98d6a118467f4b5581521d046638ca319ba33e427584e1080234145aa82e8970327845c44b5597020ffc5aa4d0588020b5c6658bbb001e1f0c0468ae70d66005c59acccf043a159c2908b3499f302a467c8cc69a071afc5d086b499ff179c4c486be99f333e467f4d0187f210040398d0109be33ba680c6b50dee1acc3588a9f0cf133fe66e840107fe328c01b803519fb)))) (q (q (ReplayFast.packedGroup 6 0x5ec40d46f78bce18844e78b248cf7266c4514621930a215a2d3c89f117e23145078c8a8973231c46b8881114623446868a0f076d0a3e1478518874f34342f14365858e215a1afc10f0531044e4e7856914dd02a61e883d509b9014e029811301520fcc200835f13320d945e48d1b0cf600dc2d3436586be0fcc195805902262d54014818d09e20d9c1b2805713322e1420083f901520c2c25c86210dee32ac1278cb1074d1bde05e815901e2037412783a78d220e9c12cc83f104a096442b43a784ce343464686f7031e05b46ad81b70bc61c9439186a30db20e9a37bcd5b18491a46416884704b2217a310c4010cf600dc03885a780e601bc338824d04b22eea25ccb5507e60d7c01484f106ce0d94195805900ae2e14029811301520c2c3ef85f914660fcc20080bd026a0afc3c0815905260a5425680f1036e111c36186cb0bee1b5c3108565191e0e9e48b8ca686bf0fcc5aa8b8508020fe402980a9061613ac2778ced06be2f2428a80370d6200d461486f7002e19c42b28255066a2ef41f1819513450d7e5aa83f309722c4c1d3805707f22e14277832919da13ac2008053022602a418585a70bf21744488835f1102231c45188d715460b3a1afccaf017a010c348810f1956112c658824f08c232946438c8d139e0d7c392469182b22c0c06e824f194a3434646849d06be1c945c485e3164a118463b8777031e23fc36a86d30d222c74110863a92230fe420086b118521bdc00b8cff0d69169e5aa83f309722c4c1d3805900ae0fe45c284ef065233b42758053022602a41858bb112ea0fe41f98c9918f6353c68687cf13f62f3c2d3810f052a112c14c829b08c206dc4888c8693f722044fd88d08b4f31b414d83f307f231ec3e78c991a1a2f3c2d38461088e321c14c81b71221169e63b85a70eee0d7c0c78719184a29ec5a34c6d852a29c42238c770eed25d61f984ef09d60fe418582bf05260a5453881b7088e30042fb856512ea323c66d84eb179e0aa44888c5d904e30ae12f8858922314844888a7a92eb04e44ba8cc6979f32a424e8d46976310041fc867b006e1ac401a8c290dee005c3598255066a2ef411087ca970b1384274802896ab044c6954b2d80e201cc0378cee964b2e1442c4aaf858e215251ecd491129269e1548a7a81d703ac3a645a7889631dc08785a69267074414c426790a60b1c5d8411387e6044a0e2c8df11c6233445488d5110e173c24e89328227014c05481130802189c18581c50052099c27884e919c22f244d3829b146604d43c084ad0c3e255438d86e90e9220ac46688db11aa279e2b389d2934f0a4c485c16904791f7e08784831929099e029826719211ede13a882a8b4f00340cf877684cf02a402986270802169c51e82668f03327446145a780a6189c30441c580a602a408986270972071427584e109de08f4302862706160fe43c08ce50b4e05b43db87de8b4f0a3c0e58c95192e169a3efc1ab02d61e7c14c84470bed1ede12780bf0fbe233446d88a90f6e221a3efcc6708b2224444a88770f6f0f8c19a8ad68f0310045e48ce0838b12e40298627038a2aec30447778eee00322d3c483001907160298627038a180c51e8053080202a4133cce5000e1204223890b04cd0dc65e480730a2a346c2d641c580a6071427c42b798da216a0e2c4b906422f12089c3a313322cec25c8293052a340c08885a703920714557405380a62c942ee81131492279a089c3f3164a014c08985dd057200141d182b70bfe17444d380a9061600a462e836709d20dc42748ca507f22d5451987df1ab61e0439289df0c7a2f3c114881510ae1edc42c47df9a322ec21b8c24f049a02fc3ef818f1806112c69e824108c212340528c2b1466320c1b88d0d165a1c9435689df0992357e56788a086e300a418588c511360dc449e4d3781ea34dc69c8869102e20c42b484249abb13943024d5b968e11a444f881d0f6e228a592c3f31649009e03c80269ab3233446188db10562174691c56f144934160d2824c96ab346c28a8a930a32100468280771a452c960898053005213c44d3860480a70fcc592811309de138427584b9134e02a41858b1319da015c02c8b550bba0aec1fc8241014a014c6528d5910d621bc5e78a0f10c935666868a090e4a0d7c571c82304be21521afc68d13be0d7c17b860b15c631fc4524ae393be1a3458e8ae3032a0cd440e4ca5905a097c42f4053849e09343ef818f089611845d48d0d00a63292592c113164a269e0898d59134e138427483f3005135662fc81129aaf208c134883c8e2b1c542564ccf84be217212dc25b10812b8e4408ccf1031269e1f9811306162b8c1958029133213c44d38d539aa6355640d82691069354e22c8d51905635361348844934f34c402c8d4102de062c0b485191466269c447889909620a8c38a8cf4934f28cc09a8d471a92116441588d5134e08742b389550dd216ca571cd3115c635326a7cc671151353649c8d4b88b2303e40d825f10992b8e08984b9162602a427584ef19da35041fc80590616303c43b8891112a222c41a833507c6088c3e58ad7112602fc5718518981f0c2c6a38c0f1a93116446d4d4788b22332607c459110e22a419a83e3181e2b5a6a0cc5f047933de15b823c91d724a44cd4139919a22a446d8a11110d044e089813911d6137c30348eb8272) (q (ReplayFast.packedGroup 6 0x25844704bef84160a52576c2230cad27364e6844a939311a443c49c1810a01fc3e8833506b126264c487888c8f33bc323800c937b005462446478b162bb230bc38517910cde03d81e9870a146203dc9c100b500262e0800900f613dc5f78c9b19ce0fcc46988cb0aee178c39289df137a1b1c4148c250322064c43888c106a6225c4d688970aee178c39486bd0e4a1a8c39387e90f521d9c2d7826903d2116c30b862d0c8e2a6c1188613061e0cdc20389c90039339e43888291182232c4698577144a282442d872513be182c0c78d2f17b23376139880c9937002430188290c4e33725f7c0090c0601ec27b805317de2a8c68949c9809a184434e89c898b715fc19d84c6939323b405589c895cf063c126400987e600224cecb3b13392976118842a80130024690427d80a60eb2004ca5d00f609f427b86030a7a014c5f783530b5e09d440d85cf0e021c2c49a86bd001107660058ae680131ee43bd87370bc625cc2c0845708b62a8c00480f503b2205c02d82b50bb92fbe29e8bed870a2e861f483ac95d326745418c5a954700142ee4a898d3202aa4cec295052604244ce4a5d84ea11a457449e98326160460449cb873e12b24cec1c900b523ce018802f099515561c283ac80130134308869d11da02ac00484928a6b07b45f5427d84fa0972189c3130a6a12b213eca4d00f623cc41188bb04fa26744e588cd0aaa2e824e5c75b0f3a1f744aa8945172e1dc44d881790736046c4c48bee926f178c5f685e68aab0b0468b89490212155431343bb87762d82479c57704ea27a41318277102a1fd42e787090da6182c0c78bd908d220723a3c955128a301a390c275104109c641f827110491b7641e8271104519ee340803e8c7f232430588d08c3b09d413b87f480f701ec300c5e111c115e62bc8aea8bc309d4416457983ea150c0c28005070a2a4a296c8d1154616c210ac86f11e6216203dc07b0c0d071636e872680f701ec69b854d042a071429684c3030e06145498aeb070a0012296c52d00f6153410a84ed19d114b603d854d042a13b46a1427d87f231920e2c07b0a9a085407a8a4d10e101ee13e860100f614b466c8d3705a20ffc2618185038914b641688e310ea237446788d719ce0bde2b383be84fb0bdc30088710e72210c2968d3705a20ffc261818504f914b603d82f711be1804438882911b2234c29088cb0ade0efe1518a5c85ef0bdc03d83bf0b9d127e0688034877f0fe43808935126e1e242f081c685ef180403d85cf10d621bc2b78701126a0fe467c42d1896e15140194253893e131a08bcb6d04a6067c680407b8c0234dc03d853b022e326c2618187030a2a4c1c581c588021ad208bc07b0a76180469b81170986061c0c28a930716071413ec4010d7d071669b811700f614ec26181870c020614549838b04ea100433841179a26180403d853b1a6e071408b85ce84a705ac5b641178e0224d408b41c5902e09c4418413181ea21aa08bca090aca1c8428b407b8c0213b403d87f10ede1ec446788e110ea238c46b882d111207141fc8d331156064c2e787030e121c044a286670da625f431f857904a60a8c2ec839f0a5a14041448117026227fa129c8ab031e0b044ff80bf04a5071654488e080f713b403d83f9038901ee30084ed0c3a173c27687090da601ec4118825103215dc31f8ae880f713b46958701126a1c0c333894504fa231c1fc88a1141215ec2be82a30bb20e7c296850100f6179c1448479022e0ee203dc57b0eb61e743ee807a84fb34ac38089350e121b4c381827d07f2228c234867a84fb25142bb82f70c162e242f18031077e0b441fc827d0bb20e7c29689cb0c7e0ce43a387c91a79272e3e8874f00f509f613e89ca9a7b0fb411889ca9a6f12d40294d2b8e121b4c430886b10da15dc31f83f910c934662f385e3164a15bc5574d039a1a1792639c6d311fd180630085c104292f964438aab88b221da1b8c887066a22a210ac0530c060854261862715560ffc5f28aeb056a016c1c2840106e12f960fa8aea955716fc37d85168b8b0b54169800c842b0854303425d84ea209210ac60300a6130c31386fb18e6211c4708be50306059c2ee85c30b7e171415a825d00b6217c1d6837f155608525f2c60300a6130c31386fb031207d45f283ff0d692aae16a82d3155531ce2768d030c3b232c46988850aee0fe4639861d114d340e30186271499085614c8215021e003267fc18903ea1bec1494ae580162b925aec58b16b933be1c485890a29187630e863e8cf7173c380893512fa178c2bb867b110132a614a829704160752653c4c307fe061435f49bd91960bdc46949758e321c6c36386ed12ea26f25bbc88916ee237264ac2c515953246002823c832b207445088a3109e06546564c8b80e216a263dc3e310ed31de40d8195109931b665684cd066a22025e7c495076d24fe467882d11ae217c49f88749763206c449888f084a20d25d1c273101d2d5669b8cd89627206412f884a80a70ffc029426f84de2112581c9d310551f7e09a87df11b529be1ea85aa84df20ac137880e9347116442647df91aa221c44c87df1185261609a87250e461b1c4a289751186261445f497592ea1d8441f4985917a269c41d49758ec22adc41247f397461fca38ac4970e2a26c23a0c7410bc5244628f87df892e15a45ee4777906a) (ReplayFast.packedGroup 6 0xfe406b887311b6221c454884504460cd41df87cb11a90efe5ef831312ca035c41581e516be2e8a06bcbdf05760c4c27783f9077e2c5c5ef81e5062625941fc8cdb147a34dc5af8a870aca167c2f8859d049e34ec06b83ff176a00d40b384c30a3a2df2543c2bb09de17dc54382dd05be2e3c65b800b19bd2d7e15d85d116be167c2f8859d1a6b093c0698d3a96bf0aec27780430bee2a1c16e82df0fa6002c658496587e607944b243599a6a0d624b2c0f51a610c4e1f9831292a70cd45078964862707945ef831291e7002c33943139aa232746aa8a3d1a6214bc24a8b5f0e321b1c4a984ad06260c3c4ef849511e618f4118822310261ef46b2c45b003d351669c88dc9a83236c2b788e2996701dc6594d3384d621120f2c3f303c90b0e4ef82c30329331e686856711ad079615d8bdf03ca34dc2778d33110e35141fc88a9198e0cd436a8641083202fc49c8bcd030a130c6a080329a8b20ac68e8cce9487224c52188769a67352c15d81e509de2f7c1fc8d1d077f28f464785670a4234cc43083bf103134ce22c8a439486222a68ecd3705a2130c20083ff1a2306146684a27927e237210ac8d1104e21645138214967f2cfc2634b8184a2093c0c782c1170223fa4fdc9fb11452d264528b471691170e2618187030a2a4c1c48ca30b5a170a662c6ad1a8a222a0f2c3f903c9276618888889213093c05f890892ef0efc40d4117822e0944126814705ef331417341e597be0bdc415897711b623542b38135118612544e986eb0d8e277c25781af181104e6454849511b61fb43d6876b110e0c443e3813908ce11ac345868912aa249449184ad179e07944ec497785ee230c5ef882b12ee333c20083ff0dc6329c03b859d1a21329e65b824f049a34740b380d3129525de24a88db11c631d42b785e30e4a1ab44ef806912be278c05f818f04a2217217bcd3117be25dc09a8ca708b2224c17b881a994f116444a41e38016078a4bbcd31193a2f7c27a82bb092a329c6078c5d0a5e2d7c38c86c712ee0c4c24a86c7095a0c3c4ef88f30c7a08a411887c1102a116c0b94ca797be329c5918d2b88b20ffc200889510361bd429783bf0aca17dc16f8cb71a230e245cb8732895705bc2554ca797be308e2ef860497bf0fcc3e783f3057617f464c8bdf057613c44438d1507f2260c4544bdf87e62f7a5b3c0b7086a2d9a4b5c311047e08f4052816f12d52fb60b3803697bf0aec1fc8aed89e234c455582c51306319a4a8cbdf076d24265738a1a859b0b34431465b915615dc45146559212211a27cc951118913ce4498577113512de1bf89cc8587277c1db8b1285772fb415d8829057613cc69b840107fe1afc1348843030a329c2ab803282ff196c0bf42a384520a8c5af82c30ca90aee0038d6509e612dc6958c8b057634cc0c2823b0b510aee5f680071aca13cc69b84b70aca0ffc2e787090e021bb415d80571aea112c0908aed0bb912de1fc83f317da00240038d6509e634dc2fb8a4d09f234444a384b70aae176c6b88243089628d405983a1079a308a688c40107fe130c0c28c63194600d45e682e095db14746bb8aed13a623244688d11108135de43789d3102d2bb64118825093a2bb44094d75879e0e3a6b8c5dd128e12dc6b84d7390ae097c41242bb928e177426181f5057535c608f824289e7001c2794c8b88020ffc6658c8a9adf21a44c6886e9adb098c42b4d6b913e229418e8d699142159c4524cd780ee335a6b3c2dd0bed269641d83c5134a21026b2cbed000e13cc2a18d37098615e45264d63870a27326b0c4c91175356e5518d43870a14524e5c39b139534f641d8495107934ce20083cf1996112c0c287f29a5701dc03a85a89a2312745764d0193f20942611c43d18452a1e03c838919f2146c28a81d30a8a00541f58a8707f20ca23bec49d0ef933e61c481f08e670e243994cef867633a619c819a99cf24040f782bc99c304f40a380ee9937349442c4bed800e18225f5c87310ba08a432b4b9780ae2732003c0090bf60fcc0038cbe957f0954035819f1945001e00485fb07e6001c2e08a4d1a6e130c1ff8401030a33823b8ccc50b87145c04784c2823725544a286d90235001e00485fb000e0fcc65f45bf84be216a1dec7dd13821f220f1c00d001e19ca003c5c3000e28cc004843f0bf616fc23085f307e6173c381870b12aa251436c86bd0102323c3db878102371dc44d88527172e00841cd829b0236078c14989a1036e1a4c28383bd0a1916fe00485fb0b86001c52683f30b9e323c3c080090e0616fc61785fb0e8e0992530c3cd075926f6448888b179e21da3b6cb5f10d1170e00380090bf60fcc2e78703128a1edc2c3cd31193a1db468844f785b21ebc0384007949a0fcc2e080090b0e145c6738abf00aa26f40298beb0b86001c0088a40800f010427b80551446001a2e1cabf00aa00242c3851717d602cc12040078012001c530878f0b86326a55fc0090b0e014c27b8bed00b62afc2fd8ce90a29339e00485fb0b0e339c02b805500f614540e88ce988020e2c6704ce780a613dc5f6805b0012161c0e48540993710f41b541fd8da61bb42b88c0903fa16ca0bbc495124205dc2564a99949e2a62624c469155918062ed83ac80130024303412583a205b2091c123024a08fa29fc53f0c2d0cde0c58169066d0026004860092c3))) (q (q (ReplayFast.packedGroup 6 0x15e425f42c39a56204409c801b0262045c6b941319a56336200dc3f91392038c6998d2b02e60b0c2e98437003634340988b1d146612e445d88911192231c6a2887e963b346c5e680d1144f0ffc01a44b98972246e43788a519b6220a098cd2b026227240b985d3086e34cc6958caf01c6006c48d80f510ca21b46448860923721bc1118d70803722ac46787b10fe2235c46e88890ace127419a891b07c62ea459f89df08ce11ac3758b77043a085c00d42c39a5634cc0b98b1d144e3434161886b10aa282411487231b02346c6144d81946619aa6bfc3ff1239331666287d710ed0b0e0b98d331a5627241618a269afb326c3914b1d9a561c143488b1d1a5619dc3484d7191a22d1c54d49c987f227244de8d710ff635ee13588309ae334ac07a49c99a6634ac4e48d7110e927264e4880104e620724e4cd2b1af2330411482611392201a6bcc8111ae7098442f4d7190ca21bc3fd884910da11a453689ba963b21ac58e88648587283c1614d6b830e12fa3fcc8070ff220146748c089a972284167889e86b721bc111835a91f723ec4104d458a3e2f72699c5ff027134ae2fc813987f204e2691c3a50979346e0c28bc2939327244044b1d90da27262348a9a91d333b457d413982e604e44e48d1b163a23a45ef885c963b2c7442e82610fae203a68dc9c91aa13446134882a9a1f2114677c25710b9336e162898298170b1c4c14bdf88020ffc688891c8de709a440e46638cc61bca4e4c45913912e06427825f10392df631e849d1ae527264e4813902e6355420083ff0dea2d7e0c2891c96b733b45abcd1b011e14625a4c2691035272622c89c8963b1f5c4de49c982721bf64e486fc949f335c2fb49fb909a09843ff413993f6230c44c8a4f02e6174c09c880f1a660fe413089bd10b904e6466842f086e04e24fdcc9d163a11644fd81730ba610dc2178a4f10c6224444a8a431a56303a58ec45919012a7624a863c953311646aa4a4f8bfa27ea507c4370ba517d62fa886293f71f3c1fc843f13f621cc3b587ad0fda226446188e3115231d468a84950f121c9439186ad0c7a199c22b8069082608a4117823108b602fc19c833b10ba093c12886150c26083c329862d05ce024c14f812b051206e431c49fb82e634c422c85d30beb226c6a784690f121c9435685f5139310dc64049bd88020ffc5da8bed1481026e04d811f01750aee130880e82e70fcc06bc2bb01ae17e40b94977913e20dc40e84251145256641d851f107d05ce06b82bb02e60fe42e1c4eb09de170c6a2813119b215bc07a8865102e218419a846907c6302a3e5c6a90dce16da2e1c4ef09d634dc1df85c3169224fc1618aaf10462a7410e8d0e858734344fd849d05861c9437b8a09183d170e2a185c2877f34dc20083ff19a206140288c3b098602cc4a3435b919222fc24a83be80771a8c34686ad0d7a101c01d835a859f12542b789590f9625dc18883e3059e21945048a4f0e451f2e41b87cb106525de43089c9153125664458a0f137905ce0b985a792b203d41348816877f22945a38c7f13b900ee5678493014a00ec5ad4173877e05cc57143bf82e622ec46782bb01ae17fc464886b10460fe408b8c65118e343428f82ea848f169c123887d118a31bc502889e848f12541df88ab1112226c42f8311066a0f8c3ed8ad70d12249412386a0877f15bc4bb8865077e21824bbc56f092a282439286c70d1a1ab44ef83bd137a131c264896912ee272443c884b151733bc20b49778d1a0c4458e82290c79169e2ff886f117e220c24a85ff193622943558b47133512e66638a330b4e12e428f8a63170202fc4bb8a090e4a1b1c35689df137a0aac4e4841710f1298e4448bdd113525de432886310c21f2e23487c68c7f155455143bf941e2f3a10accbd139905ce15d80d70bfe0efc0b9821507f21f2a1b5c1f70479085646e8d0d042905ce1df82bb01ae0fe431f80e58bfe331c5198a8b12ee03943b787b10fe22314416889b11ae298c28f816f13a6090411e86eb014a0014363863d127a0e54118845b061e05ca072c5ff09ea10dc5198a090e4a1c8c39386ad13be1b6437684c709920cb40c78251017e2c5c0728acf1039039605f821d13a616dc28e83d900a60dac072823f000a0eb41ba8acf1ad52c5e56788a292ef2a2c4a5816f12ed2a2e432887510d2205c4368469043a147c089497792ee20b441088251412147c39286c7124125de4bb8273100925de4bb8a62950f147c5454a6391ae147c4e988f9124125de50487270dda274c139851f101118fe15d80d7077e17fc43788dd1a1a282439286ad13be18fc0c7825107f202fc56788a4877f0aec06b85ff07f20efc08b87cb8f9621d443488171a4621223e5c21911f61f2c652856f12ca289442749658ade11a41754219905a208440a856f1412125410c47cb91f61f2c4558d23109d23ee12f88528f9714cc298825f092a217c426873f0f821e0c2b782c5141211a455e8a1d0e4a064419c86ad0c7a2b3c04a845b11f5045e2ff840107fe045c5cd854911ea176c019823f02ce02cc5da43bf90de23743b187a50fca225441388bf168e229424a878918ba1c9436386ad0c7a115c5678413012a116c08b83390a3a05ca06bc3f301ad0c4e0538b5681af1f3c1f980d683cb298c4bb40d781ae24e46a580d783ca2f7c15d831309de) (ReplayFast.packedGroup 6 0x1bac37486c713be18f436c84ad095e23fc1188917061e080412345718b7e20a215dc01b112e21c407288df0bf6230446c88cb0f521fa43b388a70576216c2b886fd8be62f1c51b457183fa006c46588711086225c07288df0bf6229c3b387e90f52236446082bb0ae2216c2e1863b0bba08fc368c8f50166246a31dc2b91ac600122e1c2df049e034c48d4571912e229c3f487a911b223044698c6710510aee11485cb0c7627244ee86410c3e1b4c19d8457082e116c06580c90336065c60485330ae224840ba842a81cb31e400dc01b08c2039444888a110d62b5401388cf148a1e2439286ad159e02fc1278ae28433126c5ac86131342194414f809314b10396072801b08c207f424a849d05762194418886910da2ddc437821910ea281443084ef097234c215dc0e5093a12542e4801b08c207f415d86d1004e291407a86050dfa170c25c88a311ae1d0439286ad159e02fc1278b7c8dfb009c5228461113e23143c487250d5a2b3c05f824f11f51b4615d86d10bf2006c24184810e622ea437e88988e6312543c046d1906a17d622c85f910890aee24a801b0bfa009c52282bb0bfe17d424684eb17be2422246c45911850aee41a85ff022d039600d846101ca22844358b3f004e233c52287890e4a1c8c3568acf017e093c692885481cb006c23080e510ca0aec5bb886f091a009c43a8a450ade093c05f866f95422b3a246c01b0902120c623866e857721943e28743003611844248b7710de086443a856f058e17ac39286ad13be2b3c209833b0672066c26442198bf234c2072c01b08c207f439882bb17d2009c522821901ca22ac452824d0f1215bc0c786d10e49039600d8be9004e291415d848d127e03d4126824f035200440b589970ea202cc07385d30c0a0efc59780e4927f237412782c512ba1c1605f8b8b0e4908665c081fd00361cc415d8be90e0a31dc1dd82190b8612e462e893f13062c4c477c7d70e9908660fe801b0e620aec5f4870518ee0eec246846111f623bc10c8c8912ca14746ad496592ca3292644c93f08462a1c512885691df23746be8d188e0b118442387050d0e23ba63bc2bb0c0a2fa62fc8be898cf147c2b38a1d13a60ce437586c70c7a26b425782311ac92fde0cd88fe97d3006c24184811753242422c8c470f85242622c89388577006c2fe85ff004e291408b82bb049e02fc48488a911c634545fb80689213093c1268c6717522f9419a8908975313c42e9843717d22b9e0b381a88577118415d8ae7141f13c45074ae787762b9c45488e31306221a573cc67175208a44d142bb88b20aec42e4731803611840fe88351912009c44d87890e4a17d42ff8a450e62223c2e18ae717bf093468d81a895cf33144fd4731804e291444a889b058a11843988ae711360b1444a846115db31dc39845f58c0a226444d85f515da174a366c9d30d9a278a37ec6fd181e34745ef87d712351bf644a86fd1485322600d84830902169c6078c4785ba2f1e5778ca283fb07f457e4bb7918a150c46b4ba98b9619ac320872313361e244444ba591c6236c502888696ef17fc6984b618a860814047851696b7116446a4b3f91222b5622c85f91199169e005800f15a907f60fe8a9d10e608d42fc85a683fb08d407a81fd153a12042418b3e968b159c6a24b3f967e17e43e182dd15de339259fc5f919dd2c76005800f001a1ac258dc5f912712b5600686f49553159c4494a9d88b22d22525c3a9043d291e343878893930ce44ee49bd9562253e299817d124107f611a81fc924b036c623491b87f226f206cc2dd01b11fe62768b1a812f089c04b44238b5e108a37bc5df0ded1f1e21b8a4688ef11dc4a746a186762b5234dc141197504360a1810c81b3168c06c4677801a2aa22c0c27b168913de2cf84f68847131466343e1881e2f1a1ddc27b19290e5e1cb83ba870f01e41c3435b872e2d82180c423176d0b3e1808ba4832f18444d088ed032e23f2130c3e10629091e563863902ea184a102c543097d065e2b88197099107f600d8d12838f0b242c085ea827311a4533413184da20d208bc459108900ee22c880e80370fe46958139003634cc0b98131040a0b0c1ad811710d622444508d1718ca21fc45d81fd07c6071c188872500761ca208bcd330272006c6958131040a05cc16182cf022e091a0fecd330272006c6958131040a0d6c0b982c3059e173413081fc86b7246c46442cf86b60b3c33b886a859f352c1678c6f140a21f21adc35b10810b0e2a184bd16b612fa102c173141e05cc09c801b040a12e41a981311a5634cc2e682c304c207f443588650ff621242b7846914da2ab20fecc9503fa071c63288550e4a1ab469642618272006c695811683fb15bc5048c950e4a27ec0fe884f113e08a454e41fd8ade282439586230e521af439287270d5a28644ef856f08d22b3c22b845b0102104c00c833b06721fe40ab826117e6030442984950c7a08bc2158613042e07f431681e705e10b0e43787630f4a232444a88a510162d1c45f849502ae1e2439287290d5a18f435e8457082608bc118849314960ce4307869a840b34ac2d341319a56006c699813902e622ac44d88cf0ede1ec43f888dd026212e446284950586222422d8457066a1f1c18887db08ce11ac345868912aa249449184ad0d4208145e742c382e6283c16144b98a86)) (q (ReplayFast.packedGroup 6 0xffc00b86b3177a1b8c3388b351851142e00085cd0012045c16b824f017e30040c78679077e100428583ff12362fb46538d1b0fae120469b8c2f0986159428e86b50da3224444a8a4311311ad66a38c6d0daa277c32086eb083231fc19a89d3103119e61df82470cf206ac67286b1830a049233ccd1d0cf1045e2e6800900020efc08b86d109d61ac437986b5002a061448f8057055e042403d829503960ba403b838f19791ad637986b50ddd1bce02a8187123d1bbe59d805b021232a235ac54f097a0c6c67146b189d619e668d850b8802289c5e64113843a044a08bc5cd001200041df850b0da213ac08b853b16ba12fc0c28679133a0ffc63182e88cf30c8418d84010dde1ad43588c0b0cf11b4600085cd00120efc302468796762f1411f81870166016a285c40107fe18142758d1b19a10efe2fc84cd077e0ac431389470aae1564084807b12922a040e582e9029601dc51a43bf899a0ac41df8d1b0c4e251c0848a80899b150c31340538986014c25f44a38bf2353a000c0010de620da1adc237080d00060008d5682ef0e2448c8c2881af119c23586390c321a5c1ad850b0a0a058c25140018b9a00240008177099a3554343845901ad1b2603587d3145a2eea06bc0d7108a15942b388d519de0b5c20083ff0f5e1b8a343cd5508b21734004800102ee13342b28d4111c613ac3b2853b15f113362b285ff0bf21a1c46e8d0d0a861332343c5f90aca129c2b3856f08462edc266c4cd0a2a145c67681c903a224120edc38903b513362a186d085db2ce40ea417782ee17e426686eb1aaa0bb422c882b16f2035a176c00102ee355422c85f910561a1c5d14177899a1c943648d55099a1c9437585cd00120bb437c817707c626dc2db821d10590bb66aa84cd05da1c9437cc9b719910bb626687250002173400482ed02ed1b4627786bf897a0c845fe42ed8e4a1afc36882ed08d21bd641686db84e62042176c26b0e4a1bac3fa881113a604e42f582ed0a3a202416083d915d20c842aa46d184d22062364c9b7108d05de2ff88dd168e04e42f5817711a117d61f185f48d7f26dc32646878fae221a2facbad0b6d133600085f5099a211c3568469133620cc40982730fae1fda326c7d7111113364ef82531aaa17d4356868d0d4600044a0864d066a266c4ff89c1099a119c23480bf031e066c128885e8c9b09ac32882690c99094e19c82528ca309a43fa45f59aaa17d42fc8a991a2119363eb8818822f13ac58040d78bfa236a034c5af0c0900060348001022e1ef43bf873b107a20dc41a883b1a7a21044238ad308d22874326845b01ad193619c833b0e761ef435689df159e257c05f818f033609444174117822e09a4410461788d2125450e833906761b1c35689df129e19344de845b159e27a4250862d11da170e063861285db1c9437586b905da124a08bc6f3022e09a441144b982a6124a176c5eb05da16da08bc4b9092a2d2400081170c2e2c7c234856f08b6170c31dc6b90102035a30bc9410d9225a22e1c9df12be063c3568acf017e095c1348251102916fe19a87da8a1325544de44b980d2085e134882682ef0b0457483ff0a92185c200801682bf2ca44f540018bf2000208bc031005a00bc50d4001822e01a430280690b9a002413d843f153a22a446688990ed61eb43f688c311b6125427b88d5026a12e42b386db0dd62ae42d985b10436085c1ee85bf08d6116c50e8631009a0ce4332869706f614240e1815f000213244bd81768b7f116c57f44f78402091c3e184f385b60a7a25cc6c71186236c46a8a071055091e123811116d50a7e0878933053d0aee16c863705b6003c479429f87fe318a123c59f039e13dc1c5851a84030e242ce81da81cb12541db84c715720ce401f40d7892a287419d86eb0e4a115c0e386f90c6a29f44d040698bfe045c03485fd01ae230c44c88a918ea116c46684950fda1eb43b588e3075e1734004843f08ae10040fe876511aa178c54d87250e46089411386ad0db2039206bcd4f08b2035a0fec3890b120ffc48c807281af17f459180690b9a0024448888f01ae0e242c481db9232332a034c069022f045c41a40698bfa076c4548c75119a238c2e6800919de10040348725027223540f483ff0dc501a620086ad00d202fc1ff86e30b8a093a0edc45903b507a62f385e3058215943d741db8bfa2c8c2e6800911162244447849501ae076c1ff81e90e462514478851d0802337c32381d105aa0d7a0f4c95d136e0b042b284010f5e1bd20edc88b109a0884343898681cb104c19c86130d2a18b41bd852b0a09035e2798893055226dc39789b081271f0c22c85a6803708a43ae4009803607f442188711196225c06b80090126125424e84591182234c25c88de8127229c4708d2f1196225c16287890e461c943568413159e116c3958623087e0ce433388970f521fa43b384570cd608c411788fd0c262684328829f01260a240ed81b905e2054c21540d7803607f442188cb112e035c24a849d1182234c67885430af212e469b84c281af006c2b886fd003607f442180e50ae2035c68d8bcd123603441ff86be81cb006c07288df0576006c0fe88430bf611842b88871040207a42e1863b0da217720f4c241047e14d400285db03d1080646088d9112e234c28f88cb0ace229c23584670f521fa43b384910b62) (ReplayFast.packedGroup 6 0x44c64c87df0ab604d400089630e3a0a6c59d867906fe0eb438d871307b21bb449a86f7168e16c42b48d0a822707f40008117124e0ffc200807319321f7c64e81350002258c089853f15a20884478871912ea1b1c31e84970952224c25988808a7f04d408987df193a2aac29f8311058e26142f240eb8002045c493840103fa01cc01480eb187e0f34119844b127e01dc52a815914e6259426880430ba203c4126874c8227213c234811292cb13342ed8a7081d707f4075893f85621c72075c11700ee1004000807312c6038449f804312ca0f3c225810914e605640754965822e01dc200800100e6258c070893f0086137453882b502b202f605e80eb8ba203aa4b1c1a3049924fe0008401022e01cc0fe8029099a1d5c26a8a710796176c119439798de0e5a493c4010b320ffc3d78072822f045c302490989b2135410885aa889315a444942b3892e298a08bc1fd00021004147811709d20ffc596835f0b561be411d829305662f4c0c6435f89ae06840b5835f1765045e000828f080207f41a883ff069a00a459689050b561bf437c823b089208cc5e98116920b137439e816b06bd1f0e445889b109a11a43e1428f95d215241c285dd051e112a479c54b0bb923a6426884b10ae214c24b8bdc8f8725fc62447818fb622023b5c4d90f7613520fec3f903fa181235fc34d0ed624720fec00109c207f403b8079099a1afc1a18c1107962cdc1908ccb17f629c23abc3cf079a135235fc40107fe2fb46bf44cd89ae0f4c26c41fd800213840fe84cd09c21d7408489470d7d13362a18aeb097a0c845fd41fd800213840fe84cd0ead07f6200875d0212251c25f84bd03fa0bfc3b5cbed09b11d762258a350746348a3abc543040a23a425e475193a62092398c49d0a0d1cbe59d828d074a112a38ec2930a6a08f20f9ca6b0bcd07ae04581eb03e60a4a37ec2990df310040e583ff00e11bbe37184bd074a016a371c4c103ee12f236bc2110a3518ae3af87a10fc218aa368c7570f321f6431546cd97de0a5a35ac5ff11c51a4e293883e8c4324d431046798bb2323c2938c9c8c43188455785e68c43299c310465b859a2bb4447463390c22de440b454191aa211446d842510550c6e18d88c68a7f2ec444a44a390120efe1398824872f22fc45e887d1042273c19bc71f16f10c6e46488230a3e274a14fc25704be204a133c82f10ae21642128814846717741d68bfa845b214c42b851f10b1044e42b8859022620520fec4bd0bba0c6c5fd400187f2000208dc1f50319045e0fb818c81cf0b0455e404f8e3a299a000c04f0946013c6a7804f1142039c451865b1156173400480010bfe0efc452889f0a3e0ac424e823d02de12bc36186d70a82245c16081b717a5039e02780010b9a00246a785ff099a045c26685ff066d013e000804f03fa039c2ff811b1122223c44988990bfa226c09c87470e45046e07385fd009e000407385ff03fa1734004827b087e046c11687ce8237000407385ff03fa013c2e6800904f61f3c122843f146608d408d8459046508b6519826708b208b213ec37b072e249a116c76b11c631d43d688d510ba261c3b286a115361c9439186ad0db2115c209850506720dec116869484cf123408d84590ed6238c63a87ed0f5a23544c38a9b0a5614a439287230d5a104c22d8339159908ce3b588e318ea1eb446a8765153604e439287230d5a1b6456784130a0e025419c81610465046e2468a33046a11643b588e318ea1fb446a87650d42178c54d852b0a521c9439186ad0db22b3c209845b012a0ce431689a10c661a4c0b0839881cf013c0fe8a330b9a002421f82670bf204d407388910f9a223c44a88931132206c2b386cd13a6213437482d70235039e13385f9147a039c0fe804f04ce17e409a8a331a8e1bbc64784590ace1b3441540e783fa013c2e680090002099c2fc855b05ae3004127829f002200540b38997194e2f144a5848106fe039c61785d3079609f214fc5cd0012099c16b824f017e30040c781fd0bf206a41088c2f08c228f46a384170d5e31cc64742678c0a013c0fe8a330b9a0024000829f0c4e099c28e88cf11ba217c41684230d99099e027853f0002173400482b1053e07f41338a330c4e147411e816f02d22f4c16089bf0cf10a7e29f80010b9a002415881fd0b4a013c11e818102d2059c03d8bd3052e094431383a50582171422380bf07520f5c19684190d5e1ab43698725053e233c46e89ed11ad0a7e686829f18de258c632453f8a7e181233cc469053d153e44788951136224c543881a8a8324d4681453f8b9a002400082b1009e08f40c581f70c4d099e13388c4853f34342f541fd8b9a0024000829f03fa13de0e884f70a821624006810f052e14fc59d41fd88021734004829f0bfe07f227bc58b039e15020fec3ff03fa01c40378092853f1734004854f040213dc123800d0c6e0a7a27bc54f0b9a002420085f909ee0ffc66f454f809e173400480010a9e181419bc1d105622f4c14b810911ea08f468383368a9f17340048001022e0ffc5c64117856208f40c581f71a0e2a0a027c1170bfa013a285c54f14b5013e28585cd0012000408b8679077e1ad40c286e309de34dc261851d009e1b4236ac0570da9013e6a3845911b6221c02788d48ddf116442e46e3897e13041d58bc48dab01542b046b58802))))) (q (q (q (ReplayFast.packedGroup 6 0x132455c82530d52116c19d841704362eb40ae89a1018e23f229bc6910b46111c52688d311b2210c43882230a6e23044e881a5198514de29b88288ddf274436ac1a119451a96136884081c31004070469187e611f422386370012173c38486d304da327a33ccc7b112918de240847d0906187e1af8ca2888f0b6422386fc8b8f01041b9408b8116171a2ecc2db0bed001e273800688f70b7423d459b999a263a2adc4e30dc5150637c8b748a7f0b7412a41dd91aa125c46141998ace23fc2d981dd033113ce2798ae48a5b17cc12a4183830612fa27bc94700b617740fa84be89a70b642fb44a982a62eb2246cbd70b9d11fe3ab8a31097a1b5437744499606236a1f4c135128a1b641f48749147e244c3b643e991b6235418e88c28113147c04443d591a6230429388de84b31204241825887570c1426a43a98b62274c58a42ed8b42293a15fc4810906003a011c00b001e008a157c33507c61f2a133c5990e6509661a6876a82971d5c182876a81d3310c38840df8a3a12f409a40a98b36146a03dc001006a01ec03b848305b6043c2fb80fd0bf217f42b284010152005414a829907f20a6c12c81b702d205ac157824d01be2c2c1a6824109b2029427080e9112622645e8888e81d304d451e848d04ce1a94351861f0dda1c6429689d3180e20aa054c10f05b602a203dc0350bfa00d4000807b02961004074414b83463002074c03500f6091400080e905da120461c86c881d301ec12280350002052c24086c90b4624ba03dc035000201ec23e848101d213a41af8401057d0e5e5d1882a86bf0054006834d0b461e6a15fc03500f6000407484e909c2120465182be8657147c15581fd91f228aa074c03500f6120400081fd080203a20fec00d0c6e168c1af40e9806a01ec24080011946003c01c40e18b4601c41a084d480f700d400081fd080203a427084e900860bb400a800d170a00dc2fc85d10ab60fe40708d53024603bc03d41238246056203dc001006a1684520816702d2060426e807b078e2982176c00109d213842008001006a07f466582bf801e01f42d381e3163a005c2b285970d660ace24b8d4483fb0b644ed40e98296003400080350b4217dc26681670eae03a4225828d047903a60a5800d000200d42d084d50696038404380430eae07f4225810914e6056407441fd8876174a0a5c035000201b601c814500da276c00741458b420d1c26a40a980ea0a4201ac03508c2000405484e50bfe0ab41598991001a11fc087814b0292051414c893306be295c14d816902d6159426c832d1932178c391894503fa19e42ec851d15750ab61e883d509a902a601a800101521004159801507f2111c1568075029624cc2d5835f169a2412159c401006a0ffc1fc8758855b00340e5829900da084c274834d0f350a461768298815300d400080a900f201dc665844703462fd212dc541118507ae22488948227220c2b4888081d72b0c4624035800200d427280eb022626440f5807717c213320f5c1eb000200d42728113132200542ff80eb058201b42e2810f07f2096c159834d0eba0afc59d82ad0e5e0fa4045829109a6171a148c29b09ae159414842bf92160a5a159c4e509aa13642b2816702d60a5c14d82af123e0a4664c85e50e46251433c893884b7044c07585c5006a17fc00084e500da0fe408781eb04b20a5c0b584d909ae0cb42b28c9903fa11643e14259946a07ce02b8a8c83d7044c01a85ff000203ac16084f70b0a07443cb80370a2e04242e2851d052e0a6c1fc8c991a9e343c23481f2822f095c4224113800200d427280bc806f0e2408b4035806e044c01a807900ee03ac160800105d2068c0e284cd09c213a408b8c990a9e11643ef41178b32246201bc0eb0226000401b83f9002200d403c807705820ba40d184cd09c213a402181c508960424148828d02b205b42ee816f0ba214740fb8251176a157c0c680bf01e20ea405281eb0aca0f5c196854f022e222446b88c50622125c49e41179586045c24b856912d6220a08bc11715c22c5a0f5c1eb11ba235c15988c483d70e5c2f287250d8e1ab42578497162d07161e783cd1389044e6658035806a181205ec3ff080200e2036c76b00da243c26b403581d600042008035002a17141fc803702b6044c2748043069a1cf426e810f028e04f40b58297056a0ac405e411381d6000401a803702b6135c036810f0225056e10985aa82270004075803507f2005401b8909069a1714160816b052e0ac43ae844b06ea1a440898b0b04b609642b4851f092e14140e285e4806f2c9c0e885dd052e042447a403588020ffc6518035006e01bc67e40eb87f203ac2ff8401000213940ad807700f2163c266808709aa0d1c03987af034605ac538829902120a6c19684e503d627942a88c9903fa19e4389893508b2222c4c3884c84cf1234203831117c907f663a88a910ba2dec209415b8bfe100400084e503fa00544c8835f001a16140878b39052a0a640b4816b09b20d340ad80571469056e13382be81bf037c0ad814c84cf283c52041fd8802000427283ff007300dc01c84d8822f23443c088bc81d70fe408b800100f201dc07584e9010e0f2c2cc8565068607f420083ff00e6258c59b832b0756099c313860484cf044c14f826682270a7c42940eb822e07f40008401124e0ffc039802901d6) (q (ReplayFast.packedGroup 6 0x24ec37686d312fa250450c833d078a094c1ef87e511a221042358467093a32b422d862f098e194c2088101012e0fb441343df848e09742e787090dda2c84369870112fa2864381893b128207ec24e892b07bb11ac476849119422ac21e2c1fb118e2324235845b1046274c552852515fd0e6e1ef85f4867b173c16c870112fa105c00384d3041a2f4c05f88e500ea01e455f406b87e6225c03583f3112e001c03a807904c621346b387bb04990cce2b385cf0e061c2436c86d313da094c1cc866b03822972195c59f003f359c00f43158742314215fc3f30101098600389db04c20b742b8426185ba239a035c2dd003d001e1f984810906001c15f800b001a33ec2fc806a81c313843b5406b800e28dc240848301c21f4c035852c81c3120424182631775001e00380e107e630e400040e184c2116407042b7805a28ba130cb1b000d03962e88c3281c3001c1f9800118720fcc607400787e611f40728d4f07e611f40708007048e00242e783f308c211f4003824701c2002407284810906086c16e870112fa105c05f8abe8437098c0fec9a310b903960708007043607f41f9824708fa039212cc263109d086e1f9847d000e091c004859f090612041318bbd039a111428d41fd85ba167c6ad824d08020ffc0cf8b9a81c3038461c857081c3173c2f9847d0c3e098c682884e803f098c4264007803e17f400f847d07e6001c2fd8d4e800f001c23e83f3088e002423080e10102173c380897d0f9e105c5ad849d08b202fc29b8bea81cb293400440e18bf6007a040c2751035001e00f8637000e2644070401f803e03941f98081112a17e46a440e587e600042d184e10daa135a040c01f01020fcc00088251872022612f88568103007c1f9800100f6020461c808916161d32044cc3901ca02220cbc8f90c35039647d851f01ca212c40a82ab07c607f2072c4970452039412f8818811302244304175853e04c63f3882e81cb147c51d408990d2205c1f1832a81030fcc00f807b0002224c431808107e600042d1847d09c21bbc1ff8258810330e444784970a3e21340408877161627ea040c22907c6206c515863d0dd5007e00f847d07e60f1423e801f0102228445188a51ad2173c38486d311fe063c2f9824d0b9e1c243698194810304c404484a7003e08d41f981fb0906120423080811126173c3d087e1118e1c044be84170826266c22d80bf06760ce4072885705ba2afa040c089094e007c098823507e607ec2308081112a1f943d288c90b9e127438487010da625f449584170826266c22d80bf0672039429b885881cb173c380897d018a032c06488ed0c8a19fc00e890707360c52040c01f026207ec23080e50b9e1c0c38487010e1624ec376897d0d7a250420b8413143202040cd8197093a2154065821b02e9066e2e7870112fa105c05f8536832f11f400f80e508c2173c380897d082e1c2c35e808108261c0c49d89410e121b4c3768089094e04c411a81fb03360d4c0cb885508b6030c223884881870ce42b385cf0e0225f450c87031276250438486ed0cd608c411788fd0856190c33e80c3003a098448341978b9e1c044be8413082e1c0c49d89410e121b4c0cb821b86a6173c38486ed046a116c2b585cf0e0225f420b80c90196031450c841311da18e43228685003a0c5c5d58906833728642098417056e032c0ba8197925633a447f417588b621fc22b8333095214941dc40e5803e0fcc2308891091a0cec19c85cf0f9a1d2c38487010da625f447f818f082e02fc0cd853f1099022623e801f07e6118451985cf0e061c2438589550dda1b4c35e808101ca22843a7888b114622946b4889f18d22d1422d89ed01122ae428f830f07ba16cc19e821b18a503961f98461003e173c38586bd01021c044be87090da61c0c49d8a33026208d40fd80e51282104c20b8a19017e172c46888c7117a116c495845702ea14dc42b41758672032c0648197085614cc0ba89c68b97007c2e7870112fa118420b80bf0e0628cc2e5844710de14dc64d45cb803e0fcc2e7870112fa1184098823501ca105c05f84130e0624ec4a0870b0d7a020438486d31466172c45d892b067223fc0cd818f0a7e214a2e5c01f07e6173c380897d08c204c411a80e5082e02fc381893b12821c2c35e80810e121b4c4aa8a33087e26b428f89a9061e111c13e853785ba093a13eca190db205fc3358231045208bc00188550d2e09f43be417f90d621244958bf681cb173c38486d30dda1c0c4aa8893112a2244447851f131a26a42b388ff01ca274c2d9815d0d02086c0bf401f803e11f42d18483090214da00fc3f30d2211f4223887111a62364460851f092e225c4538461003e30e442d401f8fd21ea411485cb0cae28e432086c307360c3c20b845b095e032400f88288d23111c2d1847d0906120434888650a6e173c3818ac11a4a30e442746918b9e187e380897d08c2168c209832d0f36328a254c3e30666186c25484928a6f1bbc30f413187e611f429b8131078b111c004413188fa306429b83f3026211842e787030e121c04385893b0da625f435e89410826105c04080bf04da20fc1e2883d04a632b419d818f033614fc417456b87ba15ac5528822818f1a942e7870b0d7a0204380897d0e121b4c376870312aa28cc1368835107e1dfc39d83c512b220f441d8837134a) (ReplayFast.packedGroup 6 0x2343ed8843192e1a2c111829d01e60a0a086c017004a001c1f980230012007c0cd8570812705dc4604023804a005c00f810d004500de1c4891519f21d540d884d68047001c00f801702fe0fcc011803705be024a0bfc3f30436008e00b80250046007c086ca4d011b0e242ce80770a36100404787f3192d008e5e08017000e009400f88e7004602342f883f3033605cc1028543058612f4200831917da0932046c017004a239c01185f1002e001c00f88e70336173c38486d3004a008c0b9808d07fe0d3c0bf819d021a0e142888aa304da20ea0cec5650bf60fcc5e78c09031e0954069843d19560e841c2851113320da41368aa3106505fe00f87d3157d0236003801f033602341ff810d070a14445518d56821b112c082810d11ea1462011c007003e066c0b985fb07e617dc1ff817f196e0b7c1a7808d0b9e1c24347819d16c2002c2d380230ce60c542df8b1c833b146c0f88a22833703f42cb82df00f905de2a187711a6e2d82012c017003e009410084f2804b005c100817705b60fcc012801f012505de0128007002e00de5b985f6804b005c00f8007006e091416b802515d21b241c2810f089500de0038017006e17c41474037800e005c01b85f7164e2baa01bc0070bb2005c00f85cf0e0217dc01b81db000e2c9c00f82bb1776125432b82210ee619dc2ee40378bb200dc0bb808c806f03f42cb82db00fa00dc6654195910e0acc461401787e6005c65f82bf08b2005c3db415d830a02f200bc19507e6007c0ae80170012001c61785fb05ae0764421819b07960f3c2b288d9114e232c0ce8c8b089604244a382330bba0c2c69b8bfb097e0c840b3888504aa0cd41f180bf15ad067646c88d3118210944144195832a17ec0cc419597820574003801703be348400f822d057e097421f8245075e173c381893b12821c2436986d90e02065424e856711fe094c0ce8275102d067632b8231045e183c001865d0d2e0e640df8275033908b62d785a90bee07ee16f8cb7171e078e0058c7083bf057400f82d703b209c400b815d003e0b5c0ec86dd0b9e1c2436988ff031e30020ecc2b117a6093411e816b03da07520ebc9470c4d066e2d485d915c900f619d803c802f17ec00b88d9033309d4413417f85be32dc5c78cd4802f05740bf819911a6066c00b8d128337001c00f88c1092e2bf4421882903362b940eb82b9096e00120ebc5a107e6225c4b5888506862714665419b85be01b466e41998332293400bc15d080205fc00385fb003e0ffc0cd8ccb00de005a0cdc1a3030a05b467b81d68333057400f800704ee09d40cc82df104a0fcc40d8a4d03b220842e7898d0e0605bc4aa823d13520aac00285db061620641bf83e7075906662fb85a11a76093c06987f480db034c12740178016003403e806d0aca138c00b4195806200b44eb87908187030c436417f800e007c0ae8245185e0b5c2d086c9021e0a64148816b180105764738570818f002c0634017801a2b940078b1d002e173c1f1870903b21bb455240d7845a23a2063c5a7001e003458e81e30d660acc00b401f87f2001c1f9801f0002276c10783f30002168c03a80791946135c274835e80d7236c1518858803f01ac00f8ac480d70fcc00f806b07f2353a035c0070bf601ac2cf8d67003e0fe412c406b87f201aa061c861055621a2035c01f000e228c45280c31142173c38486d311fe063c61b88a30b9e1c24369806a8187276c16e825880d735a40ca406790fe2de4411401f87e6019c65f806b07e6019c003843f003e031c2ca8d6708b2099200fc8990186165400f40c38656030a063c0670c11030e44988910f9a1d2c44a85cf0a42159c3818709128a1b6437686d319ea1df42d985b104a6117422f81df076218a2035c3f300ce001c4ed82dd11ce32fa033c5fb081e09841f98007048e002403380c300d621bc2e788d11192127403a807901ae1c0a061c07500f2167c2a18a5280d70fcc207826100d6091c0048067094e001c0fd80c702ba030c0bf8271030a328a0bfc007194608ec2fb820f1971030e2e7870112fa2864381893b12821c2436986ed093a159c52f826d13da24ac59083dd082e116c061415d87e6103c130806b0012173c380897d14321c0c49d89410e121b4c37681fb0f8a21b424e856711fe24ac129818f07ba105c05f853f02fd031e03a807904c6031c42a406787e6103c1308247000e0024033859f1ace239a033c3f3081e098412380090b9e1c0c03a8079000e28cc033886f01af031c64d406784c20fcc2078247001201d403c800700ce35b4063cd670f7630da033c06b07e6103c13082470012173c38486d314661c044be843f000e035c4958a190e0624ec4a086ed12aa07ec2b388ff1642031c11a819b08d6019c30c86590cbe1a5c19988691ade147c0ae8275033206720cdc5cf0e121bb42b38b210da627b419c88ff14661c0c49d89410e0225f44aa841703362a2c1168853095a26b413e40c7881e173c38486ed0ace2c843698a330e0225f44958a190e0624ec4a081fb018e11ac30c88ed0d2e0ccc43485091061035e2e7870112fa2864381893b12821b644aa81fb0fba231c43588bb1352147c6c08229046221546b3819b0aca035a123c2471a260ac42a0424785b2001c269820d17a61594035824704f609840fd843f0b9e1c0c38487010e1a))) (q (q (ReplayFast.packedGroup 6 0xd0e408856910110cfe03c859917e107de0fb8562867b1004039c3ff00dd01c6226885080df01bc039807100150cee2c8858f00150cce23888b6845b08b445941a782ce069a195cb8312522e1a18ac47112fe2e0a103c5e3040e179a189caa911290c164518a8710390bb64a686b6818f1134445405183ae0ac40638051047a08fc04d831280a30ac411f86270ab2150c15880c703ae026c0288ca8852b22bc2268890818f189c15882950aae031a14ac3f3060907b618184bc83af0ac411f80b3168201ec05682ed047a05a40f685f903ae0a5403a831503a90a5608a86cd05d20a52176c2b105d90c5647a862683af0ac411f80b3047a2d0403d80ad062a075c29a431585622f4c14b82d50229075e158823f0166075a189c535052d0c16158823d047e1c5c29a80b905db306c5e942e1952e0c1c26c42018cc210bc09180d50402109a16cca75111d078e2b28b78827b15246a1400f86a21552006cb8708e22a82005c00f001a002c338813d04be2eea09ec00f001a078a091cb09154e04f409142cd952a2c6426c42bf8faa001c3f842bb93ea1452159c1a305471efc126403b80760fcc01d89b50bfe0a8422883968543200c074c273103d00ee01d85ff09ca174c12380e9085e2c2c14ec3ff017a068c54b40e9807617fc48d824681331c4404c80e8851f11a4536898680770a8401d84350e9900ee2fe85ff048e0fe401d807b03fb17fc123403b8bfe0a3c58589fb007627ec1418d4f199211a44ae87250d5a03140fe428f807213942ff8c991a9e0a0c234895d0e4a1c8c356894508260cb455a828f0b0e077400d8872851f0a3c5ea885c851f213442988571096217413e83110e290a0e56583bb192509f63d5885c84ef1e144714271915a22dc29388b0807300e42728d1a807300e413885ff07fe091a138c3f5007317fc272803907ee1004123426f886a1032132c26512c1099e2988bfe84cb226c13284590d6909961a98025118a2374363889b0d461fc43d8876f04ca12cc49185310a66116c189840684cb05ec416426381aa32c2130c68912fa2e4a0c3c18700b509660b38a96848f0df408e421b889a2262100c363008503e607c822c826f10fc50040f981f2234423184a7042a17e446e81370e4a1ab410d820104772d0405b8193800a0c7c20641378bce1e242f182c110de15943d78a8305622e6207cc8270326255424b8137095e064c10a894512aa301c46d85f908a6125c0b78179047a03e41ca80048327064c46e82338bf208b622888da83271c8c35584630bce0b044fc824e826f129c27e81350a5214ac24b82150bf2114c07cc8dd08c61d8c3d287e509fa268431680f91616086c3568725126d03e646e84630ec61e943f283a71a1a320c46487250e56063c0c8819313be09341288c5b04a60b0405f86350c26054c07c81368437010c09780bf049e03bc6708122842b10d4100c44d112907961888955127612cc255840683bf1c7c50441db91360b342a741d98eae0e3a0cec1b10dad066e1a0831906d9065602d894714b5047608e889882ff122c003848e82ef0d0c1f3836c828b0df408ec44d116d043627184bc81fb22e422888e281e3010c070c0b9086a2e7c07840d787e60002063c23f178a02e40fb805a8127226c046c44d117100de27084cd1839009644d89d91189008e36382aa803f023444a40098b3e359a003c3f3000e007c0048001004a165c0118a950126066c1fc803681270fcc0008343018d00de004802307e6000427080250b2e2a5400383ff006e0d3426b801f034e059c260806b86ba174a011c3f907e6002403d801f000e000401280fd0b2e008c2fe809305c20ffc03584e909ae32f4631838502d6059c28b856303f208f4687829f1345024e07e819b05be0e245cb826680d7008c1f98009000e0004012859700f603f41ff801f006e1f8c170834d027a2e7426a85d116ca010c077801102ce27ec520806a804b0fe41f980090002008c01284e10bfa11fc00f809301c210045dc85a101ae0b7c05e8cab14ad03861f9800900020094270807b0046001c2fe8037191e1d740798a3d1a6224e44d185210545035e2708087067e0382049c0250012024c063c3f3000213840a284cd123a10045f6409387e60024000802509c20ffc20086be806f0fcc03d82ed000100961fc800907e6000401b84e9004a17c405e8963006e008c00483f300022c2c4fd8459072d01ae22c826e804b00241f98001006e13a40128077004601ec00385f705be050c1ff840109ae2fb451a8c5f047a05d201bc023001217f409a802507e601ec0008007006e15942f883ff080201bc4b18d31147a023403580f308960dd41f486e908b21122046c1e5113101f6182834c80d704d4035813501ae0a8c0ca88d4806f0024012807700460fcc00080070bee0ffc200834d0086137426a8bed0ba233845208d52804b0fe4012800907e6000400f85f1006e13a4043403787e6002403d801f004a0b842f88001000e0ffc200807d00e6068c0e284cd0ba2010c128844b042a047434d402580120fcc000801f000e17dc2fe85650b42031c005800f001a13a401c40238bf200261fc8008802f137c26a4009803e001c1f98017004a008c00480fd0b2e04341c48cf9006e146c46c81b109ba0cb41a188850c120e2428d81b7058221c41f988970126) (ReplayFast.packedGroup 6 0x3c60ec8b430a861f5c0788246833b076c2a3854505a2346c1af8bcd01420d8c03786870612074c16e819d0499074e0e9800b0b3a146a0fcc465103d076e2a183e683b3150c00383e683af31d44668ba5115105ee3a58be3128103e61f9807a8123103c231817b168d007600e809101f1064623888eb170505ee00388b28277010c1c7843513e204ec4ea409181220fc44524091823e024400e83f711ba23242078883168e0fcc4598b931306321c35682c50e4a21bc0f4815d87ea01ba095cb070e490246048812b0297001c09fc451116504ae13c8090820b10dc55382d707bd024646d8091114a209c10b884103ae17e41008c2a81a312543358cd28123236c00e80d11082024407cc001161d03462078437003a23243eb81d7117e21bc2fc849511ba2d1c3c487230476000464d80f91165024611a840f003a10143eb88bf012217e441388dd168e05ec69c80d1020a17e446e88c907ea01bc09581d10a3a176c49082930c4a1b0a068c01101a22f32095c06f03a20f1428b85ad0b8a2bba082c17b11ba0d4c46487a50ec623446868c83074e2a6c0c88725044e1b1c4ef89211262094c1ce80030cf5024642c8221003a23243eb88bf092a17e446e8b2517b6052a01aca91128d007600e821702b90076082811f168e007434f893511ba22543c4813f10dd007610b811f020a2d1c0ec85d1003a22fc302815d10822c2c08f88dd020a22940eb886f05860b143c4802313021c9445982cd0d5a02fc5c3401d83b21744082821702ba225408f8b471616220c46e88a501c61e943b18311042a101c459845b147a00d4011886f058a1e244c08725065a1ab426a84d9159e02442cc801d0f76190c095864916b2006c06641d9842e057444a88411616220c56c88bf00860c442038a3d014a2d4c0d0c2b9047d05764208b0b020a229421a83f315b2010c45988bf01f22d9a0a5c3f3116503be12780ef01da338405a8158827f00d4586412980462c3208fc007046622ca082c3f1017b22541fc8b0c8113035449683a080e71a04229804c80d710c41ef40378046009e0038604804b21e444f88a312222292011c3f3004e041401183f90bfe0004003803507fe100403781a304a209340698cb5069a056c39e402387f2001c01381050bfe0fcc00080350506009401184e1006e02f407a403790da21bc40b88610ad20cdc5b440238506008c436886f10d22a1c40b4023804622fc075806b10f9008e0ed8283023e01cc01b80890e4a008c412411f91a221645a38497003502265438088804b001c013810507e600d42ff88d711ba21d442f8229023e23140128c54823f001c01a8cd90002138405ec403017904161f98b0b000102ee3fd8849051e2192039cb691a3d01ae0ef8820806f21f44408a871031009e20083f30002001c01a806b09c2009c4a384f70bba12fc0ae8a48804f0fcc000806b09c2052c0398015004e0ab4266844b17da047c09082430775009e1fc83f300d6000403984e1004e1d74082800b034206141dd4027829617fc1f9800100d601cc00a84e10d7e02ec003803508c205fc013813f020a29bc1e98129006e0a0c6bc89fb014a2fb42f384c115661c9205dc0150bfe0fcc00084e1000e04842ed844b097e009c0b38a6f006d01ce27080bc80d7001c1f980350bfe2d542ff806b00ae2954551406b80e60fcc05d823f07e602ec0a583f30bfe000400a8007006a308402d806b170a13a4300817786a21e4c03b89cc80d717fc1f98001000e00d400a8177005201ac03b82ad139901ae035890882ef176c2ff83f30002001c1fc8041075a174c21d836102ee24220a5c5ff000e0fcc000836b029607642ee803503f229221b5c0070bfe0fcc000803509c22d541f981f992361d320ecc5ff07e6000400383a5029613842af81f906d617fc1f98007006a2d520a5c14b075607621a4c34909a9052e1e785ab1aea01d40a54197843a147c0cb8a0684c7098c1f88c0f07f2098c22687eb1071098e2408043085e0fc41fe826289030fc41fc84811072113441a448187e20fe4640844d04d2207a23fc3f919021134150447d907e2104543883a87770eec32887f6877709ac1398812839b0e840e683ba88d732dc1a589c488cf0fe41f883ca8893150c25e8205058633b40288afa8417113445840a990ce1134431407d84162bc403e80a8888f228461288a2888b206440e899b104510f6412881918c22072212c42d0e0d0b1e28f89d30dce24d42128a8705820b1c41789bb04e620dc55387f6885726e4375442789da142a210c8250a4e2082208c273102d100e00a8b5e83db03440f6806e859b0cb433088a51a3617e40288c7f152a136410882c3121201dc173824f059902be057806e87db15646b543cb8bf2091a1a0c0bf0019061e0c3823c8337066c1a0821f07962a520efc1df16f10fa600a830915250f460008241129602743e38402832b13bc0ca414987a2052400543e78a7618121efc98b0ba50f762c4858b001508065538bd912da08021e9c01113862ee41e985aa878b145c1e7851887770fec1fc83b18a2e146c1d2838c87430ff41fd806e87330b4c5b8438f886a02dc076438980020232174c2970526050c174437f8ade2e9a1b4c48700150d8e68d835f179a174c21080dc86bf2f3403a8147035209321aec1d1052d06860d0879f09ad)) (q (ReplayFast.packedGroup 6 0x29c2148431058a1a9c45281130e4a1cac229844f06561ab411680bf01820cc431a88ed04a2183c4d08827031e12940dd822f02e205920f5c20b04ee07ac46d42778bbe09e2116cc1712522fca105cc230ad2177c10583bf0685082e01b812d03d7008c09480eb889a07aa01bc0eb006e15a40edc21704e6209a01bc0eb1a1a209401b84e90bbe010c25180e104d22b42094c8b30ad222c201bc0eb03d600dc41281db04e6202201bc0eb03d600dc2b4812883b700dc0758023003a15a410540eb81d617e401b414b917622f42b388be81d7235c46e83ad09c203ac2748889105a010c01b80231172113444d86f501c2065c4234037806e052a0a8c46315e605420a5c14b0f1a23520a5c14b09c20eac11681db07920f4c13b8451115a065c41c43d39186221c0cb884483b70eac0ed83c99056114440f41db8086076c45b844d113203841cb41db80860df422880e103b5052e686838f02960e761d68007073a159c3c643ad8846233a1d5c3ab09d2052e68688dd02960e3a1d5c4e9071e34341d588d7000e1e321d5c4e9071e34342b388cf000e0e7622888ae820b04143e3438f919a236c2b388d486db138425e434f869e18d45b1847286d30dfc4f0895e86c71c445d7809d18822f2a13ecb9502ba2f240e881c50b8a002c62c8a5684071d1c36787230c16080c5c440a5936a283c2fe8a330086038413b80a50caa20f4423895107e220da052c0a511e21c644ef8269104620b41f8843c84ef2064134883284e312141b440a58baa02920eec0f5014d04ce23c81328323050409a80a503ba20ac13a825f04d20f5413e88450076283c4668043110e038400085fd04ee048c3b289ef143e22a2052c141026a1084052827504be09a41ea827d06c600ec507804310fa22ec51981350bfa09dc27c812312a2227a052c421028204d4293827504be09a41ea827d06c600ec50780431102029416081911126038605b843501c22d4a0c8c527118e04d4202800104e217f413b81230322228a052c8c714660934553818f11460cd426586cf12aa24ec052816f180607d44918b4111250296120860d014a2b244494141872e1084139814086c71a4c41d41419012149c402409f813e0504008409f813e0504009436192e615fc5b7434f88ea304a189cb0b027505663878435016e010c07680e113e2034c0ac423982ba02ee0d180a9849a09440a380dc814f029c43180a906da21ba054c0a710c60d8443a80bb0152113c1b140bb814e218c22983628153029c43180bb10c21c3c05440bb814e218c1f180bb062608e421a834f04ce02a43a187c50f0e094c56c88688313059c0c4434f8b5e02a4053886304720c4c1f188171456147410e84350176177c3a187c50f0e1b043118ad90c0a21a412985dd0596054c14d82f08627029c43183e30de21af41a787fb02ae0c4c249434f86a6029c4318435102e010c1898493029e27c41a740bb86a615cc31986e70de21af42b9846d126a2ab442480a908ee0f6c432815701121fea053c0a90e861f143c38405089a115c22d84591a62219c2ff8007004621bc43a80bb10c20f8c0618869014e1b2c4aa86bd0dd2099c12985730c65099e23784b884a70f8c5d685f50b7215d431a82668187138416140bb81522c2c003887507f210143fd80bb123635ea054c0a906c20db412980c310e90db62ff887308a20d8a1b5ca4b12cd0d3e134883084a70d8412985ff06d60d3c433436b87e602a2129c0a904a60d8e1f9886684a721a4437886b10ea11942b785e30e4a277c39386ed08a62ae435680a90e861f143c388171aee08744f484a107e214cc2db886515fe18b409782530b8502a600080a880a72d5c029412d886a174a061c3f310ce21ac4378817043a15bc06187270dda16dc31983d909de1f5c21883230b8d030e2328232814f21cc43088690e861f14061883106c612cc0be8457014e04b21b1c8690e861f1422d80a704cd030e43380c310e610142d783630a3a0ffc014817686c7030c439886710c221a42d784b302de0ffc202802902ee23d42ed8243016608e620887fa814f218443483111062029c28e8ab7102d029e418886110d20c443a187870bba0a6c3f784b10b922d64053866d047105de551863f00ae0e140bb4361800e219c2fc834f88a221ca19bc7a3030a0572189c46907e2219216dc1a302b908660168218828b10140a2429d87f20a7208ac3f3123502c62cb851480df02c40374107820e01ba085c10b00dd02b6056806e8223044403740a3814601ba04ec09d00dd0286050806e8027004c08a40118022045206ec01101b9007e44888630626007a168c26f0789073665a82e704260732166c71f0d8909be078853b0a861822004c07900ea05fc004419d88c60f8c2498451033908ce2f1878919d5085e00e880a81e3150c0ec80f1048d06760ab880e81e3067421a80f0833b067410b421f85ae1eba10bcb4301e202d413741db84e6200a0d5c99b10f503c607883ba833b12d42e940f183b607642a28543033a03c459d821f042e061435887af12de06aa10fc59f0b3a144c00582db052503c616880f0842f0574123416d830a05b210ac431048d074e1f8824681e303c4020819d03b6151429d80330ba6346c25d83a102ba10ec10a836d060e0d3c3c781d2842b087c1e481d399ae31120aec3f702b9) (ReplayFast.packedGroup 6 0x1ea413a877a805f00bc3bf82690ef500be017803101061eb42ff85f900a21e943d887870ade27dc504408381061e442288102820f11443ca410387f21e52041c1030f2a020c22887ac8107020c3d485ff0f4a040c3ca840f005a00c42fc87b112e204ac1bf4103805a00c400387b102061ea42348a508207131406b408391ee286203fc17101322f3203eccb505ce084c03e406183a2072408581030706016a02fc07500ee047c174405d916617fc45a4049866622a2023c05903610116083805a804f1ee40e680270fda082c01387ed0bfe1f9403f808300021f5402e805f008e01840228049077215bc59086e7126a285a041c08307e61f520bbc04301c1020e04187c900ba017c0238061008a012403f83b907e21f4413083bc8107009c3f6820b004e1fb42ff85df010603f43ec408380ba017c0238061008a012403f83b9004e1fb42ff87e50ade2c8437389350dd6277c24a895f13c6063c3e08a210499009e04185d508a2009c3ea408587e20002041c07f04d21ef413987b5141e010c07087cd000211543ea407f839a011c030804900be011402e81770c5601fc368849703e605bc041808503ca13943f280370a3e10ac2da407f83e605bc0bb808300fe021410287c904ea1fa427082170fca00dc11681b5031e136419683591641085e13a87e90bfa00e43de87f10bfe1fb439c8216845b198c5904205840a08b40e687cd01fa177c22682be845b09d438787e8840b09d43f485ff0fda08140b2c4e302ca16ec505420b8bf21fc20f9c1f30482082c0bb82750fd2011c030804900be011402e862b0106021458580b700761f243e687e5006e16dc37586c705561f642708bc2842f11443e280f90fa9082e13987b4840b11643e641f384d21ef20f8c2050a8612f45ab83a3154505de0bb82750fd20796134827304be174c3de87b50f8210dc021829d03c9073613a87e882ef09d43f481cd09ca13a402182690f7a014412f87c103ca0ffc08a83f3170a05dc47a85db185907963ea82730f6a038422687cc839b1fb422887d508b20fcc3e641bb87420c1c1a683cd03e20cfa0afc007027e09b43d9413f839a06ec0af89450eea17f409f852f0e8907360dd87390f4d057e0af81bb8e7206ea0afc15f0baa08d412384350775057e39c808d000e174c275813f0fd625141528739011a1754003824707ea1dd428e8667044629ec3c683f10012057400381cd078a057c0fd8325049a059c26141cd836e05ac50a8284838b000412341bb800e023201fc3170d0600fa0cec49b045e195a0cdcd051a6906564d981cd049903f630280a5814a1f5c1dd40eb903e02be1348838814b13bc1f68195057208f427783ed032a015c3eb8041030a02940cd88ef0ba60d7c5e6842d13e5029627783ed030a065415c80af047d024e102854316ae12f41678321063201e4047815e811b029407584ef01fa02340ce81bb097e071463e80510af2024a0e2c0fd0c0906ee07580fd011a150c302419d89de18142a1896681fb17fc07e8c9881d731f405280eb084a02940758b0b033a1c3c0b8419d81d606ec05240eb814a067403580ea833b02940ce843101d5067641680a501d608ec36d40a5814a1bd20cbc07b0002030c01140fd8bfe03f2052cca5014a226c1c48889014a065c46e83e3011a20b413c88e301de024c03d81c50a3a0ffc014819c838b231444d8a2b0dd61ba413281e5108d06760bb8cd881df138422440a5808610d409680e1033a17fc27585c111c6029466c83f501de127c069864702a1067602180e1025a22240ce88ab105a2374046860507c608740e288cf09ea09bc19a83f3117225c45c987cb0d5e1594347851706ae1bec1858a78838b02340218435033a05741fa82db01de09340698c4d138a0d340e28919196906760ce83f11135067620283f90125065e2ff8c9882a30fd40ae81d102be0f140a8417181760d8a0a1c1430021057e28b8519079e0e320a8c1f3023d03062b280c10576135208fc29305aa0b4c00540fd87e603f2046c08d0c0a226c08f86f5105a235c467849d004600dc1f888ab12e2054450f888882a3235c01b835311ba054432688c482a310d428f815f0476211a08fc89b11ba047c274888907c613844628043105a008c45c87f10ede1ec446b803716f2065c37486f1108e1b6435e805101c2245c18e80a7102206f40df837907e20544455411f994a04b41f88238811b10140468023193103ae0008092806f00dc0758b0b023d00de01b874c82cb06744e8403782ca1754013811f006e05942b284d7034605741be416581d6047c060820b02ca17e40b8420b800e008c47141eb8bf222da0ddcb0b1af10676191815d02ce13020b8c70f048d03ae0b285f901d60594094c007048d03ae0b280070bf203ac43d8451110d03ae01b81650bf204b4003812901d60f8c0b888090fea2004401880f033a14841a286ba82e309cc003881f08a217e44154165818200dc0b2882d025a1b6a0b2c0c10c0a008c0494129823e00dc2b284d5083e174a08fc0eb01820eb408f85f9071d047e07580c10739044e4d3878c81d7030408f88dc8183082c10b80c110b203ac14788a481d7082c13b88db004604a41f880ea8183082c10b85df018209ac56840c1841609dc46d8023025200dc0f5846511a215ec2be82170fca1d8c3d280510ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x212c42e85f90252214c2ff885900f621241fc885f109a0f8c39f884f0b02280c393872908ae116c37686bd04ce094a094c84d08b221743eb819700e1049e0008070823b0a940008294822f06c434a407d80fa258c19e410586221d8207ec143052d036606c827080bb11ac1d04039800201ec01c405382d60ec201cc1d900a633b41b640098012238c07e803900ba00ec4228739024d017600480390002086c02e403980720e5a035c205005d01261da8103151100e66a88117119a0024082803911c60fcc05b860d0e22059c5ec8251049a22a402480bf05822efc39286ad083a01ac1b84117825a00246ae4105820a04b401c800911c6343c09d84f11ab1041642e8313022d00e61cb8009007204b430281c5007604a201cc1050072002427584e103ad041600483f900ba11340824085810a074a07ec0090c0900e608e80fd0072057c09a40fd801203f20afc11d001205943024135801204a607a8127848e01ec439411d824e10c4000811c824f0f7c004c129000e08542e9882b0012333a082c3f11131002609484e9119a13bc461849509e2236c415800911aa04d44f386eb0d8e277c47f81af095d002609484e9020a20ac27784f100123534019c00702be08f41208033024e0b5c600824f0352027c499415f8a6a2b9c12685f10a36145c1d281f68067001c11e8241024e317c67382bd006616740f78a0d0a3104160b8812909e213a446684ef1186125446d882b11aa04d40af89e70dd61b1c257816f048209cc082880e82e304a46a883a107f60fc40b881818bde17c42ce82bf049d05c627484ef09e2087c1e885350302146c5fc851682bf00dc12d4129872e04a4415804301c23532029c1d900a503e607c845101d10546090809e81f303e405380070baa181407a803b01ad044e2348463011a001c07440eb893e0942039c5670efa2ae4039824881d301740f585d5048e207c1348839054202be07080b7086a010c096806986ce103202ec05d014e03d408988b3015e223407482b91005017607580af111a1734089805d00d602342e6811300ba22dc459803b115e01a40a888b080d3207c03488ad0aee080c512885082a3044c459808d007602bc44683f11622057444e81e9125206aa089c5af0c0a02bc089888c828b014413e815d0a96068c09fc1d11819044e40f827304d2200c1558838815f207c057825f10a102be2028247015e03ac0288201054102be03488ad080a023440f85cd12e2044c43d8311028a017459588b1015e01a4456889d0b9a01744a988af103e01440b88a01014e1c440ef80b3013a159447a83090a29044e4b8889d080a02340898247115e173402e856f0bfe207c03488ad0ea604fc41c805104661c14073413f8ade116c105821282272c2c401840500d209ac0b88838811f1b8c25e8373011e26542b0408f897a0dcc1b78545160901a6047883900d20a94150406980d20f2c046408f855e01a404685f9011e074c44e408f84c6223404783230182098c446808f064621ec185823500d202342fe88b30bf222dc4578a110d1625140af811302a2029a060c4e104ed023e131888d011e1384060408f84c6223420782a1115e08d4034808d0bfa22cc2fc88b70fae207c43d8b7f1162002407881510986029c047813f0a2e1ba40f1426380d202342fc8459116d01a61318069116613ac060c12d054101a606085df00d105460788150855f095c4284263848e03060608051014e173402e881f04e6200c3eb817710f6077c2ff85cd00ba00dc2b780ef115d03062ef80c104c617fc07e40c18bfe0abc45784e1059a159401b8a850a860302166c5df12e217fc2e6805d103e178c39386ed16f20b32157c5df12e222742ff85cd00ba15bc40f821d055e0b3607e887a82ff01e403a817e84b3096425f42bf924a093215bc2b70b3a07ea037c06f06be27ca15dc32316790ae65078176856f32cc17342ab82ee08ee218823a845b05540a9822c85530b34534408b80f2164c04542a5816e30ec0ae428f860a227a048c091114909e62a9831f174109de0ae83f103460b820fdc2dd03f509be219840c81cf0944127818f01cd09b64538d2f08c6001c45a41ab835622ba132c12b005d00ae45f85ff1185009e0158027069d01ce013807284a700ac013825284c300ac0138b4a845b00ac013839a8433009c15b4217804e0862109c02b0c75082e01580270c2d03de015802701ed0816015802716c507fe0138ab083e700ac0138ac683cb009c0158a8e800700ac00141cd805618520dac02b0c1d06c60158612825700ac47e410b8056009c47641078056009c31c4103804e00ac31a40838056009c30c40658056009c3174063804e18c2026c027009900c60138610805f009c4d0402d9a4e21c2015c77b005609d43d4402b805e1e74015878b1616020c3bd402b80ca1ec4085879108d200c40858791005a106c357868f00c60d4c015406580c60d4c0858791005a00c4003879508c6105408186ae80c71e9403185fd0f61018e013810b0f2200bc3ce87a50bfe1eb40328063005a1cb4018846908361aac35689450e4a11744db81070f3200ec22f877f03fe184415486e11362160a083c5ff0f5a00bc3ce80390efe04fc05380f9020d042e017879d02161de4044878304be1dea085c2730ef5040e347802a810709cc3bc402f805e) (ReplayFast.packedGroup 6 0x405a8465001f113432d8890801b00ac03d85ff001a003c2b2803700a6006427080890bf20fe4141808d016a11943b487230cce01f459780ad8166068203ec02b014e01c411481b70a6a26bc14240538aca17fc01b895b005626ac1a484d706960fe402981ba80ef009444a400f801a0fc4007807b0bfe02f4006402987f2065a007c00d00f600ac053800f00322c2c2fc808d07f202d4226802590ee077c40d4019801a11fc007c3f1001b01ec2e680fd001a003c00c80bb022a02d40ae80c68033177c006807b0bfe00ac0538b0b028a00643738935004a13841618023006e25c42f44025801a01ec00780190dd61a34585802b028a222c2ff881d10f22294053889f004a1f6c1968029138a15940ef40198bfe2074585887900560514452821d00ce186c2b280370a3a030c28b8535005208f4500813d0009003e006881d04be01c2006c13f001e091c09f800d1902003c0cb400d827e2c2c2ff801d001e02d4089802b014e17342fc808d001a01c4141878900360c5419587230e520bec19680bf0032032406586670d7a00ec0a780e500ee24241d782ef089e08a452c828502c606c407b81b9020d01de585800f016a17e4046813f081e00ac0068283065602fc08985ff003a029c3c487290d7a00ec0a780e50e46199c18a832d00e20b8c244814f0056029c17084d50b321eec0a680f305de296201dc493089a31ea006c5f9011a04fc2078b0b0bfe00ac00780b51402010c0148037174e003439280bf0d5a09441278a7f034a32d4173832d19c217444844029961600ac0778711016602b447a830907d22d5c67b400f881e00ac003803b018a2c2c007860500460a7403e80430ba23384036400f800e00ec3028113000e023401580a70f121c9c37687250d5a04fc20780c5161600ec01180c307fe104c20b8029065a02fc021800f0ba22b7c076807701660d4447a863e801f0cf4011801d16160b844c989ab09aa069c1d485991922147400740c5800e0234089802b014e04543c487230cce1c9435686a3027e001c046843f022600ac053807113f611644a08417018a115c22d8009003603240a18023100a13840f8413f827e05160ac8312827f103c11c874c80df1c440378bcc826b00ac0ee4123800e0f2a08ec08503b6010c091811d0056029c09a88190fea0f8c0ab8467011a15bc50487290d7a124c23081f9000205cc4a141358086048c08e802b014e173413987fd026a119c0b241358ade077a08ec823010a09a4139883d100e047427a8660810b17fc04240c18bf2030207cc43109de0aea028c5f900a100ae07c802b0011029612385ff014904a61f980b4824b001c0c44051800e03c2015c05100560a7c038411b889a206a07ec5f902c901ee07c8008805701ec1f9802b0bf203c2030c16b00c229c2078c0b501831144004402b80f600ac0ae4067903a21e45bc88a48057062400480510bfe01ec0158b1107e2030437f806703a20b4409a855c80cf00242ff8037195e17fc04683a70e4a277c39386ed190e019c134843c80e709cc3fe402b805601ec0c4800900a217fc05a8073028a00dc1f880f1003a02a2078c977011a0d041284073805606240048051011a02d407e846500e622ec078882281fb049408d88f3031903c600485ff119200dc16388c680e700ac0c4800900a2023405a85ff025203c408d8125030e1c8c4aa87270dda1b6403d840501fa204c41388210e6e15bc4a788250a3e0aa40398b2a81e31c9c37687230db201442ee80f10a9604fa0c3c2b5051a027c12a412983d20e9a07ec02b0312002402880fd06ba046c09240fd8312002402885ff011a0e9c39187270db21bb407882b501fa0a64160826908f903f603d83f1030d03c651985ff0bba295407e402b8312002402885ff016a023403d818f034605ac58883f101e2047c0f481290e461c9c28e89030cd21bb4532835d049603cc22183750a3615946ab80e71a5200aa08fc0090bfe023401b83a7190a320c223872706d21bb418d40f1831201ec00483f1091205ac0b381a3002a17fc07886ff180a169419485db0aae047c1f5839107ad03c603d80f102ba074409440c1806a03020c4c451016904d609a85ac80f701ec0c48246832f113405a413585a604d20c4c07b016a01442268d54830f28cc01185f912e217fc2e68165074e1c8c36c87270dda057407e816b0516093207ec5ff006e008c2ee851d01fa06dc283875111a103f607e829282e3029c4384165811a238208cc119139600ba0afc25113662f320adc005185a061a08bc11706f5054611381b081d703ac5c7834709b9050e24c821681d3047c030c151053101160e781c900c2002c1c08387008902d607480b5116904d6106821107320a4c0a882548263054414940b584ea207a01ac323006a103409a84e3026210c42cd408f8f66237a01ac3230ab6138c26081310312274417289670812023c01a8143016a09345a181fb02b5050e27189670646156c260813103122744204808f05ca01041b58372811f0c8c2a885bd016a171a01ac4090646138c4b3808f006a155c0208b4e811f102427183230262023c02087d70b3504d627182db054504c6191815d030a1302094c5190a2e32cc1e787ba824f15b40854071998204c403883f310a204ec11d845110b901c64268127109a01c442684591616)) (q (ReplayFast.packedGroup 6 0xc417980fb050209fc085801d003e0ebc0028069015a09e2015c66908ca15ec2be84ff08a600c408580fb0885007e294852b0062125c14282870a0606fc0e080fb01ee042c186832f05f900760b28171058a125c02a8223003a199c14285010bd900760b2817100271c8c353400b894e01b42fd8084800f002c0038013006e01b42e78a3300661c0c38487010da625f409780bf12ae0944127818f03f60b5c1d7801d0296358200ec97d172204bc33484630a3e14cc298866b118e21b404a8339033a114c07f8008802701b4003800b006623443b188a50122232445f85290a56173c38187090e0219a4369897d172204bc19c80bf04a2093c0c782d7195a21bc27f819d0011001e0038013042230da009c0b305ba17dc009830104a9004e0cf83a0800f00ac05c80070a3a004c01983f10039004e0c082710bee07ec05e85148017007c05c80130bf602740cc80b9003e004c005825d0139002e28f80b9003e004c04e87210172007c009800b013a07ec2d082dd0bf60b7c0198c11066e017406385cf0e161af438486ed03f60ebc019808f011619e443b84630926054c05d409d8bf601dc03980330a3e011419b808280db01dc039851f0089002e4b18013003e002c0ae806c81171134019406d806617ec00ec44d003900de451851f113d007616c8894801702e400580130a3a00cc19b81370bf600740ad806d1a0a093c61a849f03da17dc6088309006e1e4c598401d803a17dc180824e81071134030401d81721474009800b00660cdc09b801d099e093200ec4bd060602841274013803e02e405885f100ba004c00e8190808f114c017401d85be17c416e81fb00660a94608813701d6092c041809d068e005c00e40138be20b7c16e81fb002614740198141182203041e3808b008e0e5a045c4df0de6022a023c51d008e030c22a8081015e0572061c307034613440ae809d01be0c9c62f823e8183137400b82db072e011c2e78703128a11542eb8cf28017036459989db1896002a058c01f049a069400e858d0bee02c406084d50292093a060c4df028102c60cd82ad09be0642057c16d030a130c613840a808f01dc2908072803f02e428e85970056011c16b801f12920072023c5970a2e02c40158033003a0c2406081fb015e011c12640c1816202f61c08aa2817714942918155045a00c409340b9949a015205ac8e700ea097c03d40b397b2083c553401f9452007a008c43f002102be21f838c815b10fc1c940a9822202d2053c1090169029608780b481470e2c05a409f870a02d204cc33d0169024e1fc80b4802b005412c403f85ea00fa010c02104c1023e0bd80788003000456e408d800209b2016c001005902260008af4810b00041ea4083800230c203fc00115b501f6000843880f70004414407980021d9a03bc00111a501d6000885a80e7000446c40718002180a037c00111bd01a6000888480cf000445340618002225a02ac0011085014e000880c80a30004465404580022302020c00109f500ee60a8207020500e61038218805717ec003c001000e023c00380b508a21eda012c0cd0672073432740238002001c047401385ae001c0118075004a095423d82090526004c14c4025804601e416b800701d2072c1d08023000e01e416b80e9041a00e2011c00705ae008c0128291005604c201cc17f185d00de18184c280570a440ea8055013d00960308c008027048400980a280470b5c127401f8a2e011428a401d8002182200cc0830dc9003e0008606801b0004509400981ee110a000c051026a003401180010bfe283c01c81c48003008c01280190046003401287d7001e28cc00e802b014e000405a801f08b200242fc808d08ca006c0388201023e0e9c0c7872504a2093435680bf05822b3c147401f801a000405a8023004a1f5c0078037003a00ac053801f05b2206c2fc808d08ca0baa012c00f006e008c00e800d0056029c01c8001016a113412385f9004a023201cc177004500ce00380b4804701ec3a6800d191a003c01180b50bf202342328033001a17fc01b802b014e1e2439287270d5a277c376811d087a019c5c980728067003401986ff00020292019c00d0066201c0068273104500ce01c80b5089a00ca01cc00d01ad00ce3a68c810862174c27880c1001e00dc0068a330056023423282330e4a277c264818f04a209340a383f101ba01ba007c00f0e9a0034019800103fa00e400680330002003c1e58001016a00ac053808d08ca11343ff8895058a055c176803a807300340198001001e091c01c80410002280403f4041805613bc0494039801e00cc0068001048e00ac1f785f902be036c0ca80988067003c006802b007210c402083f101f2014c2e9806f09e202a40b3816b033e090411e80b912020adc12780dd196617e40194053801e1d3201cc3f10072003c006874d0bfe0cdc27a806f0ba610244cb80a88073003406b80f0801f02bc0074019816e10d4096806901c1003e091800f0fae0a9401c8247001e003404682a50fae00ac05385ff003a0064448856f00ed006600787d7054a00e40cb400f801a00ac00c800f01ae014c15580ad140223d45b6835f05ee0932029c0af048d003e006800f0c0a283c09d81c4801f00ac0068019011a17fc155801d000202d44b8800e803300ac046800d04020214302801d0556) (ReplayFast.packedGroup 6 0x24fc41a844f001500662e7801900761c0449a8029117a299c45d40298062103c380893500760064002800f0b5e28cc01780350e8200a446381c70ebe116c3c487090da61c3438182450bce30541b0802b00ca041c41f86530c9e09ac0d68101019e07cc04b817d03620c3c5f340318e0224d401d8019000a003c2d78a33005e00d43a08029118e071c38586bd12fa1c0c12288a3162e00f44cd8457182a19ac02480950926055c10c40298e161af422d8701126a1c0c4aa824514ce179c2f18c150eb60b04102803f005200c441e403f926a178c2bd8a670eb63054103845b12fa255445080411abd00d62e786210e0100be4498d3f112100662e7803b00321c0449a87890bce21a4160893f149900662e7803f012600ec38084c5001e16bc01788a3126a178c1038c1507820062017c7031276116c38089350f1225542f385e3182a0b041028a4d092e250449f881710ca115c01a802f02f212ba020c66b08ae025401a8219133e055c0248492807f00ec00288930126173c002888b111e1c0c380870b12aa24d44be86bd0f12178c60b895d10c60b0449f8835040a15ec24b874b098a1cd408c841310361ddc0f28c6b00960d5401f403b88ca024c01c4031935a00c201cc469178100d6234852b007200ba018c735005d004647a801100b22a8a015c005058200a41b2401191ea004200cc0190b0500a6553806a804f316412a4021844a0542002c005003a0014526401f81ea05c2005c00b0e6a011a009c013014a0f7200bc2c5183e1d02003cd090e81001600b861d000a02dc010801707c2007c00385fb0bc209d440e881708d22622010c31f04dd001e05a8005066e02dc38880410566183402c8c030a6a005c0b78057049a003c0fd800711ea0f12003c2351466001c4e38720800b005c0028b410c39005e05a8337002e02fc015860d168207d46018250802f005c03d827300a602dc5a084330325005e00b807b0bf601cc0348045016a09cc02080530c1a2d040fa818b07e20acc0338051066a125450d841903661abc1f18a76802f00840b2812906560b04162893f02e1004e05380130f2e02a2009c0a30a29004628a809f00b5003626f833b002e24bc04382ff068e30f2005c207004d0026004801102c90026004800d00c2002c00980550bbe011428e844d001e2aec011c185013100560468a9a801701dc0058051093a18f43928a69006e299a006c00900ee00340288001002a1c944ef849d008a177c28e800f189e01a41f883b700cd0036006806f0012011419b8055006a177c00784df04ee095c03a402187e2019a006c5df0019005603f8a668017002c0154011810600ca005c009008a14740058061002a0084019801108a201ba008c02300660b5c0ae8c0502ce05a42ee825505320ad406980108043002c030802907e20082014c00b00c20024022851d189e003a010c067002a002c030816500fe0024022807700d22a7c0108050804705c4111833700a9008600784df04ed005600580610012011403a822100aa0cdc0118070801700a4005400d8baa01c2005c00b01160592005c0e308b2002c02a800900de023428e800d0e4a1e243138170801b01bc04680670a3a1ab420b8627017e0e7c2ef806f011a10140228171058a1e240ad872b08b6188c006804500f201cc010842703c2079c03e804312f20bc2005c00900de0234033804500ee01e428e82350446116c0b880310d3200ec03985fb02ca0e7c00580150e4a1a8c3568413076602ac1aa835a802b01cc0338c1512ba178c10382c10002012426f8abb06a6005467f400b8442089c11181710bf60594005808d00ce113413385dd17f6013435687250bc6000426f8099084e0052026c227044a088403c8413082e033432581b506620ce4034805106420432005c0670d721adc3568935078204cc005403b8a4a148c017403184420234033845b044e01bc004807700620a9c0f0852500e600ec2fd8164807700e433a803b0596054c178403b8c920334102866e807324d41e0803a806301e42268033001a0e7c010c04d0dbe14e2005c067011a00e420b400980ba00c400480770016059425380850a5614a40318091044a089c04787250d4608dc22d8021080d023e03c81ff011d024628e84a7010a00c40b8862700a9023e2f2857d182a0f0c085406382e2059425380770582018c49f805480c701e4112822705960b240f9857b08da178c39186d908b6018c01786650256070c1bb890c80d70ac45e98949013614d4121405d801211340048077001605942958529092e01e40498067011a18f43928c1708b601ac2f1403180160594018808d08ca024a018c077001600240188497148e0592018c05d02ca000413d802d1412113439286ad006e059400080510056059401880e680db01e4033898108b60ce41324031817e0354018405d84f600b40b2844d00ba1c9435680370126026403381a31a0100ae015805280bb1e2401bc093011900c65678066801301840048128805709cc03d401f85622d02004c4a7010a018400481710a3a189c00ec055002709a403d400980160594009800b02ca0b14253808500ee147433380090a0611042ee829b051100260058165058a119403c80770a5214ac01585eb0e4a1b64334866704f6129c042806d092e147428781bf0382114c00484430bba))) (q (q (ReplayFast.packedGroup 4 0x24005800d02e203d40b28171058a01dc00a8051000212745c487250e461b6428381c1037a005402882c500c218f41188457012601b200ac02315ed003605a800700ee059400780050012018403c800b0052015400680510002024c24e8067011a005409c87250e461a8435686d90826141419c80210d2a115c1bd400d81260032003c007002f00142268080800f001c12e400d8a9a003457b40078bc2024c526800b003200a400780070e4a09d401c86ad0a9a17743fc8444800f005c003400d93fa137c04c81a3030605a44e184d7001a0f940134029801e002c2a686268033003c57b80231499002e005800500c2113400c401d800a020a00cc00b02ca00640008051011201dc002800900c2024c03c8067011a005402781390d42025439287230d5a1b6422b84130e62141419c8161022d0066014800b011201dc0028009012600740338165008a0014030800f00321c9439186c70d5a18f436c8413065a00ac082806909ce270c04c402b865a05940028061159e02542628079001e01d4016822b0562041403482f909ce143428281b70aca2f4c02f8c5709b500a6005803680331e242f38171058224fa005c5e10b9e0064002800b089a223a005c01900760014005844d1125002e2268701126a1e242f382c10e062554002874b10c6) (ReplayFast.packedGroup 3 0xb142f387290d7a1c94028807900ce18f44c089830d4208c4117833900061a7405582670926055c2f387250d5a014403c80670c7a260420b8231045e0092009c00f000214f4551400b801605d2006c00f000214f400c8001001e14f40098014801700440b2800f000200340b880450016014424a80750036009e01b80118bc22934007800104ea009c000800f0a7a173c38089350021009e0108816802328242b28aa300ae0042011c53d0b0a145400380f4804314f400980150033027c5e48098802b2fec1ae8098801b14f4313400b801e0004004c53d0b0a2d44003c09f15450006003800500c21134003800f000a)) (q (ReplayFast.packedGroup 2 0xca001c001002e00ca000c001000a020c13a8001000a046a000c0010006003c00680070022007a003c53d03e2001c3aa40038002003c008804500060154013802102e2088c0b282c50012034402840098042008c0b840038022003c000800b004205c4122804502ca16bc0048051092a00dc00983950126) (ReplayFast.packedGroup 1 0x30002000c13a8004800300040374005800220aa001c12500e200060018001003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448728 : (runProg 6 (evenMask 217) (s2448728,get4 s2448728 0) p2448728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h44 h46 h48 h52 h58 h59 h61 h84 h105 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448728 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4022,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1122 7),(R u121 (R u105 Z2109 105) 121),(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4108,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1445,Z2422,Z3641⟩,⟨(R Z604 u5 5),(R u65 Z1673 65),Z2704,Z3858⟩,⟨Z876,Z1881,Z2824,Z3948⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4041 u84 84),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 Z1220 57),(R u105 Z2200 105),Z3337⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z4126,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u32 Z1484 32),(R u57 Z2503 57),Z3708⟩,⟨(R u70 Z667 70),Z1731,Z2755,Z3881⟩,⟨Z937,(R u70 Z1935 70),Z2849,Z3969⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4059,(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R u46 Z2285 46),Z3410⟩,⟨⟨Z478,Z4150,Z478,Z478⟩,Z1534,(R (R Z2591 u113 113) u122 122),Z3764⟩,⟨(R u71 Z723 71),Z1775,Z2783,Z3910⟩,⟨Z1022,(R u7 Z1977 7),(R u128 Z2896 128),Z3985⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4078,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 (R u28 Z1381 28) 32),Z2382,Z3509⟩,⟨⟨Z526,Z4166,Z526,Z526⟩,(R Z1581 u96 96),Z2675,Z3820⟩,⟨(R u1 Z809 1),Z1830,Z2803,Z3930⟩,⟨(R u6 Z1073 6),(R u48 Z2025 48),Z3231,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1148 71),(R u105 Z2147 105),(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4112,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1452 u61 61),(R Z2429 u112 112),Z3652⟩,⟨Z616,(R u105 (R u65 Z1684 65) 105),Z2723,Z3862⟩,⟨(R Z892 u84 84),Z1892,Z2835,Z3952⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4045 u84 84),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1229 57),Z2252,Z3372⟩,⟨⟨Z437,Z4130,Z437,Z437⟩,(R u32 Z1494 32),Z2551,Z3716⟩,⟨(R Z682 u110 110),Z1743,Z2759,Z3885⟩,⟨(R Z947 u84 84),(R u70 Z1947 70),Z2855,Z3973⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4063,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1333,(R u105 Z2320 105),Z3422⟩,⟨⟨Z490,Z4154,Z490,Z490⟩,(R u32 Z1543 32),(R (R Z2616 u52 52) u59 59),Z3780⟩,⟨(R u71 Z730 71),Z1786,Z2787,Z3916⟩,⟨Z1039,(R u71 Z1993 71),(R u57 Z2927 57),Z3991⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4083,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 (R u28 Z1386 28) 32),(R u48 Z2388 48),Z3557⟩,⟨(R Z574 u92 92),(R Z1585 u96 96),Z2681,Z3827⟩,⟨(R u65 Z824 65),Z1846,Z2808,Z3934⟩,⟨Z1079,Z2049,(R (R Z3235 u61 61) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4031,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),Z2188,Z3320⟩,⟨⟨(R u1 Z370 1),Z4117,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1468,(R u48 (R u46 Z2437 46) 48),Z3658⟩,⟨Z625,Z1707,Z2729,Z3868⟩,⟨Z902,(R Z1903 u69 69),Z2839,Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4049,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1235 57),Z2263,Z3378⟩,⟨⟨Z457,Z4135,Z457,Z457⟩,Z1514,(R (R Z2565 u52 52) u58 58),Z3722⟩,⟨(R u7 Z697 7),Z1748,Z2765,Z3900⟩,⟨Z957,(R u7 Z1962 7),(R (R Z2880 u52 52) u64 64),Z3977⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4068,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R u48 (R u46 Z2332 46) 48),Z3445⟩,⟨⟨Z503,Z4158,Z503,Z503⟩,Z1550,Z2630,Z3787⟩,⟨(R u48 Z746 48),Z1798,Z2792,Z3920⟩,⟨Z1048,(R u71 Z2002 71),(R u128 Z3095 128),Z3995⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4087,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u28 Z1390 28),Z2394,Z3596⟩,⟨(R Z579 u92 92),(R (R u32 Z1611 32) u64 64),Z2690,Z3831⟩,⟨Z846,Z1850,Z2813,Z3938⟩,⟨(R u70 Z1093 70),(R u121 (R u105 Z2093 105) 121),(R u128 Z3246 128),Z4013⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4036 u84 84),Z35,Z35⟩,(R u32 Z1174 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3328⟩,⟨⟨(R u65 Z396 65),Z4121,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2496 57),Z3689⟩,⟨(R u46 (R u6 Z648 6) 46),Z1722,(R (R Z2751 u113 113) u125 125),Z3876⟩,⟨Z913,(R u6 Z1915 6),Z2844,Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1294 u58 58),(R Z2270 u112 112),Z3385⟩,⟨⟨Z466,Z4139,Z466,Z466⟩,Z1526,Z2583,Z3760⟩,⟨(R u71 Z714 71),Z1760,Z2779,(R Z3906 u84 84)⟩,⟨Z1006,(R u7 Z1971 7),(R (R Z2885 u52 52) u64 64),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4073,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u28 Z1377 28),(R u48 (R u46 Z2341 46) 48),Z3495⟩,⟨⟨Z516,Z4162,Z516,Z516⟩,Z1575,(R (R Z2644 u113 113) u123 123),Z3803⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z1824 u44 44) u52 52),Z2797,Z3926⟩,⟨Z1057,Z2011,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4001⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4103,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u28 Z1395 28),Z2401,Z3620⟩,⟨Z593,(R u1 Z1653 1),(R Z2698 u84 84),Z3837⟩,⟨Z858,Z1866,Z2818,Z3943⟩,⟨(R u70 Z1103 70),(R u121 (R u105 Z2102 105) 121),(R u128 Z3291 128),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4023,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1127 7),(R u105 Z2112 105),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4109,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1449,Z2424,Z3642⟩,⟨Z609,(R u105 (R u65 Z1675 65) 105),Z2710,Z3859⟩,⟨Z878,Z1884,Z2829,Z3949⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4042 u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u57 Z1223 57),(R u105 Z2209 105),Z3339⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z4127,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u32 Z1485 32),(R u57 Z2505 57),Z3710⟩,⟨(R u70 Z670 70),Z1733,Z2756,Z3882⟩,⟨Z939,(R u70 Z1938 70),Z2850,Z3970⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4060,(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2302 u41 41) u61 61),Z3412⟩,⟨⟨Z481,Z4151,Z481,Z481⟩,(R u32 Z1535 32),(R (R Z2592 u113 113) u122 122),Z3775⟩,⟨(R u71 Z726 71),Z1778,Z2784,Z3911⟩,⟨(R Z1025 u5 5),(R u7 Z1978 7),(R u128 Z2902 128),Z3986⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4079,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u32 (R u28 Z1382 28) 32),(R u48 Z2383 48),Z3515⟩,⟨⟨Z527,Z4167,Z527,Z527⟩,(R Z1582 u96 96),Z2676,Z3823⟩,⟨(R u1 Z811 1),Z1835,Z2805,Z3931⟩,⟨(R u6 Z1074 6),(R u48 Z2028 48),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1150 71),(R u105 Z2152 105),Z3317⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4113,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1456,(R Z2430 u112 112),Z3653⟩,⟨Z618,Z1693,(R Z2724 u61 61),Z3863⟩,⟨(R Z894 u84 84),Z1895,Z2836,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4046 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1231 57),Z2253,Z3373⟩,⟨⟨Z442,Z4131,Z442,Z442⟩,Z1499,Z2560,Z3718⟩,⟨Z686,Z1744,Z2760,Z3886⟩,⟨(R Z949 u84 84),(R u70 Z1950 70),Z2856,Z3974⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4065,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1365,(R (R Z2326 u110 110) u125 125),Z3424⟩,⟨⟨Z493,Z4155,Z493,Z493⟩,(R u32 Z1544 32),(R (R Z2618 u52 52) u59 59),Z3782⟩,⟨(R u71 Z732 71),Z1789,Z2788,Z3917⟩,⟨Z1041,(R u71 Z1994 71),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3992⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4084,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 (R u28 Z1387 28) 32),(R u48 Z2389 48),Z3559⟩,⟨Z575,(R u32 Z1589 32),Z2684,Z3828⟩,⟨(R u65 Z830 65),Z1847,Z2809,Z3935⟩,⟨(R u70 Z1086 70),(R Z2061 u112 112),(R (R Z3236 u59 59) u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4032 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3321⟩,⟨⟨(R u1 Z379 1),Z4118,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1476 u89 89) u125 125),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3661⟩,⟨(R Z627 u69 69),Z1710,Z2730,Z3873⟩,⟨Z905,(R Z1904 u69 69),Z2840,Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4051,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1237,Z2264,Z3380⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,Z1516,(R (R Z2567 u52 52) u58 58),Z3735⟩,⟨(R u7 Z703 7),Z1751,Z2766,Z3902⟩,⟨(R u28 Z959 28),(R u7 Z1965 7),(R (R Z2881 u52 52) u64 64),Z3978⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4070,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1373 u92 92) u123 123),(R u48 (R u46 Z2333 46) 48),Z3446⟩,⟨⟨Z506,Z4159,Z506,Z506⟩,Z1571,Z2639,Z3789⟩,⟨(R u48 (R u32 Z749 32) 48),Z1799,Z2793,Z3921⟩,⟨(R Z1051 u69 69),(R u71 Z2003 71),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3996⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4088,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 (R u28 Z1392 28) 32),Z2396,Z3613⟩,⟨Z580,Z1640,(R Z2695 u84 84),Z3832⟩,⟨Z849,Z1851,Z2814,Z3939⟩,⟨(R u70 Z1097 70),(R u121 (R u105 Z2096 105) 121),(R u128 Z3247 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4037 u84 84),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u32 Z1178 32),(R (R Z2195 u44 44) u59 59),Z3331⟩,⟨⟨(R u65 Z399 65),Z4122,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1481,(R u57 Z2497 57),Z3690⟩,⟨(R u46 (R u6 Z653 6) 46),Z1725,(R (R Z2752 u113 113) u125 125),Z3877⟩,⟨Z916,(R u46 (R u6 Z1923 6) 46),Z2845,Z3966⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,Z1312,(R Z2271 u112 112),Z3386⟩,⟨⟨Z469,Z4147,Z469,Z469⟩,(R Z1528 u96 96),Z2586,Z3761⟩,⟨(R u71 Z717 71),Z1763,Z2780,Z3907⟩,⟨Z1011,(R u7 Z1973 7),(R u128 Z2887 128),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4074,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u28 Z1378 28),(R u48 (R u46 Z2342 46) 48),Z3496⟩,⟨⟨Z519,Z4163,Z519,Z519⟩,Z1576,(R Z2645 u123 123),Z3805⟩,⟨(R (R Z791 u96 96) u112 112),(R (R Z1825 u44 44) u52 52),Z2800,Z3927⟩,⟨(R u6 Z1060 6),(R u48 Z2016 48),(R u128 Z3199 128),Z4002⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4104,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1428,Z2419,Z3625⟩,⟨Z596,(R u1 Z1656 1),(R Z2699 u84 84),Z3839⟩,⟨Z860,(R Z1874 u5 5),Z2820,(R Z3945 u84 84)⟩,⟨Z1110,(R u121 (R u105 Z2104 105) 121),(R u128 Z3292 128),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4025,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1129 7),Z2117,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4110,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1450 u61 61),Z2425,Z3645⟩,⟨Z610,(R u65 Z1679 65),(R Z2721 u61 61),Z3860⟩,⟨Z880,Z1886,Z2833,Z3950⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4043 u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 Z1225 57),Z2214,Z3341⟩,⟨⟨Z421,Z4128,Z421,Z421⟩,Z1488,(R u57 Z2506 57),Z3712⟩,⟨(R u70 Z673 70),Z1736,Z2757,Z3883⟩,⟨Z942,(R u70 Z1941 70),Z2853,Z3971⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4061,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1322,(R u105 Z2313 105),Z3413⟩,⟨⟨Z484,Z4152,Z484,Z484⟩,(R u32 Z1538 32),Z2594,Z3776⟩,⟨(R u71 Z727 71),Z1780,Z2785,Z3912⟩,⟨Z1035,(R u71 Z1988 71),(R u128 Z2903 128),Z3987⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4080,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u28 Z1384 28),(R u48 Z2385 48),Z3524⟩,⟨Z555,(R Z1583 u96 96),Z2678,Z3825⟩,⟨Z814,Z1839,Z2806,Z3932⟩,⟨(R u6 Z1076 6),Z2034,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1152 71),(R (R Z2169 u110 110) u122 122),Z3318⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4114,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1457,(R Z2431 u112 112),Z3654⟩,⟨Z619,Z1696,(R Z2725 u61 61),Z3864⟩,⟨(R Z897 u84 84),(R Z1900 u69 69),Z2837,Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4047 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1232 57),Z2257,Z3375⟩,⟨⟨Z450,Z4133,Z450,Z450⟩,Z1512,(R (R Z2562 u52 52) u58 58),Z3719⟩,⟨(R u7 Z694 7),Z1746,Z2762,Z3895⟩,⟨Z952,(R Z1952 u110 110),Z2857,Z3975⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4066,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R u48 (R u46 Z2330 46) 48),Z3425⟩,⟨⟨Z495,Z4156,Z495,Z495⟩,Z1547,(R (R Z2619 u52 52) u59 59),Z3784⟩,⟨Z735,Z1794,Z2790,Z3918⟩,⟨Z1043,(R u71 Z1997 71),Z3052,Z3993⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4085,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 (R u28 Z1388 28) 32),(R u48 Z2390 48),Z3569⟩,⟨(R Z577 u92 92),(R u32 Z1595 32),Z2685,Z3829⟩,⟨(R (R Z840 u89 89) u113 113),Z1848,Z2810,Z3936⟩,⟨(R u70 Z1089 70),(R Z2062 u112 112),(R (R Z3237 u59 59) u61 61),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4033 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1158,(R (R Z2192 u41 41) u44 44),Z3323⟩,⟨⟨(R u1 Z382 1),Z4119,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2490 57),Z3665⟩,⟨(R Z628 u69 69),Z1715,(R (R Z2747 u113 113) u125 125),Z3874⟩,⟨Z907,Z1905,Z2841,Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1269,Z2265,Z3382⟩,⟨⟨Z460,Z4137,Z460,Z460⟩,Z1517,Z2579,Z3756⟩,⟨(R u7 Z706 7),Z1754,Z2770,Z3903⟩,⟨(R Z974 u52 52),(R u7 Z1967 7),(R Z2882 u52 52),Z3979⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4071,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1374 u89 89) u123 123),(R u46 Z2335 46),Z3467⟩,⟨⟨Z510,Z4160,Z510,Z510⟩,Z1572,(R (R Z2641 u113 113) u123 123),Z3791⟩,⟨(R u48 (R u32 Z755 32) 48),Z1800,Z2794,Z3922⟩,⟨(R Z1053 u69 69),(R u71 Z2004 71),Z3158,Z3997⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4089,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 (R u28 Z1393 28) 32),Z2398,Z3614⟩,⟨Z586,(R u1 Z1644 1),(R Z2696 u84 84),Z3833⟩,⟨Z852,Z1852,Z2815,Z3940⟩,⟨(R u70 Z1100 70),(R u121 (R u105 Z2098 105) 121),Z3257,(R Z4015 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4038 u84 84),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u32 Z1181 32),(R (R Z2196 u41 41) u59 59),Z3333⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z4123,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u32 Z1482 32),(R u57 Z2499 57),Z3696⟩,⟨(R u70 Z661 70),Z1727,Z2753,Z3879⟩,⟨Z919,(R u6 Z1924 6),Z2846,Z3967⟩⟩,⟨⟨⟨Z161,Z4057,Z161,Z161⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R Z2272 u112 112),Z3388⟩,⟨⟨Z472,Z4148,Z472,Z472⟩,(R Z1531 u96 96),(R (R Z2588 u113 113) u122 122),Z3762⟩,⟨(R u71 Z720 71),Z1768,Z2781,Z3908⟩,⟨Z1013,(R u7 Z1974 7),Z2888,Z3983⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4075,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u28 Z1379 28),(R u48 (R u46 Z2343 46) 48),Z3500⟩,⟨⟨Z522,Z4164,Z522,Z522⟩,Z1578,(R (R Z2646 u113 113) u123 123),Z3806⟩,⟨(R u1 Z795 1),Z1827,Z2801,Z3928⟩,⟨(R u6 Z1069 6),(R u48 Z2019 48),(R (R (R Z3209 u110 110) u122 122) u125 125),Z4003⟩⟩,⟨⟨⟨Z315,Z4106,Z315,Z315⟩,Z1429,Z2420,Z3632⟩,⟨Z599,(R Z1661 u41 41),Z2700,Z3840⟩,⟨Z863,(R Z1875 u5 5),Z2821,(R Z3946 u84 84)⟩,⟨(R u7 Z1116 7),(R u121 (R u105 Z2106 105) 121),(R u128 Z3295 128),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1130 7),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4111,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1451 u61 61),Z2427,Z3651⟩,⟨Z612,(R u105 (R u65 Z1681 65) 105),(R Z2722 u61 61),Z3861⟩,⟨Z889,Z1890,Z2834,Z3951⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4044 u84 84),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1226 57),(R Z2221 u123 123),Z3351⟩,⟨⟨Z431,Z4129,Z431,Z431⟩,(R u32 Z1492 32),Z2541,Z3713⟩,⟨(R u70 Z676 70),Z1741,Z2758,Z3884⟩,⟨(R Z945 u84 84),(R u70 Z1944 70),Z2854,Z3972⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4062,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u28 Z1330 28),(R u105 Z2315 105),Z3417⟩,⟨⟨Z487,Z4153,Z487,Z487⟩,(R u32 Z1541 32),(R (R Z2615 u52 52) u59 59),Z3778⟩,⟨(R u71 Z729 71),Z1784,Z2786,Z3915⟩,⟨Z1037,(R u71 Z1991 71),Z2908,Z3988⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4081,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u28 Z1385 28),(R u48 Z2387 48),Z3531⟩,⟨Z557,(R Z1584 u96 96),Z2679,Z3826⟩,⟨(R u65 Z821 65),Z1841,Z2807,Z3933⟩,⟨(R u6 Z1077 6),Z2038,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4030,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1153 71),Z2170,Z3319⟩,⟨⟨Z368,Z4116,Z368,Z368⟩,Z1462,(R Z2433 u112 112),Z3656⟩,⟨Z622,Z1701,(R Z2726 u61 61),Z3866⟩,⟨Z898,(R Z1901 u69 69),Z2838,Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1234 57),Z2259,Z3376⟩,⟨⟨Z453,Z4134,Z453,Z453⟩,Z1513,(R (R Z2563 u52 52) u58 58),Z3721⟩,⟨(R u7 Z695 7),Z1747,Z2764,Z3896⟩,⟨(R u28 Z953 28),Z1958,Z2859,Z3976⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4067,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R u48 (R u46 Z2331 46) 48),Z3427⟩,⟨⟨Z499,Z4157,Z499,Z499⟩,Z1549,Z2627,Z3786⟩,⟨Z739,Z1796,Z2791,Z3919⟩,⟨Z1045,(R u71 Z2000 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3994⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4086,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u28 Z1389 28),(R u48 Z2392 48),Z3591⟩,⟨(R Z578 u92 92),(R u32 (R u28 Z1599 28) 32),Z2687,Z3830⟩,⟨Z845,Z1849,Z2811,Z3937⟩,⟨(R u70 Z1091 70),(R Z2063 u112 112),(R u128 Z3245 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4034 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1172 32),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3327⟩,⟨⟨(R Z391 u41 41),Z4120,(R Z391 u41 41),(R Z391 u41 41)⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2493 57),Z3670⟩,⟨(R u46 (R u6 Z642 6) 46),Z1716,(R (R Z2748 u113 113) u125 125),Z3875⟩,⟨Z911,(R u6 Z1912 6),Z2843,Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4053,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z1272 28),Z2269,Z3384⟩,⟨⟨Z463,Z4138,Z463,Z463⟩,Z1525,Z2580,Z3758⟩,⟨Z709,Z1758,Z2771,(R Z3905 u84 84)⟩,⟨Z1004,(R u7 Z1968 7),(R (R Z2884 u52 52) u64 64),Z3980⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4072,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 (R u28 Z1376 28) 32),(R u48 (R u46 Z2340 46) 48),Z3486⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,Z1573,(R (R Z2642 u113 113) u123 123),Z3801⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1820 u44 44) u52 52),Z2796,Z3925⟩,⟨(R Z1054 u69 69),Z2005,(R u46 Z3178 46),Z3998⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4102,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 (R u28 Z1394 28) 32),Z2399,Z3619⟩,⟨Z590,(R u1 Z1647 1),(R Z2697 u84 84),Z3835⟩,⟨Z854,Z1864,Z2817,Z3942⟩,⟨(R u70 Z1102 70),(R u121 (R u105 Z2100 105) 121),(R (R Z3263 u123 123) u125 125),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4039 u84 84),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1210 u84 84) u96 96),(R u105 Z2198 105),Z3335⟩,⟨⟨(R u65 Z405 65),Z4125,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1483 32),(R u57 Z2502 57),Z3707⟩,⟨(R u70 Z664 70),Z1730,Z2754,Z3880⟩,⟨Z935,(R u46 (R u6 Z1925 6) 46),Z2847,Z3968⟩⟩,⟨⟨⟨Z162,Z4058,Z162,Z162⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2276,Z3390⟩,⟨⟨Z474,Z4149,Z474,Z474⟩,(R Z1533 u96 96),(R (R Z2589 u113 113) u122 122),Z3763⟩,⟨(R u71 Z721 71),Z1769,Z2782,Z3909⟩,⟨Z1019,(R u7 Z1976 7),(R u128 Z2890 128),Z3984⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4076,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 (R u28 Z1380 28) 32),(R u48 (R u46 Z2345 46) 48),Z3505⟩,⟨⟨Z524,Z4165,Z524,Z524⟩,Z1579,Z2674,Z3817⟩,⟨(R u1 Z804 1),Z1828,Z2802,Z3929⟩,⟨(R u6 Z1071 6),Z2023,Z3211,Z4004⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4107,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1436,Z2421,Z3633⟩,⟨(R Z602 u5 5),(R u65 Z1670 65),Z2703,Z3854⟩,⟨Z866,Z1880,Z2823,Z3947⟩,⟨(R u7 Z1118 7),(R u121 (R u105 Z2107 105) 121),(R u128 Z3301 128),Z4021⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448728 ok2448728)
