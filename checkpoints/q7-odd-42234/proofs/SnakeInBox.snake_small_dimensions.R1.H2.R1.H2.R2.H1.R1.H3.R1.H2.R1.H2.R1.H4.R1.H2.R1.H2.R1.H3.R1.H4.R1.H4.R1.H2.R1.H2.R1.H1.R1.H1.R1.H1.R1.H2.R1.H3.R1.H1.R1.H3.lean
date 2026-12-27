import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445818464107210014896) (lf 155653) (lf 155653)) (node (lf 1026919682161262724) (lf 3482023) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9445602264933595545776) (lf 16913350780) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 14564368585)) (node (node (lf 647175) (lf 1157563658807279808) (lf 647175) (lf 647175)) (node (lf 11879686309) (lf 1916933) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 9298154428528259072156)) (node (node (lf 12282159251) (lf 3457321) (lf 12282159251) (lf 12282159251)) (node (lf 103916265447573) (lf 15301640209) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 6913024035)) (node (node (lf 8117414157133615939732) (lf 3457357) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860061) (lf 136351925076026) (lf 68723570860061) (lf 68723570860061)) (lf 8855446076609772716176) (lf 68726792429645))) (node (node (node (lf 1597587) (lf 141303956185305) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 3187075) (lf 127005875364007) (lf 127005875364007)) (lf 13356277955) (lf 14967087323)) (node (node (lf 139273) (lf 3514795) (lf 139273) (lf 139273)) (node (lf 7449600047) (lf 12214255623) (lf 7449600047) (lf 7449600047)) (lf 12101424440460528091144) (lf 105784551419033653416149022)) (node (node (lf 10805747849) (lf 3522869) (lf 10805747849) (lf 10805747849)) (node (lf 11437260579666835947542) (lf 13422362664) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8707854109071898132676) (lf 129757943210180)) (node (node (lf 10671579287) (lf 3490135) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472877) (lf 123158724870216) (lf 139101174472877) (lf 139101174472877)) (lf 1531274456545771588) (lf 139104127590605))) (node (node (node (lf 581639) (lf 2072701) (lf 581639) (lf 581639)) (node (lf 10920688686960707141640) (lf 57349) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97926681115943859833552900) (lf 68725718605853)) (node (node (lf 3422773267) (lf 3293455) (lf 3422773267) (lf 3422773267)) (node (lf 11215841098488869093392) (lf 15301640199) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7969930299079227113608) (lf 1585320401457348640)) (node (node (lf 10404224882845128286226) (lf 3522875) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279136297) (lf 117659824472116) (lf 66524279136297) (lf 66524279136297)) (lf 16040730831) (lf 131407277777063)) (node (node (lf 123708011454621) (lf 3440993) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691405495) (lf 119861129461846) (lf 106115691405495) (lf 106115691405495)) (lf 52232641470535) (lf 132507192090799))) (node (node (node (lf 630829) (lf 210014103650366) (lf 630829) (lf 630829)) (node (lf 1053944579064430763) (lf 1572869) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1630279) (lf 121510733455565)) (node (node (lf 12147925139) (lf 3490077) (lf 12147925139) (lf 12147925139)) (node (lf 3959840803) (lf 12214255633) (lf 3959840803) (lf 3959840803)) (lf 129206375243971) (lf 141302345474257)) (node (node (lf 4093911069) (lf 3342661) (lf 4093911069) (lf 4093911069)) (node (lf 1531963) (lf 125356540198966) (lf 1531963) (lf 1531963)) (lf 101553310987325458780586000) (lf 136904835899593)) (node (node (lf 29139809902627) (lf 3424615) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115691389089) (lf 126458870415456) (lf 106115691389089) (lf 106115691389089)) (lf 999917878962077846) (lf 1657386792661942320)))) (node (node (node (node (lf 548871) (lf 9445818463007429755056) (lf 548871) (lf 548871)) (node (lf 56627600613411) (lf 3424627) (lf 56627600613411) (lf 56627600613411)) (lf 9445602263833815416992) (lf 16711950553)) (node (node (lf 9961593105864873607174) (lf 3195139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218149) (lf 16643981317) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 6510338139)) (node (node (lf 14429905047) (lf 3195179) (lf 14429905047) (lf 14429905047)) (node (lf 103366442524836) (lf 1916945) (lf 103366442524836) (lf 103366442524836)) (lf 7315628109) (lf 59930162520101)) (node (node (lf 4228128799) (lf 3342673) (lf 4228128799) (lf 4228128799)) (node (lf 11658900734477227884572) (lf 14362869846) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 5704933395) (lf 132507057873125))) (node (node (node (lf 73733) (lf 140754200363192) (lf 73733) (lf 73733)) (node (lf 1035927981531652230) (lf 3416479) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1613893) (lf 14967070875)) (node (node (lf 1187977) (lf 3211529) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 1572871) (lf 16040468655) (lf 16040468655)) (lf 114912455614661) (lf 123710025162959)) (node (node (lf 12416458889) (lf 3473719) (lf 12416458889) (lf 12416458889)) (node (lf 105015777091751) (lf 15033172008) (lf 105015777091751) (lf 105015777091751)) (lf 6376005711) (lf 1062977070777794724)) (node (node (lf 14966579351) (lf 3440987) (lf 14966579351) (lf 14966579351)) (node (lf 9298023808194401697964) (lf 131954818023496) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1531274456545656852) (lf 9298240007368015970476))) (node (node (node (lf 1630343) (lf 208915598639164) (lf 1630343) (lf 1630343)) (node (lf 32438613270563) (lf 139269) (lf 32438613270563) (lf 32438613270563)) (lf 117111747289283) (lf 68725987057741)) (node (node (lf 10403094675) (lf 3178773) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 1916935) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443753096) (lf 123710025212113)) (node (node (lf 120407194837147) (lf 3309885) (lf 120407194837147) (lf 120407194837147)) (node (lf 1405189058262908968) (lf 126455917625396) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 14966972615) (lf 130857454854310)) (node (node (lf 2617548835) (lf 3162467) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372703) (lf 15705227350) (lf 106115691372703) (lf 106115691372703)) (lf 1540282755446358086) (lf 131407411994799))) (node (node (node (lf 1679505) (lf 141304224751841) (lf 1679505) (lf 1679505)) (node (lf 3020251173) (lf 14227767301) (lf 3020251173) (lf 3020251173)) (lf 56630151028807) (lf 139103053766813)) (node (node (lf 117110136283283) (lf 3178789) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579221) (lf 1572881) (lf 31339638579221) (lf 31339638579221)) (lf 129207314800843) (lf 123709622460577)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (node (lf 34638576115739) (lf 136351656640566) (lf 34638576115739) (lf 34638576115739)) (lf 132505178595533) (lf 1080992019110461640)) (node (node (lf 55528357437477) (lf 3178861) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744801) (lf 138553498501216) (lf 141300197744801) (lf 141300197744801)) (lf 136903762043093) (lf 132507192074449)))) (node (node (node (node (lf 9518817198302440767492) (lf 203416228479026) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 3252619) (lf 56628003266595) (lf 56628003266595)) (lf 5570601027) (lf 52233044189211)) (node (node (lf 1302663) (lf 3260675) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 139271) (lf 3288719399) (lf 3288719399)) (lf 8486466157489704943750) (lf 6510338079)) (node (node (lf 118209782210711) (lf 3178801) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777897163456660) (lf 16643981329) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 1603340847750594596)) (node (node (lf 6375596059) (lf 3424597) (lf 6375596059) (lf 6375596059)) (node (lf 139101174472891) (lf 15436611686) (lf 139101174472891) (lf 139101174472891)) (lf 6107586627) (lf 139104127639781))) (node (node (node (lf 1122437) (lf 1153058409375531192) (lf 1122437) (lf 1122437)) (node (lf 31339370061863) (lf 3539325) (lf 31339370061863) (lf 31339370061863)) (lf 55530505150531) (lf 53332555817045)) (node (node (lf 1204243) (lf 3244301) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 14227767303) (lf 12819226791) (lf 12819226791)) (lf 119311039013063) (lf 1008928926708973774)) (node (node (lf 972878684649324680) (lf 3211577) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 104465954168998) (lf 16107044904) (lf 104465954168998) (lf 104465954168998)) (lf 7449731147) (lf 56631493189671)) (node (node (lf 1297054836638056464) (lf 3277149) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 9298023808193998979228) (lf 119860995244116) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 121510330671253) (lf 62129856897071))) (node (node (node (lf 900799099506311300) (lf 16980484285) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361732267) (lf 327685) (lf 129204361732267) (lf 129204361732267)) (lf 125907840344261) (lf 105180088500219139439820828)) (node (node (lf 29139004465171) (lf 3162391) (lf 29139004465171) (lf 29139004465171)) (node (lf 1080969475564880016) (lf 16643981319) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 50033081278531) (lf 141302345490649)) (node (node (lf 837756402579759250) (lf 3277119) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526455) (lf 138550545711156) (lf 12953526455) (lf 12953526455)) (lf 1712209) (lf 132506789404901)) (node (node (lf 3422871587) (lf 3375461) (lf 3422871587) (lf 3422871587)) (node (lf 864796144299327646) (lf 123159932829786) (lf 864796144299327646) (lf 864796144299327646)) (lf 12617996332616565440534) (lf 1080995317645164718))) (node (node (node (lf 1679517) (lf 141304224555201) (lf 1679517) (lf 1679517)) (node (lf 4094042157) (lf 14630469637) (lf 4094042157) (lf 4094042157)) (lf 98530627489893313900199942) (lf 139103322218701)) (node (node (lf 117110136348821) (lf 3162407) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538930286629) (lf 14227767313) (lf 33538930286629) (lf 33538930286629)) (lf 1053962173398221003) (lf 9445746397716005191840)) (node (node (lf 12684861595) (lf 3457353) (lf 12684861595) (lf 12684861595)) (node (lf 11584825526706189451290) (lf 116560715481146) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123709085556937) (lf 16040960235)) (node (node (lf 88255274378863047984037892) (lf 3211631) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557105825) (lf 136354743648356) (lf 106115557105825) (lf 106115557105825)) (lf 15101272279) (lf 141303419347177)))) (node (node (node (node (lf 1204359) (lf 25233924152) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 3449251) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6644359235) (lf 12765570287955625000986)) (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 327687) (lf 4228243499) (lf 4228243499)) (lf 44535120453641) (lf 6376087631)) (node (node (lf 12416376981) (lf 3391797) (lf 12416376981) (lf 12416376981)) (node (lf 34638307680279) (lf 12080021544) (lf 34638307680279) (lf 34638307680279)) (lf 15906513101) (lf 130307766132933)) (node (node (lf 10805829787) (lf 3359063) (lf 10805829787) (lf 10805829787)) (node (lf 139100906021021) (lf 16913006716) (lf 139100906021021) (lf 139100906021021)) (lf 51132995625029) (lf 132507057823949))) (node (node (node (lf 1105927) (lf 1925339) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 3441023) (lf 26940786647049) (lf 26940786647049)) (lf 55531042054213) (lf 51133398294605)) (node (node (lf 5570207763) (lf 3162383) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 14630469639) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 1004422578034032798)) (node (node (lf 32437539397651) (lf 3359035) (lf 32437539397651) (lf 32437539397651)) (node (lf 104465886920854) (lf 102266661453876) (lf 104465886920854) (lf 104465886920854)) (lf 100949364644900102929465414) (lf 1612345298024710182)) (node (node (lf 15100813471) (lf 3318163) (lf 15100813471) (lf 15100813471)) (node (lf 4228341791) (lf 15705210964) (lf 4228341791) (lf 4228341791)) (lf 118761551593620) (lf 7449927727))) (node (node (node (lf 237573) (lf 7449862207) (lf 237573) (lf 237573)) (node (lf 129204361715875) (lf 12214255621) (lf 129204361715875) (lf 129204361715875)) (lf 8412634141899923931268) (lf 123709890978005)) (node (node (lf 10182836931262867980292) (lf 3162395) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 327697) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 141302345490593)) (node (node (lf 1946378261) (lf 3457347) (lf 1946378261) (lf 1946378261)) (node (lf 136902151184565) (lf 116560447045686) (lf 136902151184565) (lf 136902151184565)) (lf 53331750395977) (lf 132506789404873)) (node (node (lf 11476967587) (lf 3506533) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421881) (lf 131956025983066) (lf 106115691421881) (lf 106115691421881)) (lf 122609976533143) (lf 62129856946225))) (node (node (node (lf 385041) (lf 141303419248833) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 15301640197) (lf 7315365933) (lf 7315365933)) (lf 127007083520195) (lf 9298167940976811344076)) (node (node (lf 47832447049751) (lf 3326247) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363464596172608782356) (lf 14630469649) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5167996997) (lf 6913040483)) (node (node (lf 14832378013) (lf 3195211) (lf 14832378013) (lf 14832378013)) (node (lf 33539064504365) (lf 125356808634426) (lf 33539064504365) (lf 33539064504365)) (lf 8265082710607389065360) (lf 62129722662989)) (node (node (lf 125906229436579) (lf 3375473) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695665) (lf 136354877866086) (lf 141300197695665) (lf 141300197695665)) (lf 123709622493385) (lf 141303419314385))))) (node (node (node (node (node (lf 286725) (lf 8892402629997261095088) (lf 286725) (lf 286725)) (node (lf 1026919682631049348) (lf 3506545) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 9445602264933595545760) (lf 136355548954736) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16711885013)) (node (node (lf 385055) (lf 1157561459784024256) (lf 385055) (lf 385055)) (node (lf 12685025453) (lf 1917061) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 9298167940976408625308)) (node (node (lf 14429642899) (lf 3506473) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 15302008932) (lf 101716973625493) (lf 101716973625493)) (lf 7315529805) (lf 13060754226330580041762)) (node (node (lf 1302559) (lf 3457359) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 138550948364346) (lf 68723570810925) (lf 68723570810925)) (lf 5839167571) (lf 68726792429613))) (node (node (node (lf 1597603) (lf 141303956185273) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 3219847) (lf 819750800901554310) (lf 819750800901554310)) (lf 13624713411) (lf 14832853195)) (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 12214919222) (lf 11879702699) (lf 11879702699)) (lf 1477220814650114056) (lf 123710025195735)) (node (node (lf 12416458901) (lf 3359031) (lf 12416458901) (lf 12416458901)) (node (lf 11437233557518980268054) (lf 14227767336) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1695823) (lf 129757943210148)) (node (node (lf 12819095707) (lf 3539287) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472861) (lf 125357748158536) (lf 139101174472861) (lf 139101174472861)) (lf 1531274456545771540) (lf 139104127590573))) (node (node (node (lf 1122439) (lf 68726792364093) (lf 1122439) (lf 1122439)) (node (lf 10920724715757726105608) (lf 1105925) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 112713432342723) (lf 53332555767885)) (node (node (lf 5570256915) (lf 3326223) (lf 5570256915) (lf 5570256915)) (node (lf 11216124826914795126800) (lf 15301927012) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8560226109437932765320) (lf 12986944728738600452128)) (node (node (lf 10404368998033204142098) (lf 3178813) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279119913) (lf 119858847760436) (lf 66524279119913) (lf 66524279119913)) (lf 13893198023) (lf 128108608413863)) (node (node (lf 15101075617) (lf 3473761) (lf 15101075617) (lf 15101075617)) (node (lf 106115691405487) (lf 123159664394326) (lf 106115691405487) (lf 106115691405487)) (lf 52232641470487) (lf 132507192058063))) (node (node (node (lf 9887797121271134814212) (lf 210014103650366) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944578930204834) (lf 1572997) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 47833655337027) (lf 139103053766869)) (node (node (lf 14295408787) (lf 3178785) (lf 14295408787) (lf 14295408787)) (node (lf 3959840787) (lf 12215001142) (lf 3959840787) (lf 3959840787)) (lf 129207314784459) (lf 123709890896033)) (node (node (lf 6241394717) (lf 3162439) (lf 6241394717) (lf 6241394717)) (node (lf 34638710399027) (lf 126456051843126) (lf 34638710399027) (lf 34638710399027)) (lf 101553901283135817486237712) (lf 136905372803273)) (node (node (lf 55528088969251) (lf 3457383) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197744825) (lf 15705309280) (lf 141300197744825) (lf 141300197744825)) (lf 122060220711062) (lf 1657386792527724592)))) (node (node (node (node (lf 286739) (lf 811091) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 3473779) (lf 30239724216359) (lf 30239724216359)) (lf 1597507) (lf 16711885001)) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 15906349229) (lf 16644087928) (lf 15906349229) (lf 15906349229)) (lf 8486430125394151096454) (lf 6510338135)) (node (node (lf 100615985488019) (lf 3244331) (lf 100615985488019) (lf 100615985488019)) (node (lf 103366442524820) (lf 1917073) (lf 103366442524820) (lf 103366442524820)) (lf 100344827939109294114947140) (lf 55531981545509)) (node (node (lf 6375612447) (lf 3277139) (lf 6375612447) (lf 6375612447)) (node (lf 106115557187765) (lf 14631305306) (lf 106115557187765) (lf 106115557187765)) (lf 6107619411) (lf 139104396091627))) (node (node (node (lf 172037) (lf 140754200232120) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 3441021) (lf 26940786663461) (lf 26940786663461)) (lf 46734143692867) (lf 14698504347)) (node (node (lf 1319057) (lf 3227913) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 1572999) (lf 11745452199) (lf 11745452199)) (lf 119310502125765) (lf 123710025162911)) (node (node (lf 828750302433935496) (lf 3506487) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015777091735) (lf 15301640232) (lf 105015777091735) (lf 105015777091735)) (lf 7449747535) (lf 1892455)) (node (node (lf 14966841503) (lf 3490139) (lf 14966841503) (lf 14966841503)) (node (lf 9298023808194401697948) (lf 136352864600136) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 121510599237829) (lf 1957999))) (node (node (node (lf 1122313) (lf 1711436585126035516) (lf 1122313) (lf 1122313)) (node (lf 32438747488291) (lf 1187845) (lf 32438747488291) (lf 32438747488291)) (lf 125907840311491) (lf 68725987057693)) (node (node (lf 10403111059) (lf 3195157) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 1917063) (lf 132504104607917) (lf 132504104607917)) (lf 1663051) (lf 141302345490653)) (node (node (lf 102814874558611) (lf 3162431) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719541) (lf 15704948788) (lf 106115288719541) (lf 106115288719541)) (lf 16040714439) (lf 1071984270166769830)) (node (node (lf 2885984291) (lf 3195235) (lf 2885984291) (lf 2885984291)) (node (lf 105015911309487) (lf 131955757547606) (lf 105015911309487) (lf 105015911309487)) (lf 1540282755446358038) (lf 1080995317913796814))) (node (node (node (lf 1417349) (lf 141304224751809) (lf 1417349) (lf 1417349)) (node (lf 4094009387) (lf 14228168788) (lf 4094009387) (lf 4094009387)) (lf 56630687899719) (lf 123709890928845)) (node (node (lf 12147990677) (lf 3195173) (lf 12147990677) (lf 12147990677)) (node (lf 33538661834789) (lf 1573009) (lf 33538661834789) (lf 33538661834789)) (lf 129207314768067) (lf 141302345441441)) (node (node (lf 85837127663781805736280084) (lf 3375433) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11584834534455804051498) (lf 138550679928886) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123709085573321) (lf 1117020816129425608)) (node (node (lf 55528894308389) (lf 3309933) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171377) (lf 126459138850916) (lf 106115557171377) (lf 106115557171377)) (lf 14564384981) (lf 132507192074417)))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 3375481) (lf 56628540137507) (lf 56628540137507)) (lf 6644342851) (lf 51133398278171)) (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 1187847) (lf 4228259887) (lf 4228259887)) (lf 1646665) (lf 52232909938767)) (node (node (lf 7896026205551422750854) (lf 3211569) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 16644186232) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 1603336999258325028)) (node (node (lf 4228112407) (lf 3473749) (lf 4228112407) (lf 4228112407)) (node (lf 103916399665325) (lf 1917120) (lf 103916399665325) (lf 103916399665325)) (lf 6107586579) (lf 130307900350669))) (node (node (node (lf 1220741) (lf 2072811) (lf 1220741) (lf 1220741)) (node (lf 26940786663433) (lf 3359103) (lf 26940786663433) (lf 26940786663433)) (lf 55531042021443) (lf 53332555817037)) (node (node (lf 1543675923) (lf 3260685) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 14228185172) (lf 16040452263) (lf 16040452263)) (lf 128107132035271) (lf 1008928926708973726)) (node (node (lf 972878685320429704) (lf 3227961) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 104465954168982) (lf 16643981352) (lf 104465954168982) (lf 104465954168982)) (lf 6375989319) (lf 61029808136231)) (node (node (lf 10805829789) (lf 3342685) (lf 10805829789) (lf 10805829789)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (lf 120960776315076) (lf 7584211023))) (node (node (node (lf 237585) (lf 16980353213) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 1089576) (lf 102815948431523) (lf 102815948431523)) (lf 125908377215173) (lf 105181121531399715726917660)) (node (node (lf 46731190509587) (lf 3211543) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080969475564863632) (lf 16644104312) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1486230763086635074) (lf 123710025179297)) (node (node (lf 981871590655615122) (lf 3309887) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136902151184567) (lf 102266795671606) (lf 136902151184567) (lf 136902151184567)) (lf 53331750412361) (lf 136904835916005)) (node (node (lf 6644097059) (lf 3391845) (lf 6644097059) (lf 6644097059)) (node (lf 864796144299262110) (lf 125358956118106) (lf 864796144299262110) (lf 864796144299262110)) (lf 122610110881991) (lf 1076488969238724782))) (node (node (node (lf 1679533) (lf 141303956250849) (lf 1679533) (lf 1679533)) (node (lf 7315267629) (lf 14630821978) (lf 7315267629) (lf 7315267629)) (lf 98531217785703672605851654) (lf 139103322218653)) (node (node (lf 7822230220957683957892) (lf 3211559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638464533) (lf 14228267092) (lf 31339638464533) (lf 31339638464533)) (lf 1053962173263995074) (lf 9445746397716005126304)) (node (node (lf 14832345243) (lf 3490121) (lf 14832345243) (lf 14832345243)) (node (lf 11584834533905444192282) (lf 117660227125306) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 132505178579145) (lf 1071986469458493610)) (node (node (lf 88255274414894044026257412) (lf 3285391) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 138553766936676) (lf 141300197728433) (lf 141300197728433)) (lf 136903762043081) (lf 132507057856689)))) (node (node (node (node (lf 1335431) (lf 25233924152) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 3473785) (lf 100617059360931) (lf 100617059360931)) (lf 5570650179) (lf 12765570287955624935450)) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 1105960) (lf 7449468971) (lf 7449468971)) (lf 44535120437257) (lf 6376087583)) (node (node (lf 14563860629) (lf 3424565) (lf 14563860629) (lf 14563860629)) (node (lf 30239992635415) (lf 12214255656) (lf 30239992635415) (lf 30239992635415)) (lf 14832738501) (lf 130307766132901)) (node (node (lf 10805829783) (lf 3408215) (lf 10805829783) (lf 10805829783)) (node (lf 106115557138605) (lf 116561655005256) (lf 106115557138605) (lf 106115557138605)) (lf 51132995624981) (lf 132507057823917))) (node (node (node (lf 73735) (lf 1925307) (lf 73735) (lf 73735)) (node (lf 31338833158153) (lf 3473791) (lf 31338833158153) (lf 31338833158153)) (lf 55531042086981) (lf 68725718605909)) (node (node (lf 1812127763) (lf 3211535) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688749) (lf 14630838362) (lf 62125695688749) (lf 62125695688749)) (lf 128107668906181) (lf 1843297)) (node (node (lf 50031738724379) (lf 3391803) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 12886376500) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 1612349146650951718)) (node (node (lf 123708011454623) (lf 3342687) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228309039) (lf 131955623329876) (lf 4228309039) (lf 4228309039)) (lf 120960574849172) (lf 13503521126143398363182))) (node (node (node (lf 368645) (lf 25636487262) (lf 368645) (lf 368645)) (node (lf 129205167022243) (lf 12214902838) (lf 129205167022243) (lf 129205167022243)) (lf 8412670170696942895236) (lf 123709890977997)) (node (node (lf 10182981046450943836164) (lf 3195163) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557187603) (lf 1187880) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 123709890961617)) (node (node (lf 4093878299) (lf 3178821) (lf 4093878299) (lf 4093878299)) (node (lf 16711622837) (lf 117659958689846) (lf 16711622837) (lf 16711622837)) (lf 62127843418185) (lf 136904835915977)) (node (node (lf 11476983971) (lf 3539301) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421873) (lf 136354072559706) (lf 106115691421873) (lf 106115691421873)) (lf 122060287959238) (lf 1657386792662171728))) (node (node (node (lf 647185) (lf 1157563659344281824) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 15301910628) (lf 11879686315) (lf 11879686315)) (lf 118211393167559) (lf 8265136760400524181660)) (node (node (lf 10256632915856606773254) (lf 3375401) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11363446580124630417428) (lf 14630920282) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755211) (lf 6778806339)) (node (node (lf 12684861589) (lf 3244363) (lf 12684861589) (lf 12684861589)) (node (lf 33539064504349) (lf 126456320278586) (lf 33539064504349) (lf 33539064504349)) (lf 8855378520966094717072) (lf 62129722662957)) (node (node (lf 125906229502117) (lf 3408241) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695649) (lf 138553901154406) (lf 141300197695649) (lf 141300197695649)) (lf 136904298930389) (lf 141303419314353))))) (node (node (node (node (node (lf 155655) (lf 9445818464107209818288) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 3359091) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595480224) (lf 138554572243056) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 136904298930377)) (node (node (lf 647199) (lf 3162371) (lf 647199) (lf 647199)) (node (lf 15906250925) (lf 16107044869) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 1826911)) (node (node (lf 12282224791) (lf 3522857) (lf 12282224791) (lf 12282224791)) (node (lf 103915996881045) (lf 15435874321) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 1876069)) (node (node (lf 2214846491) (lf 3178833) (lf 2214846491) (lf 2214846491)) (node (lf 68723570810909) (lf 13423345736) (lf 68723570810909) (lf 68723570810909)) (lf 6107603027) (lf 13429734148748914294828))) (node (node (node (lf 873787397950718084) (lf 136904835801273) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035923583015338118) (lf 3375485) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13624729795) (lf 14832853147)) (node (node (lf 401425) (lf 3383707) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 12482723847) (lf 11879702695) (lf 11879702695)) (lf 1477224663142154248) (lf 123710025195727)) (node (node (lf 14563942549) (lf 3408183) (lf 14563942549) (lf 14563942549)) (node (lf 11437260579666835849238) (lf 14362001448) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436465227) (lf 127558718357668)) (node (node (lf 14966579355) (lf 3359067) (lf 14966579355) (lf 14966579355)) (node (lf 139100905971885) (lf 126457259802696) (lf 139100905971885) (lf 139100905971885)) (lf 1531270608053633044) (lf 9298240007368016167116))) (node (node (node (lf 1237127) (lf 208915598770268) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218145800) (lf 1089543) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 117111478853827) (lf 68725987057749)) (node (node (lf 82814444134824463330082835) (lf 3490067) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124826914660876304) (lf 15435874311) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 8560262138234951729288) (lf 1585320401457250336)) (node (node (lf 87421711769747) (lf 3195197) (lf 87421711769747) (lf 87421711769747)) (node (lf 1405154423445291048) (lf 123157382692916) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 14966972619) (lf 131407143297191)) (node (node (lf 8265006124671624773776) (lf 3490145) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691405471) (lf 125358687682646) (lf 106115691405471) (lf 106115691405471)) (lf 47834326425623) (lf 132507192058031))) (node (node (node (lf 1286289) (lf 210014103650366) (lf 1286289) (lf 1286289)) (node (lf 1053944579064422562) (lf 13422362629) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56629748359235) (lf 121510733455517)) (node (node (lf 99516339626131) (lf 3211553) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 12482723857) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 141302345474209)) (node (node (lf 4093878293) (lf 3211591) (lf 4093878293) (lf 4093878293)) (node (lf 34638710399003) (lf 15704965174) (lf 34638710399003) (lf 34638710399003)) (lf 101553901350691461298487312) (lf 9150666052579048063176)) (node (node (lf 55528894275619) (lf 3506535) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691323553) (lf 131956428636256) (lf 106115691323553) (lf 106115691323553)) (lf 123709622509781) (lf 141303419363565)))) (node (node (node (node (lf 548883) (lf 811059) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 3506547) (lf 56628003282983) (lf 56628003282983)) (lf 4765294659) (lf 9150593986187843240136)) (node (node (lf 1433745) (lf 3227907) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486564) (lf 16912449541) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466154191170060422) (lf 53332690001951)) (node (node (lf 118208171532435) (lf 3260715) (lf 118208171532435) (lf 118208171532435)) (node (lf 101167217803412) (lf 16107044881) (lf 101167217803412) (lf 101167217803412)) (lf 14027432139) (lf 59930162274341)) (node (node (lf 2080595991) (lf 3375445) (lf 2080595991) (lf 2080595991)) (node (lf 106115557187757) (lf 15033958496) (lf 106115557187757) (lf 106115557187757)) (lf 5839151171) (lf 132507057873101))) (node (node (node (lf 303109) (lf 136904768684216) (lf 303109) (lf 303109)) (node (lf 31338833174565) (lf 3473789) (lf 31338833174565) (lf 31338833174565)) (lf 55530236715075) (lf 999920078253801626)) (node (node (lf 1450129) (lf 3178765) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 13422362631) (lf 12819226795) (lf 12819226795)) (lf 128106595147973) (lf 122610245099727)) (node (node (lf 972865490509791368) (lf 3522871) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 101717107859607) (lf 15435874344) (lf 101717107859607) (lf 101717107859607)) (lf 5302214727) (lf 61029808365639)) (node (node (lf 8191210140627843104918) (lf 3195229) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401632412) (lf 138551887888456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 121510599237781) (lf 7584211047))) (node (node (node (lf 9740061023700435124228) (lf 1711436585126035516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1342097980676988962) (lf 1089553) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125908377182403) (lf 68725718556749)) (node (node (lf 84672462880915) (lf 3227925) (lf 84672462880915) (lf 84672462880915)) (node (lf 864788446912544912) (lf 16107044871) (lf 864788446912544912) (lf 864788446912544912)) (lf 50033081294923) (lf 123710025212065)) (node (node (lf 102815008776339) (lf 3211583) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416639157) (lf 131953475846196) (lf 12416639157) (lf 12416639157)) (lf 16040845519) (lf 127558852591782)) (node (node (lf 6644080675) (lf 3228003) (lf 6644080675) (lf 6644080675)) (node (lf 105015911309471) (lf 136353804124246) (lf 105015911309471) (lf 105015911309471)) (lf 1540278906820018198) (lf 1080995317913796782))) (node (node (node (lf 1679493) (lf 141304224686305) (lf 1679493) (lf 1679493)) (node (lf 7315234859) (lf 14362001413) (lf 7315234859) (lf 7315234859)) (lf 56630687883331) (lf 139103322218709)) (node (node (lf 14295474325) (lf 3227941) (lf 14295474325) (lf 14295474325)) (node (lf 33538661834773) (lf 13422362641) (lf 33538661834773) (lf 33538661834773)) (lf 981897982156300482) (lf 9445746397716005191888)) (node (node (lf 10805813403) (lf 3408201) (lf 10805813403) (lf 10805813403)) (node (lf 11584834534455804051482) (lf 12886425658) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132505178595529) (lf 1117024664621465800)) (node (node (lf 55528894341157) (lf 3342701) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171361) (lf 15705342052) (lf 106115557171361) (lf 106115557171361)) (lf 123709622509769) (lf 141303419363537)))) (node (node (node (node (lf 1335429) (lf 3080313) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 3408249) (lf 56628540203047) (lf 56628540203047)) (lf 5033746499) (lf 51133398212635)) (node (node (lf 1695879) (lf 3293443) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 1105937) (lf 7449485359) (lf 7449485359)) (lf 44535120453701) (lf 6376087639)) (node (node (lf 10805764245) (lf 3309873) (lf 10805764245) (lf 10805764245)) (node (lf 34638441930775) (lf 16912449553) (lf 34638441930775) (lf 34638441930775)) (lf 14027432133) (lf 13134568224772871192612)) (node (node (lf 6375596055) (lf 3490133) (lf 6375596055) (lf 6375596055)) (node (lf 103916399665309) (lf 16107700336) (lf 103916399665309) (lf 103916399665309)) (lf 102157552558725185994768402) (lf 130307900350637))) (node (node (node (lf 1351813) (lf 2072795) (lf 1351813) (lf 1351813)) (node (lf 31338833174537) (lf 3383707) (lf 31338833174537) (lf 31338833174537)) (lf 46734412161093) (lf 68725987057755)) (node (node (lf 1812111379) (lf 3293453) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 14362001415) (lf 16040583343) (lf 16040583343)) (lf 128106595147913) (lf 1008928926708908190)) (node (node (lf 972878685320413320) (lf 3277113) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 101167352037526) (lf 16912449576) (lf 101167352037526) (lf 101167352037526)) (lf 7449731143) (lf 1612349146651181126)) (node (node (lf 106113677910173) (lf 3211615) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341815) (lf 125358553464916) (lf 4228341815) (lf 4228341815)) (lf 990910679573102740) (lf 7584210991))) (node (node (node (lf 368657) (lf 141304224522429) (lf 368657) (lf 368657)) (node (lf 129204227498147) (lf 12080021509) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 105181121517887267174711324)) (node (node (lf 46732801122323) (lf 3227927) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 16912449543) (lf 3691421747) (lf 3691421747)) (lf 1486237360290627659) (lf 141302345490641)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 12886392886) (lf 16711622839) (lf 16711622839)) (lf 62127843434569) (lf 128108608659657)) (node (node (lf 6644129827) (lf 3424613) (lf 6644129827) (lf 6644129827)) (node (lf 864796144030826654) (lf 126458467762266) (lf 864796144030826654) (lf 864796144030826654)) (lf 122610110881943) (lf 1974385))) (node (node (node (lf 918828892453732484) (lf 141303956250817) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 15033171973) (lf 4094009381) (lf 4094009381)) (lf 98531217821735768159698950) (lf 139103053717709)) (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 14362001425) (lf 33538661720085) (lf 33538661720085)) (lf 1679437) (lf 9445746397715736690848)) (node (node (lf 10805813397) (lf 3539273) (lf 10805813397) (lf 10805813397)) (node (lf 855787295844155546) (lf 119859250413626) (lf 855787295844155546) (lf 855787295844155546)) (lf 132506252353741) (lf 1941613)) (node (node (lf 99517413499043) (lf 3309935) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197728417) (lf 15705358438) (lf 141300197728417) (lf 141300197728417)) (lf 14564384969) (lf 141303419347153)))) (node (node (node (node (lf 1597575) (lf 25233924152) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 3506553) (lf 127005338427555) (lf 127005338427555)) (lf 6644392003) (lf 12765561280206010400794)) (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 12080021511) (lf 4228243495) (lf 4228243495)) (lf 1477224663142154308) (lf 6376054863)) (node (node (lf 10805764233) (lf 3473717) (lf 10805764233) (lf 10805764233)) (node (lf 34638307581975) (lf 12482723880) (lf 34638307581975) (lf 34638307581975)) (lf 15906480325) (lf 128108474179749)) (node (node (lf 12819112095) (lf 3424599) (lf 12819112095) (lf 12819112095)) (node (lf 106115557138589) (lf 117661166649416) (lf 106115557138589) (lf 106115557138589)) (lf 46734814781461) (lf 139104396091597))) (node (node (node (lf 188423) (lf 1794235) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 3506559) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97926090784102505085681668) (lf 51133398294557)) (node (node (lf 3422740499) (lf 3244303) (lf 3422740499) (lf 3422740499)) (node (lf 62125695688745) (lf 15033171975) (lf 62125695688745) (lf 62125695688745)) (lf 128106595131529) (lf 53332690051153)) (node (node (lf 50031738740763) (lf 3440955) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813353) (lf 109963242962996) (lf 31339772813353) (lf 31339772813353)) (lf 14027448519) (lf 13208364209366475784230)) (node (node (lf 12953329821) (lf 3375457) (lf 12953329821) (lf 12953329821)) (node (lf 4228309023) (lf 136353669906516) (lf 4228309023) (lf 4228309023)) (lf 990910679573102740) (lf 132507192090855))) (node (node (node (lf 368669) (lf 25636487230) (lf 368669) (lf 368669)) (node (lf 837765199746654370) (lf 12482723845) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 139103322218715)) (node (node (lf 10182981059645553156100) (lf 3244315) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3959873587) (lf 12080021521) (lf 3959873587) (lf 3959873587)) (lf 129206509478091) (lf 141302345474265)) (node (node (lf 6241361947) (lf 3195205) (lf 6241361947) (lf 6241361947)) (node (lf 16711688377) (lf 119858981978166) (lf 16711688377) (lf 16711688377)) (lf 62128917192781) (lf 136905372803301)) (node (node (lf 93469629776035) (lf 3359079) (lf 93469629776035) (lf 93469629776035)) (node (lf 141300197744829) (lf 138553095848026) (lf 141300197744829) (lf 141300197744829)) (lf 122060287959190) (lf 1657386792662171696))) (node (node (node (lf 253959) (lf 1157563659344281792) (lf 253959) (lf 253959)) (node (lf 11611234469) (lf 15435874309) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 9298167940976811344028)) (node (node (lf 10256777031044682629126) (lf 3408169) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11363464594523139899412) (lf 15033171985) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497035) (lf 6778806307)) (node (node (lf 14832345237) (lf 3260747) (lf 14832345237) (lf 14832345237)) (node (lf 68723570860085) (lf 15704997946) (lf 68723570860085) (lf 68723570860085)) (lf 8855446076609906966672) (lf 68727060930637)) (node (node (lf 810742502000967812) (lf 3441009) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 141300197630113) (lf 16108044400) (lf 141300197630113) (lf 141300197630113)) (lf 15101272277) (lf 132506789224625))))) (node (node (node (node (node (lf 286727) (lf 9445818464106941382832) (lf 286727) (lf 286727)) (node (lf 30239321546787) (lf 3391859) (lf 30239321546787) (lf 30239321546787)) (node (lf 9445602264933327044768) (lf 138555109113976) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15101272265)) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 12684992677) (lf 16107217008) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 53332690034775)) (node (node (lf 14429708439) (lf 3162411) (lf 14429708439) (lf 14429708439)) (node (lf 846777897163456660) (lf 15436226662) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497029) (lf 59930162520133)) (node (node (lf 2214846487) (lf 3211601) (lf 2214846487) (lf 2214846487)) (node (lf 11658617006051033448476) (lf 14228652116) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 5704933443) (lf 13429788193594314162220))) (node (node (node (lf 1089541) (lf 140754200363224) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 3391869) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 111063963566275) (lf 14967070923)) (node (node (lf 663569) (lf 3178761) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 12483354682) (lf 12819243183) (lf 12819243183)) (lf 1477224663142137864) (lf 123710025195679)) (node (node (lf 14563844233) (lf 3424567) (lf 14563844233) (lf 14563844233)) (node (lf 11437260579116744491030) (lf 14630469672) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436465223) (lf 129757741613220)) (node (node (lf 12819095703) (lf 3391835) (lf 12819095703) (lf 12819095703)) (node (lf 139100905971869) (lf 15705112648) (lf 139100905971869) (lf 139100905971869)) (lf 12544200348022960848916) (lf 9298240007368016167084))) (node (node (node (lf 1368199) (lf 208915598770236) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218129416) (lf 1106053) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 125907571876035) (lf 53332555767837)) (node (node (lf 10134659219) (lf 3522835) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 15436144742) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443769480) (lf 1585320401323032608)) (node (node (lf 102815008792731) (lf 3277117) (lf 102815008792731) (lf 102815008792731)) (node (lf 1405189058262908980) (lf 125356405981236) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 16040714443) (lf 130857454854342)) (node (node (lf 1335331) (lf 3514795) (lf 1335331) (lf 1335331)) (node (lf 106115691372719) (lf 126458199326806) (lf 106115691372719) (lf 106115691372719)) (lf 52232641372183) (lf 131407411994831))) (node (node (node (lf 1417361) (lf 141304224751857) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 13422862408) (lf 1417261) (lf 1417261)) (lf 47834058006599) (lf 139103053766861)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638579237) (lf 12483436602) (lf 31339638579237) (lf 31339638579237)) (lf 129206509461699) (lf 141302345441489)) (node (node (lf 6241361941) (lf 3227975) (lf 6241361941) (lf 6241361941)) (node (lf 33539064487963) (lf 131953610063926) (lf 33539064487963) (lf 33539064487963)) (lf 114912858317001) (lf 1117024664621465828)) (node (node (lf 29140078370853) (lf 3539303) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744817) (lf 136354475212896) (lf 141300197744817) (lf 141300197744817)) (lf 119311441764553) (lf 141303419363561)))) (node (node (node (node (lf 548899) (lf 679987) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 3539315) (lf 56628540153895) (lf 56628540153895)) (lf 5033730115) (lf 1794139)) (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 16912523388) (lf 1433647) (lf 1433647)) (lf 8486466157489772093574) (lf 6510338127)) (node (node (lf 118209782145171) (lf 3309867) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366241058964) (lf 16107315312) (lf 103366241058964) (lf 103366241058964)) (lf 13758980293) (lf 1603340847750594628)) (node (node (lf 4228112411) (lf 3391829) (lf 4228112411) (lf 4228112411)) (node (lf 106115557187741) (lf 15302393956) (lf 106115557187741) (lf 106115557187741)) (lf 5839151123) (lf 132507057873069))) (node (node (node (lf 565253) (lf 1153058409375531192) (lf 565253) (lf 565253)) (node (lf 22542605918217) (lf 3506557) (lf 22542605918217) (lf 22542605918217)) (lf 46734412128323) (lf 1810525)) (node (node (lf 1712273) (lf 3195149) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 13422878792) (lf 16040452267) (lf 16040452267)) (lf 110514274869385) (lf 122610245099679)) (node (node (lf 972878685320429716) (lf 3178809) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015642742935) (lf 1916968) (lf 105015642742935) (lf 105015642742935)) (lf 6375989323) (lf 61029808365607)) (node (node (lf 1318945) (lf 3244381) (lf 1318945) (lf 1318945)) (node (lf 9298010295745849426076) (lf 117661971955796) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 119311307415701) (lf 62129856897103))) (node (node (node (lf 9740205138888510980100) (lf 17249050861) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 1187973) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 68725718556701)) (node (node (lf 1220629) (lf 3277077) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 16107233392) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 50032947060803) (lf 123710025179345)) (node (node (lf 120407194820755) (lf 3244351) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614297269) (lf 136351522422836) (lf 136901614297269) (lf 136901614297269)) (lf 8781650092566125297862) (lf 130857387475110)) (node (node (lf 2886000675) (lf 3309923) (lf 2886000675) (lf 2886000675)) (node (lf 864796144299327662) (lf 138552827412566) (lf 864796144299327662) (lf 864796144299327662)) (lf 1540282755446259734) (lf 1080995317913600174))) (node (node (node (lf 1417373) (lf 141304224686273) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 14362386518) (lf 3288703013) (lf 3288703013)) (lf 56630687948871) (lf 123709890928797)) (node (node (lf 14295670933) (lf 3309861) (lf 14295670933) (lf 14295670933)) (node (lf 29140480991253) (lf 13422960712) (lf 29140480991253) (lf 29140480991253)) (lf 1053955576194228418) (lf 8302034753247350751392)) (node (node (lf 10537361557) (lf 3424585) (lf 10537361557) (lf 10537361557)) (node (lf 11584834534455803985946) (lf 109963645616186) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353743) (lf 1117024664621449416)) (node (node (lf 88253503491431971867082756) (lf 3162479) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197728441) (lf 131956697071716) (lf 141300197728441) (lf 141300197728441)) (lf 136904298930391) (lf 132507191877809)))) (node (node (node (node (lf 1597573) (lf 25233924152) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 3424633) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5570617411) (lf 12765570287955625001034)) (node (node (lf 1433759) (lf 3326211) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1187975) (lf 3154468903) (lf 3154468903)) (lf 40136939708425) (lf 52232909938719)) (node (node (lf 10134659209) (lf 3375413) (lf 10134659209) (lf 10134659209)) (node (lf 34638307680295) (lf 16912621692) (lf 34638307680295) (lf 34638307680295)) (lf 14832771277) (lf 1603340847750348836)) (node (node (lf 6375858207) (lf 3539285) (lf 6375858207) (lf 6375858207)) (node (lf 139100906021037) (lf 16644571256) (lf 139100906021037) (lf 139100906021037)) (lf 1744981) (lf 139104396091621))) (node (node (node (lf 1613957) (lf 2072763) (lf 1613957) (lf 1613957)) (node (lf 31339370061861) (lf 3408255) (lf 31339370061861) (lf 31339370061861)) (lf 55530505183301) (lf 53332555816989)) (node (node (lf 3422724115) (lf 3326221) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 14362402902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013061) (lf 1008928926440472734)) (node (node (lf 1269787) (lf 3309881) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 100067638165556) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449862223) (lf 1612349146651181094)) (node (node (lf 12953329823) (lf 3277151) (lf 12953329823) (lf 12953329823)) (node (lf 4228341807) (lf 126458065109076) (lf 4228341807) (lf 4228341807)) (lf 120960776315028) (lf 7449927759))) (node (node (node (lf 630801) (lf 1153060608667254972) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 12080685108) (lf 102816082649251) (lf 102816082649251)) (lf 7822338331541218279556) (lf 105181121531399715324264476)) (node (node (lf 46732801187861) (lf 3277079) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 16912539772) (lf 3959857203) (lf 3959857203)) (lf 1486237360290619458) (lf 123710025113761)) (node (node (lf 2214830107) (lf 3547567) (lf 2214830107) (lf 2214830107)) (node (lf 12953526453) (lf 109963377180726) (lf 12953526453) (lf 12953526453)) (lf 62128917192783) (lf 136905372803303)) (node (node (lf 11208532131) (lf 3457381) (lf 11208532131) (lf 11208532131)) (node (lf 860289795624386718) (lf 15705260122) (lf 860289795624386718) (lf 860289795624386718)) (lf 119311441649815) (lf 62129856946257))) (node (node (node (lf 253969) (lf 141303956119745) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 15033475168) (lf 7315234853) (lf 7315234853)) (lf 118210990497987) (lf 139103053717661)) (node (node (lf 47832446984211) (lf 3309863) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464596172608782372) (lf 14362484822) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448843) (lf 9445746396616225063072)) (node (node (lf 12684894365) (lf 3162443) (lf 12684894365) (lf 12684894365)) (node (lf 1548349) (lf 123157785346106) (lf 1548349) (lf 1548349)) (lf 132506252353737) (lf 68727060930661)) (node (node (lf 125905692565667) (lf 3342703) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115288670369) (lf 131956831289446) (lf 106115288670369) (lf 106115288670369)) (lf 16711885015) (lf 132507057660081)))) (node (node (node (node (lf 1335443) (lf 25233924152) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 3539321) (lf 127005875298467) (lf 127005875298467)) (lf 97322144410151951708749891) (lf 12765570287405265141786)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 12080701492) (lf 7449468967) (lf 7449468967)) (lf 12101424440460528091144) (lf 6376054815)) (node (node (lf 14563942551) (lf 3506485) (lf 14563942551) (lf 14563942551)) (node (lf 11437260579666835947558) (lf 1572904) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906611405) (lf 130307497435301)) (node (node (lf 14966595743) (lf 3473751) (lf 14966595743) (lf 14966595743)) (node (lf 139101174472885) (lf 119860189937736) (lf 139101174472885) (lf 139101174472885)) (lf 51132995510293) (lf 139104396091565))) (node (node (node (lf 319495) (lf 138554170359994) (lf 319495) (lf 319495)) (node (lf 10920724719606218145828) (lf 3539327) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 97926681079912863791333380) (lf 68725718605901)) (node (node (lf 5570224147) (lf 3260687) (lf 5570224147) (lf 5570224147)) (node (lf 62125695672361) (lf 15033491552) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443769540) (lf 1585320401457348688)) (node (node (lf 50031738707987) (lf 3506491) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136309) (lf 116560312827956) (lf 66524279136309) (lf 66524279136309)) (lf 14966989007) (lf 131407277777095)) (node (node (lf 15100813469) (lf 3408225) (lf 15100813469) (lf 15100813469)) (node (lf 11732412989545260630046) (lf 138552693194836) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1761367) (lf 132507192090831))) (node (node (node (lf 630813) (lf 25636356158) (lf 630813) (lf 630813)) (node (lf 1053937981860438178) (lf 12483338298) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172896167501956) (lf 123709890977949)) (node (node (lf 10537312403) (lf 3277083) (lf 10537312403) (lf 10537312403)) (node (lf 3691405347) (lf 12080783412) (lf 3691405347) (lf 3691405347)) (lf 120410282221763) (lf 123709890961569)) (node (node (lf 2214830101) (lf 3227973) (lf 2214830101) (lf 2214830101)) (node (lf 1116998273120780468) (lf 123157516910646) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 62128917192777) (lf 132506789388489)) (node (node (lf 1351717) (lf 3408231) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 125359358771296) (lf 106115691389105) (lf 106115691389105)) (lf 118761685827734) (lf 13577312605488510795824))) (node (node (node (lf 385031) (lf 1157563659344150720) (lf 385031) (lf 385031)) (node (lf 12684992683) (lf 15436128358) (lf 12684992683) (lf 12684992683)) (lf 127008023060679) (lf 9298167940976811278492)) (node (node (lf 10256777044238822162438) (lf 3424553) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11363464596172608667668) (lf 15033573472) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 6913024067)) (node (node (lf 14832607389) (lf 3342667) (lf 14832607389) (lf 14832607389)) (node (lf 68723570860077) (lf 131953878499386) (lf 68723570860077) (lf 68723570860077)) (lf 8855446076609906933904) (lf 68727060930605)) (node (node (lf 1026915284114751620) (lf 3457393) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7121298999747529801888) (lf 16644915320) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 136903762026697) (lf 9445818464107210014928))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xecc1028d6510bd374619d882a9b1b00bc015886b10ea2a3454286451b19371e4c78a29137d357648c898f05f6203c2d24d3b92da23f401680291aba34ea6adc421091532be43a8a8510d62a3443b8a751496290c017802918ba177c34284610a92356c532855f093e25bc44e89c10d7e18bc31a85b314e21084357848b013a371c52c8221195d371e1da883d14b9356e62e85df0a921184342847f1ab629f239ec02f005600a439e8a650abe371c53486450b52263c44d896d137e127c35f84610d0a17826e3c55f005e00a462e85df0d0a118424f8d4912d51cf6017802d00561cf453486450b5226444ca889d114228ac48f88450eee29e43b0882d06a60d6452c8a5511f70b5417d473d98ba31f4342854908fe29f43d6885f146628e4452889d11f6249c4f08dc70e7a29626e7ca651b9b157c2534dcb869e20b26cccd991b6d24163cc80749147228c4824dc98f12200a6adc7ad10b628cc51c88a5113a23ec4f08dc714b2356c39d4dc7995e08146a9473d98fa11846ad873c9b8b1edc42d48ff943223fa6e1cccf13a137060d582b107a536fe17f8dbd9b5e21226ddcce118d136e634788629b6f00bc0168cbc9b6b114c3904db38f3a1e7c0ba80749b631e644044d6b8f3a35aa6d7cc11123536b660889909b571eb46d4c6f90e69369e2358da58df21ce26d1cd4314d1368637c87ad0e6d367e1e083329b3b00b40148c79040a34ea6cdc68b10bd36664e988fc9b2f11fc3a34d9590b6364e66789bc9b2314942694d8f856202726c6c5a90abe26443638d8b913a27026c4c7b30f6a022261dcc3b1465361e3ab88269b0b0d3c4154d839142287440c4d818d1e35fe3628d7d8a56216a6bdc943071135e61ac882a9aef28a448c4d758d0a35ce677885a9abb00bc0148d5d094e35c62af8a849adf31fc5388d6d8d4617724e9ca2913a535ae3cf80749ab731f423f8d5a9ad3205c3d68cd29acf1d8c4134d659466229447d8d3a9ac711fc2f0473d863e203439e4d61889e16ca638c20518e2356a6afc89d142d236651088d89abb1d5c6adca7d041e29426acc20f14f9355e42f853710b9355604481431176236e51188da9aa700b40148d3a9aa31ddc6334d4f805a00ac6754d4d9032334442f4d4b8f66216a6a4c8a51466217a6a1c02f0056350a6a3ca1b13c61cda6a2c45500e9350e2c185a49a830d3c1994d3f913e24023d1c7a300e934f61a983329a77090c5284d398c8a16a269bc1d904bd34d646d8a2311a534ce24285e29a63206c697c8491a5b2854695ca29144d34a631a8d279136289c4244d258bde348e43b88269a43333c48b4d1f8bd220b268ec5e9105531fe017802b18fd346e2f488269a3317a4680c7531059248e49188a51a01345e1ac88289a2b17cc4134d139846245a688c6310c8a29c441a8a8c9a1f226c4ef4d0d8d12217a685c6850bb934261a583329a0f1eac42e4d05805a00a4681cc9f048532e665c89009a0323ec1214cff8d5e178a67ec68510bd33ee65689229243228c4904cf98bde31d267bc98f19eb226c679ca15103133c61d0807499df334440c4ced99a62062675c81b142a33a6514891905f5339e450899499cb21ac4154ce38e2633862d28cdf93ae28044c94cdd932a336e4e3891e99b328a44c74cd79892247266ac7970e45334e42e8cd19426333e51a8a3299931be46644ccd8eee29e2665cc6b14253326017802d0e26331e62a881a998b285c50c89fc9987224c0a14cc18c6a212265fc4690e6932f637c8712997725c465cca01143532de52480031482022410c88bd11eb284447a4cb590d632ce1a9882899630dac49cc8a5127132be5258a4306a60cdc1e483c701390f2e5258a43079a0f2c04e4cad914a32ae509881a9953172429a885a994f0b5c652c02d00560bea651c3531055328623f8c7c993f325c4804c9d8ebe326e22984c899331d4c4134973914225ca64bc89f1436206a64ac8a514662172649c5ff104d32464ce8a191471323e1ac8c8d90ea20a2645c47f0e99322645e89679422259a640c089190222ea643c46b0945321622987268d27162c349846f0b91320e1a5890c9903222c484824c98ff16142d24c7d8bce177a63dc81b18a7314c48c4c73805e00a4639490d873e1022449c8df112624341264c79869e0cd263bc75718eb21cc4134c738946149c2534c7188fe1d6c3a64c6f93e62432636c2d706fa0bda635ca3513b931a621c871298cf1be43884c658efa1dfc0314c6381d216da630c4550b5e0c3c1ce8c5f873601d262ec5e90bb9316e39287230a3a1e6c03a4c598e4a1c8c28e845698af152c15a809c98ab274c629ca291429314607c80f70429278e50089e2989f033c2d14c4d83be1c9a625c0cf05f5312644f89d6988f10e42d04c45841e0c7a621cc3b1331310644d891905f130fe4448010987b03542d14c3b914a263261cc1fd0e4d30de45289990b9130a600881ed1851199e3338074986b17d42ef4c33917630c60318c2f911622ba616c88701aa2216442801098570044614c063110a28844564c27863e30965098c23946a248a610c8b91442261260fc3b510b9307623f85da983710e45d04c1989ca109a10ac213042a305e00880891112288c45d4c1591760222609c845182322745154c0f940a28d45094c0d8212177a605c0ef0b7130265aa8341163d) (ReplayFast.packedGroup 6 0x298452880f51496290c709834114b234241e483c7076635bc04e898d08f622942f08a3319f9384e53083571c2512be52880ff095e34ee52a83431a7512be5308357095d32de0c9831d196d37de2f585de9a7703fc528881f142a226c69d8df714d1387635486ec9c3703fc6648da314f229a470cc4531c2f18046054e1381ea17d47098a7d1c2b11fc2ef4e1394a203fc07a802d0052384c40b8a591436227c19a8901040a090a709c0ff14a200b4014820f1a05382e07785fd025d354e07a802d0056354a703cc551029354e17d8ca71aa5375640482a90ffd000607f80f51496290c0138001067637545348a5106820d0c52c8a5514c234241f48e1114da382c53280511c0e04ca708cd431c1f263c44d8e0d942a2052705ca4b1486000407f8a510682296453080f50686295468483c7079202742fa847b0bbd38260eb83089c0f17c453a8815142a286c44d889f131e25c469c8dcd151a21bc5424e0587ea0c226eac001067603fc07a8dd49c0728e4700cd5f102937fe50089709bfb334c40a4df98d5211ec2f04dd594a20d041a18a5914aa298468480ef07ba0c2a000c00114aa37e46ea8a509bf71f0c3a34df981fe000452a8de314b20d445304df781ea17ac2ee868501fe03d4016802b0052205c5098a151436229444d889f1466246448082fb04860b541028a591beb0ce46f9c3b310bd37ae3ba87209bab03fc07a802d005600a440b8a151436226c44f891912020bec12182d5040a37d26e7c4210b65370e102874e9b4733dc6a14d9d8db204ca6c6c6870d81341622985bc800300046c680ff1b3a20645098a15114a226c519898f1a8629a407785fd14ea34146d18a589a0b03fc07a8d05066936fe1da8d9a9b470c2c6cd8a61076a0e2c52e4c87805e00a46434d9d94da17d42f885eb14ca29d453480ff1032285450d889b113e263c4b88d391b9a2a34542886f14c1362666c8a149adf292c5218c7f14e2177c2ee86af0a920272000cd8d01ea03fc40c8a151136263c50988a51466285c44e89c10002350c53480ef025e2984447c3f50615000607a802f005600045208a6d1b3a29a46b785a914ea19142ee8a8d0d0a217c42d819314c203f443788d5150a223c45e8d889b3b03d4077812f0b6e17740d7862f0d9a1a143608a74895f03d45258a43004e03bc09885b90bbe12bc0284d8d86ae29826b8c2050e91357622985b899d30d6c41543cb86b620a207fca89079603fc4eb8dd1005e00a4301860b0c1217dc5348a6514ea29b46748d4293af0cec41440ff87962a2407f833b01ea00bc016802b005235c4530887710d621d453a8a8d150a363452c8d9f14ba0b5c1be82fd1232247444d889f12da275c6ae8dce9b1b0cf45284d718676298443b886b10ea29d45468a851ae229b43458d9d105935c619d83469143211439ecccf14490d1e2fb882c81ff29541e5833b151203d45258a43004e1cf441080ff14c221dc43a8d7114ea2a1452c868b1a8222841f48051026503fe54483cb0676295439e8001148229846b880ff068e2344510892e9ae321d4542887714ea208419d80f51496290c01383151b1a1d6c6ae8deb14f935763b0875b1bcd1cf641686090bee29d45368a6110d621d45468a850d1636721e5ca8907961cf2638c8a513ba1ce239ec73d18e229b26a9c2d514ba367c52c4c719be600bc01488291056182c3048c7114ca29d4674c98f1326226c44f896d13ae35c42534c718c06368a39ec5f71be620aa1e5ca89079637546f9873d14aa03d4530886b10ea2a34542868b1b3a1a2c017802d005220b44508a6519d2157c52c84a71b3e25b452e889b123231b2450c7610eb629e46e18a7c87972a2439e8a5501ea29b42fb8df31baa0f2c534802d005631c45468d390c8a26546df8a6111420df448f8a5d05f6367c6a94c71879629a469d889b12da00bc0148867105a2a146388dce9a7700bc016802b1ab933a6016802b05aa33a469d43cb805e00b4015802918ba177c41684610a9231c453284a312da226c48c82fb0796354e16a8a5898e3354c1028c711beb0cd452c4d719bda35c21e5cca714ba0f2c1994dbf805a00ac6df4df386ba29826f8c68b1b36356664885c8995f28644ce473d8e7a29846578d7906b620a407a86030c1618245348a651ab229d26f7cc430b91359651a8998995f298439e835b01ea292c521802710ee21ac43a8a75151a2a143458d9d105a359452c8a51195e36365328051026604c40d780ef1b1a29a26cec6030c1629a45328d430c8a157c4c88d8b0d7d35666a1898f1326226c44f8d3b1b3a2962657c75b1ab2354a39eca6d06b617dc415882d01ea298443b886b10ea29d45468a850e7a0ecc6578d4114d2296469c831d131e354c44d8d3b14c9366663589d09aa71d843ad8d991aa537b63ab875d1bcf379c53e4deb8f5a275c42e889f147537a60d781329b3329f46cc8a789bcf36dc53c495181120efc45f89f312a1251651189449bcb11ac39a4d0594a208146824de3805a00ac16a8cea9bc3234451088e29afb14a46be4dcd805e00a46e64d39805e00ac69c4ddf86ee0c226eec38b061136265248a411b11230e4dd8899811222644614d9d920236726edc37d06d937662af86c49b871eb46db8dc310b5375e42f85c70945375653a887714c1374e1d98d9a9acb00b40148d0918f2)) (q (ReplayFast.packedGroup 6 0x18bc40a8b0b142a285c5148a19144e269c51c88490c32217c41d836515cd3bd650c899d0b913bce3b08c9a9de3162c7094eef88523baa64dc0af0152326a76bc0af015a3b5a776ca3b0fc227fe50089fe9dd720546c485a09dd31d7c6da4ee18f2e02bc056886719b71d7440446dd80ca01a477086dd15ee17947744995932a336c17c46dd9dc2019403486dd162617ec774ce6b0d013b9e3c88b0a9d5b1eb42358e1f9ab2216a486c0ad01560d644864c658ebe20224c7c31d0e7522f645e80888dbb2bec34a86dc9177387c40a48af88d61732452cd2d10291b767708afb0b161b74549809f149618bc7568819142a285c5098a29143228d44c78a27134e28e44cc86170c32216c42f85c90b960a8429a8193082a022445d8a23115e25e47738af30cda2c5c452884510922c3c0ad8c649dcf1684772c4f909a53b8e3a887209d5b3b8436e833b015a02ac7718a1914723ab2771ca1710293b8603280691cd619fa72ec7ab1cba2012743ce871dbf1ef45854edd882a134a76dc7ab10093b666c986c09daf1e5c4024ed593821b1a4e2c9c713893b4e2608aee9da303d41904ecf83d62b6a766c0ab01520d6c3018eb69d5f03d42e74dbd9b7a0bda754c7750e453a5e1be88489caf35944de4e4f841e0c8a67accf5144d226e44d8a27108932ae7278cab1d523a5c58b86850c5e3aba655ce5715c61a1419d8ec719562c4a519c7ad10b5229605780ad102e284c50a88a5113628cc513885b108a1eac3ba88049d97205c3bb8e1e995732ac4528a3310be0ed47514ec99ce21cea763c35d15d53b166358a249d87203439b4ea9811e022c7544ec18fb63afe5198ebd946a27e275dc37707fd3ae605580a906760cfc56f85eb1d6f03bc09a4eb58e7a2122759c8451d631cf442d4ea19c3e205a72bce97162e395c58986850c5e3a843658eaf06762bac1a58adf102e285444d8a271d3f212474f837d15cd3abe05680ab1d5e28cc4528a2510920ddc2048aea9d5f02b40558ead90be0ecc2038aea9d43023c0458ea09d571eb4752ce0310b5395e72b808f011617a4752882b1d531b2c7504ea787822b9a752c35315d53a8e74f8ae69d43188435a4e9f90762c2a74ecd2b137d3a6e05580a902123a661aa81329d2f395c047808b0cc619b435a4e95826e1862747c0cf1d1d3a4e074830e9bef04246fb4e9181de0d7a747c4290b713a360f58c669d1717dc6744e89914a284c40a4e87815e02b44338757100d3a163d5885a845708ac3ee4e838eea1c3a644cc8901113a0673b8e7f9b16205273ec0af015211fc3ad85f3098d39ee2f9882c9cf3083c39b4e778abe1afa687c20f10221cdc6878a069ceb0c7c739ca39124f28644934e71947239be50c89e09cdb07ac17b8cd718d1395e58588331cad39ae4198b0a9cd333dc2d14e67815602a4732c1091cc70d440994e61815602a419d8e589cbf20dc5734c83815a02ac046808b19060f5c2024e5d8f162c2a72dc0cf0b4d39660848132990702b40558c829caf393c03480650d061a8c3404e5588d6394e2af85c9133222944de86be9ca3266c5148a069887160c23584390b92310c2d04e4f811e022c31086b89b17362c50b4e4d86ee21226f7cdef1c85392e0f58cbc9c9335945094d839b062682723c133114a03d44cc85ca9c8b160c2d04d139a260c82721c5830b45381e70387109c8331543884c0f9022303c40d4e3f843e1d3a71ec21f0e9938ee345885a982330444ea4e39869e0c2271bc55f0fb538d62af87e29c670ecc1da840507222b9a718c34b081138be21b870e9c5b083c39c4e2b8b0e16246154e29984a0c82713c75710ce20a2712c0cf0619388e3d587469113288c4444c3f81de1832445c88b086630fa619cc330111388616a8320915b22b40314e1f9826285a443c4390e1d221644388849c370ecc1bb84049c2711ac2e44dd79bae28726fdca2f1baf339c2d149f581121eec46089b913e930d60848c3492ef28844bb43ab8846143c22e43a9875601bc1d44dd383ae0cb41864db1909228946b7c8a51466307a6a9c2fb05fa0cec1bb84089a7715d46d84cf1874633c2688c5190a2a1c8265bc7c5043a1d2264bc1c10ce61bc2643c4871bf529260a4862c92e3146c22b49018a36117244fc68917b520760cd81a70809199e3348666895f070c099400181ea298407f8a51103a0d0c52a834114b234241d984af14da00bc014800114ca24045098a1b114a227c51989711bad000607a8a6101fe294440e834314aa0d0452c8a4b148634241e383c9013a0ecc2578a6d0002240450988a51466217c6e9868514ea070c2b589198c0e1bd2480c81501fd23c61cf830a913b11f43a3481d81fe207452a8a611032378c50a8a5911360d4448c8d52903b03fc64b80ff095e29b4528881d14ca368c53480f5004e290c525805114c20d5c07781310bfa29d402d8a49005a00a40018a41120225c41218247190e31cc6e682910586244444388b911e2022407c8218903b298407f84af14da368c534860106ae03d4077812f038629d40d78a511c3600b4014881d1426285c50d88a5113a227c51989c11202090c12382911b0232dc6cd44af81fe12bc532881501ea00bc0158029142a286c44d889f131e25c425184611bee29a42d48c7f14e2178c3518d1114e912be52880ff1a7603fc2fa84af14d2) (ReplayFast.packedGroup 6 0x25e2484ca23121123ae51188ea9197288c46548c5944223124a5ca211295241e510890691a328844684959943225624d2ca29140d268651489a6927728a449d48e1946a23824abca35134903164ab80c49283255c4a0416b938e05aa45bc9c7116d262e4e389aa9307271c4d04539940214e2285ca010a15107e500841e9023283c4084981941a20424acca09102123865028810918f282c408470393961c0a462c9c90e0523064e68702917f273c38145959316165229cc9830a71142e4c0850a883f256420f416b91c205aa062c8c7018922de46280c48113230404448b3917e0222031c8b700c522c64588062912f22cc0314011912e004244ac895002122464488010911b22340084c61806e3182794c7771e51366637c8d9898a300f46284215807e08527efc81917cd3d7e0248f5e9eab1be47aa4c83873e320a7a9c3511ea5325e4388c969bc70cfc6f140fd807a03f2161c0a505850b1605282c48363028c0d840db8056036a160c0a5058107ce01681f283df00b40f741f1805a07c207dc03d01f5085e01f8216843300fc10c4471808211c223ac04108e911ce0208472887f00bc21f443d805e10f2220c02f088115860538560809f00a4027404d8052013206ec02b01b9159605385648ac7029c2b140d98056036273dc7611cf52436435890c9d3717dc74d4dc98ea237226adc0491ab525c601b8970920300dc480457f815e15fa248c049092112260248488891b0124246448f8092123a245c0490915116e01b845a80a3010c0284581815e16022bcc0af0af115f6057857c8af702bc2bd40f3806603ca167c0ad059d0b3605682cc85a302b416842d3815a0b4a62bc04918ad08a602382288447011c1114113808a044a22bc03708ad080e01a8202838b02ac0e24227808e089a112c0470449117601b845c88b300dc22c445f806e117a0ffc03503fd080601a820083fb00d40fe4f398a1e3ce21d5c03707553f76243874e9fb7070c3794fd99d7e21727ebc8010a8220227eac4950fb53f4e1d9885c9f933f2440c4fd1877621727e7ccef1c75246e50c891a9f9b1a545d84fcb88a21ca27e4ca2714293f1e2c58bae9f8b15d43794fc38f1a1e3c03a48b9917202227bdc46b1ef53f063258fbf870a21227dec2a1053e0c7a7ddc3bd1f731a4442f4fb782ce0be245ac063137222d27dac6950b1617227d9c80b0e1d3ec63ba87269f5f18d45d84fad900214644034fab8abe3b0471d4fa99a56266a7d3c4610bb53e962fb882a9f4719244224fa18df22ed2444c88900213e7e07a84610bc130be1608063185e244a4afca1112bd3e763d68e3a9f37033c17c495d944625724ceca19133a172a7ccc60b105d3e5e3d58f9588c21d1a7c9cebf0fb93e4631a88449f1f1cf44234a279452289c4234f8d8c1620b27c5c2130e021cda7c4c5710ddd30862b18c2101113e1e3448ea49f0b1a147524f838d0a176a7c0c1af0d893dee7bd87349d7b0ddc42349dd9d7a27727bfc4e7084d3df62c58bb09ef7202c2e64f7990762ee27bbc8790aee201a7bac7dd108e3dce69589fa9ee311443904f6f87160ffa482c7750fc51e9e3cd89048f4b1e9403987a692c728844b14f6d8e221c5c37d843c9ed70b741da836c9ed3307c5aa4f67843e0ce21e8c1a7035631721e7c3d1012e0f3a7b1c46b1ec620527b2c8191ec739242e74f1d945627043258f1d10913d861de869f10bd3c6e7608c1e93c33c6c4f04f5f891214f42a588029ebb314c17b4f5b8cee19d403a4f598ce219cc03a43ef87de0f741984f5783560f4a7aac81719961ce27a9c3c9020a0cca62ccc591ea300dc3924a07940e20427a7c4950d7d3d3621c8b9e9b1f011c6c74f4b806600dc2dc4f4996e22dbc5ba8f478b0a311a6b3c5f31acd3d1616b82d516a53d0e2f485b69e8307ac79d8e8c9e7f2b4c04e4f3d8df22fd245cca2111713cee66b82f69e73108c2774d998e6a36643874e51902239442e44f37806600dc2dd49ef944227ba744c08901f622fc4f988d693333a244cc4f3585ae0bda799c5a119be1c4a798cf070b91304e38789d598262752797ca2b10893b4e05780a908c211ac7694f2d8f122c2a6e4c0af015a1ef46e44ef38bfe3bca795c777087221146d685a0932328644c84f29908a30443884f279432275278bcf1714753c9643a8d869e4721d46bc4f21901e168a762c7771b563b14422496f943225ba78fc5e718393c6605780ad0eea3c62768c3b31da13c760b086c09e37286451c885c925b255c4964f1996161ef44024f1793c61cd278ac6f90eee221a789c4390b513c4636e8f0f90722c2a786cecf05f53c2e0f582fa9e1311ac2e487351e0f278c4cf4f05815e02a454b808f098e13242228490995b32b44ee4f0199a2216a72ec0af015a3972719c0ad015638ca77ecdab1ce2217a77cc77711753bde4228ef514553b7e05780ad0eea3b7c4014a179abe207a36ec6dd1cd60194034867f0d023bdc6558efd0c5e32ac50b4e9f86ee34ba50bcb13015e02ac37a8b17142e3be456f4a179d3e28ac50c8a1710323ae675c8e6115c53be677c887d06ae3c02781c3dd06113c0605580a91d6d3bf605780ab1dfa1bd277fc7530e913bde65580af0dba02ac03280691cd619fc37a8ef716263bf643b8aea9df720ec5734ef990f22baa77bcaf71cd62bec58b858b0d2a))) (q (q (ReplayFast.packedGroup 6 0x13dc819503f8dfa1bec37c80410b42390c21c80d5207d411e05381eb0b0a0b5c4ac88111352248430c86171e6a04ec27b8379208b06c444b88e6a08718c42c282d719b226844d28c7f0b42390c30c86170df21bec37e84390876035c06a813d208217246b289bd0d7e1b04292897d8362134c4be88e6a0830104296903f88e600444b4503d83d6161457a8ab5178618c481c89bf146e217c1dc903b876e40b281ccab515ea29b416b8cd9134a40a42d086f9067610e45e38b9d206f1d6c414503597ba40be4198bd6a0530b5c66c8d77134a0bec79a86fb0dfa035c06a8379110a22b480fc643202710ec2d0497b89a622344bd5011a01e40bc807901116ee2dc45528ae516722dd45b986310b0a20547c38a151426287466c89a11aca333c4e28e430c32185c2e5885f0d7e035c06a9028a023403c808901306a2407a812c6fb204940ce1bc8c2aa03f407c817cbbd15122f9c5688b1117e22f6c5c08bcd169e18c42c282d7205e28e451b8a3d132225644d089c50b461bec37e86190d8202d40ac8885027a40c647181b0a05f0b5c2c2863110be216c1dc83b7205a27044df8991195e25644d085a30b921bec37e8619016a14d460b502d8b0a18c435f86c11afa22cc47381b102ae057c815c6190b4626444d4501fa03e2ddc5b88aa515ca2dd45b986310b0a20547c38a151426287466c89a11aca333c4e285a30c32185c2e5885f0d7e1b040af80b5205306340a085250542409e46d8c14a03f407c8118b2916562c8c58c8b25164e0b5c2c58e031532294456c885f07720edc40a8631142a287466c89a1134a27142d186190c2e1bec37e86bf016a149460b502386862cfc5a28b430c62161440a8f87142a284c50e8cd91342359466789c50c32217c09e83b72045407e8088819142a284c50e8cd91aee26846b28ccf138a217c42d83b9076e408c16b8ca7203e2ca45958b2315b22a645928b270b16172431886170b96269429a85a10b46103c05990258dfa305a811cb3f168a2a7456e8b43168218c42c285c90b461b0430c853502be02d460a88cb01b1407e40c8a13199e217c1db83b910b628744e28d65142a268416b901f176a2b045808bdf178a2f4c2c585c90c62269430b85350d7e107427b8c1512f2134a80fc819142a35dc65382d71426333c42f83b7077228744e28d65143634fc0f582f706ee0dec1bc8403080206bc15c823f048e081401f80a1066e03d480f8bb1175e40862c585caa03f40745e88bc30b0a172a80ec6c11b02190c6195011a022406e58f83431675404640c8a15142635dc4d08ccf10be2e1c58f8b3b171a2e3c5c48b8b0b060b5c0f582f70c624042809d013203328e46af90179032405680a834106862cda80acb19067e2c6a809cfe310be2d645ad8b5f16362cdc5b08b5d0b060d0c16b81eb0c62206450a8d7713420bdc808c3650c31403e8068bd10d2a2f0a806c6890d162f02805c2dd063d40262dc84210bbd401e5f3863517b5401629f8549098d400e2ae855718654006078839d06153ffe3d3807508aa1c9a7fec2af056607727fdc21d0e9d3fe65b48fe317013fde3ac87469feb15242a284269fe7012402285de9fe33f945be4fef8a9212427f6cbe30c6a2f5a7f5cfe716d93fa61da8b549fcf3f8c5aa4fe59fc62d92567cacf17f93d4601a8f509fc70ed442f473f8d62153435a809703521f4439f85de9fc3025c35b46b3806a00cc18646b18d6602643584ad781520142569c5b90b6e146c33f8179026a12f40284acf8eee2fb2565cb3317022d3c5538bf0956f2aac55b877717be18d45e94ac796c22a6c59b4ab3978218d45e14a2194422acc4224ac3957e19fc2d94abf8b7205f42d94abb821e0cca55bcaab1567211c1be8b450c6a2d0a557c0ef025d2a5600f8a9495573a5c4228777168d2a9e1be8777153636bc4234aa380e2054254fc049008e1d3a511c1d914452a6e0f58c6c952f39bc657846b0b92173c40580f50e720814107833716cd2a560748a4f861a0c2c14381fe944328844224a478bfe290e3ad882c946b17fc514c7611059288e13e81fc94432ddc31a8b74943307a46334025950e0092508ca6f1421283e5358a0e941b298c5064a0b94b6282a504ca8f1411281e53b8a06940b2a2c5024a01950628024f9ca6713e5273e52b89ce939b29fc4e649cb94f6272a4e4ca531391271e52f89c6937329cc4dc409d949e02724d6ca4f135926ae52689aa808700c40214039948a00e24aac02712a901460188050809f0284027404d81420132027c03b009d013601d804c813b291c04e401d803a027200dc01b0139006600c809c804b2b3c0124a11956e0092507cab300492836555802494172a8c0124a0995ae0092503cabf00492816569802494032b2c01249f3955e00924e7ca9f00492736563802493972b0c01249c9953600924e3caa7004926e655d8024935b2a5c01249ab952a0092049c093004902460488024809301240124047808e0092021c043004900e601c802492ab290c0124095812a0092022c0450049018e4aa80628023255400848f992aa23e2044c9b9011122564dc8894916727cc459489793e6225a448c9f3112125f64f9897c91832844460488d94222232499ca11126523b650888ec91ab284446a48cd94222332455ca1111551c0e5118702934f288c4d649799446) (ReplayFast.packedGroup 6 0x3b864eb900f21323b845ee8bcf0b1643043018826a1873f8c1da833d041e42f2860c75d0ea61d846028bfb217f3ab45d650bd9ce6402a85dc7530ec22d242358b3c9dc33b8481950b9876a311285bd08516b542d63a9876117493b868078ee1211942ce19e8c449dc33b8481750b18286036c46688dca15f0ed41904ee19dc241e2854c54b09113b862c590a9214a1e5c770875d0e423d4422a90af1b0e16ac42b883319e22e4a857c75d0f2e1c84214909f215e11ac2e4899f130637fc51e849d10b615443d587fea153162c40990a9147228ec51e8caf13fe27142e485cb20b6010423080ff215e157c233846b1cee1b1484f86370c66061c84d87ab0fc20af415f8c32a15f42bc5c28b9308a61d843c88720a15f42ac2ff8761215b0d7441850ab90662e9a854c85f10b6418c3d6909f0ea634f2853d09f0f5a42964198bfca13f20cc5fa509b8ea61d1a84cc59713ae1c14807909917ba2fa45a88c07179e2cd42c582d70686206450a8a131aee26844d28ccf0e59426683f908d20f2403c84d909f1472357c84c50a3889a109a84fd09f134235dc3829093205e165c819872d8686329c42f83b70772216c4058819142628746b289c50b92172c82d804108321cb429a906f117a078446050a1934a383284fca152131275e4eb9095a0ea2fca848c2bd0fc141d64198bec93af0d844eb8597201e41d48488bdd17d22d446038a8d179e2cd42c5909703d64252848d08d20fe424484dd09b205d42761dc83b71865426e16b858b11c2284c84d88151665426e16b858b11c2284c84cd093212f0d0c40c5091a066403c817909120f1425650a8a13143a35dc4d08d65199e27142e485cb20de217a848d093068620646689090a12720cc5ff509183d6202c2cb883310be2ffc5408343103228545098a1d1aee26846b289c50b9241bc2e5508f979e42364198bc8a1171d5c414508985ba40f2843c603210b0d544155083a0fe2d42840c0f5066541fe4198b4aa0fb04fc615507b966a41e64198b2ea0eb41d483bd073173141d682f90738c06414a838c8cd116141be0c9905b00820edc42d8535116622e446788e720de1864360813b036141be16b86370c6622b41bc82fd20db02cc06d506b857206bc203506986a6419e301882aa0cb157c2525063876a41864198b64a0bf20cc5c9505d8eb6209a644c041076e216c29a8c8908e5416e05380a30d8941660d886c49e930d4c41588290bfe2e84235875717c1275e4eb83b31e91415e5ef8bc50d0e2f4a828cafb003a006400d89b8a07327142e490239fbe1afa808c43f002225827efc4190a4e168c2d080d5092a13fc8284f49a01e3d24808885f147228dc4c88caf1abe3f7c81c905920b6162c2e485cb20ae2c8c8118bbca0af268463f86310b46185c2d080b3082a13e421c9056a0b72f348118b24a0b32fc48118b2aa0af010482b505585ae269281ccb2717b6408e81188189fbf2ca45f390231fbd3d268078b7716e229745528b7916722dd45b9863110be41642c28a3919b226846578f491c8a390c30c8617092610cc06b80d520a94046827900f20222f145928bc116822f0c42f81eb0b0a18c481c8a36a0a70d744155011a06a160c8088a7915822f7c5a3863105ae217c51c8a37147a26446578959134227142d08e430b92106430b86bf09f2125406a9052a023160c8088b4514aa2a7442f8631147228dc4c88caf1342168472185c90b96185c21c843b086602cc82b501190be0b5c2c18a39146e26446578959134231fc2e490430c62185c296903e93af404480789d716ee2dc452e8aa515ca2de459c8b7516e618c42c2905919b226847a485a11c86186430b84930866035c06a90551306359451e89bd10be216c36081890a620a84813d027028141562e485cb20aa06344d2814105b2223446e505996e22ddc5ba85850c622b94552899b137e28dc2e485cb0d7e1b0442f885b0a4e061c1508899116625a44c488df20b618644d489911e92168482c849308761eb42b1505b830e02ec0ab8140a0b32dc45ba858516ee18c47a485a1092610cc2394d3d86aa20a24ebd00f13ae2cfc5a28b4714aa2a7456e8b43168218c42c28d3d19b226842d086190c2e10e421d8433027a04fc82b85c9130628f442f885b076e0da42988c15134a1bf444450578a5a41544d282e112f5415637c86fd208134f659f8b410b0a266c51b85cb1fc603d459b8d3d1675275e4eb904f977e37864198bb893af0b5c80789d714f22b045808bdf178a2f4c318858b1bc233644d089a50b42390c30c86170826035409e84f9209e172482690538a5a414621f895b12c622143808472a09f260c6b28a3d137a40ec42f504d8b92172c29684950d7e26f4667885f1fc6412e1db8e88a093235445e4de18b1618c45808ac1133626fc51b85cb0d82217c0c3903a93af0b5c80790350b0a37845948ad914a22a64318904919b226942d086f908721c2c5968b2120521d6c4eb5049964a16144cd8a370b963f8c07a8b1b1a7a2c7a823cfe3207b269451b4de1a01e204c81e8de120872fa4819c83317c537862c282d70c62410c4cd89bf0b92172c35f86c10a4e03fc0c39033067a378430c89a9132240fc4ac4de1830e04ec09f81b11bc203ea819c0a70a4e01040f58585208e1bec37e903f131a265c4ab89210c32185c79a813b027e)) (q (ReplayFast.packedGroup 6 0xae43f0473f8e7e275c83d8fa521de442a88dc6470c8630c288cc34321a70b5c869510ba0f60d0c8278819142a284c50e8ccf138a442c81a511785f64436405859d0e25442e42f83b70772416c4d08cd90b0a18c481686170b42168c3608009010213e406b897ca05318cc6184fa5a0522efc5ee8c070d12442c7f18b6b17320d4c7d2510b8d1218c42c28a8d15aa0b5c51c8a37147a25644d089c50c2e186409d813f027a17dc6c89102a05340a4885910ca22b1eb460f5113882610fa888c5f7104e20ac3a9875d06aa0d745ea8bd90f5a3da2887c1e103ce38aa66bccd705f5443642f83b306c244347fc90d7172d44361b085f7105642141ae8feaa05340a48494d91883a1bf4444801111ca25fc0d886c309ee3642814d02922171a248175029a05240ba884c5870b122212883c64321d544162fb9052a05340a42fb9103904e20ac842835d21fe430c5aa510190662b2287fcb8f0ea62e42814d02906763e9287ec5850c62311a814c1eb05ae43f42fb8a3912360b5c6528a37105637841ae880b15d22aa481450fd946e26942c28de0a0130424097473fa0861cfc8414e538b26223239fce5313ae41ec39f909521de07ac1a182d7102e28546bb82f71426333c42f836520122f742f59062a1f714c4619507783d61be47468dc50e2630542838c30a0c735dc17d80cf134216dc87a862f10161862804c1eb068617ac6bb82fb019e26842db90f50c5e202c30c902e8f0f1e1c03189ec8e7f425487790fb0e7e41dc603473fa126427c0f582d70bd2346c82e8d8710561cfc51b885f210a418a23ac40d08e91cfe19d85e91aee0bec0678f430b7219d422c8023084240242ed81a90e7e1ad43a7809b065a088a87dd0c321f6301c5cc8b6b0bd2328a87dd0930df207ac16b85e910560cec87a8a3710be418c1a9905ea1f32c145628c32a1ef07ac87ac9d31aee1c4c74782fa9ca7394c82150f38bd643c608485dc9ca7394c877c689206943b62c889a4a1b706c43635039841a082460b4ee18bd616ca729d0432072275c7298b51166a301c1a18ee117f6430c5b588171426333c42f83b321ae2e62770cbdd1dc233bc58b8fe310b62dac3d58b990e8e1d2424384850442087c5048f5300313b8658a8ad50ea21d5440b8c05175a284c50e8e810abe333c4e286370d8a3e1c42f87b50f660ee4730c8b92061394e83f8e611dc2436c72950dd8c6643aa729c72b10b6394c3d587971dae1ffc400905f05963d4486e4ee19cc2436c77050eb8ab21afa770c72b10be216c72983b30f56424c40a8a15143a35dc4e2905f20f20d0c76b82d70bd63d2c770862f1eb6214c36082cb035e1012870c1df0e45398686d8e6110be216c84987ab21c2365c3a3874908c2121c87190e5214a42ac831855f043e205450d8dff093a10a4874c7250e42439e14481fca1cb1e5c3ff50e39a2215e2870c85b0f5629fc5838b911ca61e5c3ff8801059643767ad8d1121b9437e0cf86b49cc317ac84f87510eaa429473090db9472357c40a90929cc33d2c16b885f2126418c40a8a151aee436c2d98ee108aa1c64730901b21bb33c442b50db8c5e3a048554ee19dc216da86cc5b310ae115467850d786a243560848332a1a70de40f382f6a19b091c12281c9043140e64eb85e9104e20ac3a9903917ba2fa45a88b3517f61a248618b6b06a62e6281cd039205e1a248195039a07241fa853c5930b2204f460b503985ae17a441387530eba20ac7298a39147a246c4e290390c5e20cc8538b2917c2430c5af83531719429e3b0875d0d7e41365fe855f174d40ee3a9875d216a157c5fb50398bd220ac19d88271e863b862d980cf0e320be41bb88569ca7429c42d49d7a01e275c3828ee11ca62efc5ee8be916a22b5458a8a8d179e2cd431882d72046217c7f183b9076e2dac5cc9039180e0d0c8668818a073413465950238b0628e451e8991195e40e44ac4e539ca6403c8118baf179a2c9457a8ab517822d045e185850c620d0c40c8a15142628744d08ccf138a186442f813d2075408e4198b4b201e394c81150d19b8e1682867cc371425408e817903305ae1c14811885f07720edc4198bb915922c248678bfea047162c51c8a3d132232bc6af8959138a17242e58815008203fc5de86312045433e40a90cd943a27148164e539ca64232865c75d0ea61d845e58bc7173a42663d68d951ced394e8078e5310662d2c4198bd721322f8a85dcfe316be32cc5c650999066403c84c8b2f21862d946598b92a1331c1480790cb2132182c82e50998b1629f484c90bb1ab1432e1b090cb130628f4414835d06aa3faa865c58b10261c142e485cb08c203fc85d909b0e9a20a415983552183088c01181d718b142ee02082d7176e18c486090999fc62d8c6598b909ca71d743b09099167e2d145a190bb169a2cf42c186311ca5432672b8e76a1331d843a9875d21322ec45cf8bd917aa160c75650c59922216a84cc7610ea61d742c5904d17ca2f847568ba0a09b162c16b87610eba204c382904d213217242e580ff2189431e31885a2a18b162c020846b17362ea431887ad10b6430651c8a3d132225644e29022a133260c6b28a3d137a217c42d905b07720edc3d68bbb159a40b2826c58b0ea61d745db90b517ee2c1456286311cee27044df8991195e26842d185a10c32185c06a813d2099) (q (ReplayFast.packedGroup 6 0x2c440f080d5234941ae39f83b9076a0edc8d6906b16522e3488291b8a377278c46351b99786160c5c68b5f06a62bf453a8abd05ae0df48658bdf03d646e4326864f237628ac48d8caf12b20bf437e86fb01aa22244698c1501f61a742e551bb97862bf453a8abd108e1e0c3bb88ad17ca22e45c690851966182c3ab8ba117c2119c6ac51b983d60b5c74b8a2b1e4e26444ac91790df22e8481b8be0a36f1be473651538ec620ba654c69d1951454629a85c8a1972bf453a8abd06fa454c88e8cb317422f0c877875d0ea6160c5f28be108d6432c326864f1ab222e4456877f057e3dd26acc69d1ab23712865c58305ae3a5c5158991195e39bc4ac8e430b42172439d841301aa1a7481c506b876e0ed41dc837d0c8a3a5c5158a2d144a28bc4c8891b195e27fc66789c5219641ac54c8ad91026458c45c892f069141ae58f83b516360d4c54c8a5115b20edc1dc82d71e6a451417c80d5199e41ac0f281ed2349432e3228e97145e27145128ccf1456246c1db83b905ae0df48658fe9236e07ac17e80d514c22aa45748f2722c6454460a51b7a29a34f45c491551c75432e8dc833b0c8a3a5c515899106fa34e45128ccf145e27148b18a2d13fe28ac657891b13223c9c1da82d720d607ac8bc82fd01aa432c34585830b96416c01e904aa2a3464c8868958a197441485b860b173941ae835868b0b06172c35f85c911c200f47ef506b876642dc8db85f70c1645448658b9d0eba21645e5855f0fc241ac36351b98c8a3a5c51789c5144a333c5158caf123626441db83b905ae0df46528f35228a434c17c81e101aa46e28a7d0b7229e3fa285bd105216d46e68dd91b915d22aa48d251bb8d16160c2e5905b007a46928dcd105156a2bd48d251b7996646d68828b5aa35b0edc1da83b9076621041b091ad16522b6454c8b3316362c7c3228e97145628945178d5f199e271440c833b23561a2c86a8b24a35b0edc1dc860f235a29d457e8be723670d0c40c91b186860b5c1be8a151a5635dc49d8e97108e446479a914505f214240f080d5115a23644838143235f09341b851ad876e0ed41dc83b310820d843228e97144a28bc66789c5234e0cec1a18ad116222e5c5b491a923571b0442d86bf035e14ac201840711720a0c47183af02aa06c28d4c3b30d1643545e651a78c8a3a5c51789c5144a333c5158d5f123626441db83b905ae0df479a914521a6329417c81e101aa20645688b11234b46648b1c68f22c5466645c91991829468e80186bea3432d343d68b48a33f22e460a911b231a39a42d0843b086622b40698888a33b1d646cb519b8df231a28ccc8ad085e22228cbc9791829465623f874e9117464c470871305c2222a8c9c6fd0df622228c8c68b2291463e72185050b4946362c385891111462e15c8406a17b1d743a98c0517f61eb410790bd10b946260ed825ca0970ee48255171924a28dc190885f1a1703d468548bf903228546bb90d3228a28744e28a13199e078445f917107720edc42c901ca2a7182c8a9518791c22744388518596561a143458b250212178c2ee84610bea2c8421c8815142a286c4e98cd91bfe127435e85a10b52202c1798c68a30745bc10f85e30d5a44fa70ac5f51c2945be10f8487227d459644c88bd12d2235407d80d508e610e42d2501da2ca06c480e423d85ae206450a8d7705f603548699145194a28744e28a13199e286c69f893b10ba217c348868f22ee45bc45c8c15114e238c48888ad11b6446c0d881430d8e0dcc2ac855d039e013c161823ca30322ac027517f807600fc121517d81420294123517b86422da28bcc4390b42202c6345177852a0a7c11f5173853630ca8b7c819142a33648b748bf9032284c667885f0d1e1a4442e8a151aee451449d8cd903c200b416b9173127633640f381e103d600b416b86432236443c45a8c15134a1ee414d88bf08260dac17a85a4a2e745ac8b985870b4245d620989a4a2e7224444688df117a050c14d8372a2e3206450a8d77228a284c6678cd910b62174348868f076e45be45c88bd182a22b488d842f22d622328b6c819142a35dc8699145143a27145308aa915d221747b483b71172305447188ad223606c408486c70bba15642fa8b84a2d7162406a8e68885f161c21785a0a2d30b5c5688b1122d2245c61189390642412405d836ca2d30b5c8a282f901aa2b44588904922d22492824c3211f7a412407e516992760db4892836aa2cf10a4393516591c6239445c911b22c735f435f516195c63a6c57b515f892a1b128aed1051791456e21c8716a2b317cc82e51578f5a2e428aacb8f21fe1d743d68b94a2a71d844135151a20a2f128a7cb89229b17dc842514b8fba1f6c15e9002a293160c2e551478b0625628a2c2d706f6035c17c473f8e7e450e41a9132a283067c202513f803a0064023513d85f205641b650e78e4a1c840eb90e6a277236c484824d06e202d40a151398f1244d289bc7950e4d44d63a88722a26720e460051318ef215743ed512f83621b0a896c1eb18f63cd2895c1eb0e2d44a660287ad17f5449e5468b150d821b14280806313661952892c29b1aa942c605a90b0a217442c1b6473f8e7e420a891c47f1869448631c9012a23f1ef43a3473f8e7e410a88ec5f710560d745c6510b928228fa85dd0bb10b643be3a9875d1f4b2f843d68be493af) (ReplayFast.packedGroup 6 0x1a2c6cd8a39146e246c6578d2b12763a5c7e0884706da192490688ad112e22c446c88cf245b477c06d814305fa06340f085cf0b96105c446513d9f8228ac512891b127244f2915caf114d2183c16b837d2456217c51c8a371236249c695893b06423a5c1b6818d0c924752915cab115e229a430782d70d1648a45d78d2b0bee45c2914c68f0d220b5c1be8e97108e19246588c31116a30544f5922910ba28e451b891b127647541b6522985ae0df414d87b506d61e1449e891b153532c616b8cb0a44f2bc453482d706fa489c3458d9b147228dc48d8caf1a56434c17c8e971f8248443249071a0e2036a913cbaf220a2e1a912caf114d2183c5de83431032488e16b837d142a284c6958d771276333c74b8fc106da217c324869123a91cbe397921ca44328bc4e286c0a1d71924875521f839609a4126521d90722cba90dc5352433173c2e480bf01f5485e342868b21e62c9290ac3b707722a645288ad906fa206450a8a13143a34ac6bb8ccf138a3a5c7e088471e6a192413b920e8e5f224c39791d1210e41cc7f4521385fa036c908c0b30b1e172a907cc3123fa3052906c7830efe2ed45dd920b8eba32ca904c7771ed947ce45991f3119e002c06d520785962022397c73f1126480c3975205819e16da901c34323ad48060f382fca3ff239460a81b123df154c3624d7f8d0a1a2c8798bcc8e5f3e6c3978ae920e62bc2397cd7f0e5d453e0f0824c9aff246c1be82d705f20ed43078d7f145e271482c91ef0c96057c36086850d1647ec301914ea3df35fc51789c5144a333c49c891b21a60b5c65283b7077247bc8fec68f22c635f432490450d8947be1be891b1e6a078416b82f921a647ca6bfc37d12363cd40f082d705f2434c65283b707723a5c7e0864923aa22b46188897120e239446781b101b6001445c868f049a0dc449f8941138a28fc6bf51e190722d928e8c83917711cbe3979059955241cc558472f8c1e47bc48e8d3f122e28ac74b864906fa211c7e08a39127a0edc1dc91d123fa416442d91e10e5e41cc530472f9d2e19241be88471f820ee416b8c3103ce09b43c1827306e2050c061800b001a2384381872f047d47863078a69170e47848828baea3fb1a2c41c915d172547ee5ac91c5175d47be51582d7194a47327cdcf9b1456357c8f791f990322c428f7cf9b1456246c51789c5144a333c49c8d5f195e47ba8fbc109026147be1be82d705f20ed440c8b69172e47bc325815f0d8247d61a891a8a3df20641be8f3503c20b5c17c90d30c1e47d4317864923dd47d656883b707720b5c1be916323e744ec60a4f9b9d2e3f04317864923da3e6c48d8caf1abe47ba8f8c5b7177947be8f682d7194a434c44b88cf06fa0be40678c31076e0ee440c8bbd15a2305434785b7177a036c05c80b30bd6172c5e651ed85ae0df45888af1225a2c048f5c0a1014e206450a8a1b1aee37fc17c80cf0b7610a422991e7894e2bb28e6c93d1d2e19247e083b707720b5c1be8f3521a647540f088b5239a0dc27cdd1e71f35476e1db83b923b5479e16b868b23d2479c6a78a88a3d3010401e8f6515a1479e74b864906fa211c7e0860f23c1479622985b2a3c73cd486981e118554786345893d076e0ee416b91d120b230c4869826d122e0dc46b2814323bf163c05d85ca9f373a5c3248fc1076e0ee47cd8bcd14da2ad48edc819142a35dc8698c31182a1a3c82c4f9b876a0ecc8ed8f9b1552477686b8aa0a3b7298486b8a58a3b311342d951d585ae434c17c8897016a237c0a14f9b9d2e18bc1da82d706fa3e6c1dc83b71f823a5c32491d520b230c48698921143e20648ebc83917fd3e6e5b48b59103217ac50a8d771f3616da2cac00b001e165282cca391382239482c8c14a3ab0edc1dc86850d1e43cc60a8bbd1862474e63d9118a3a328e44e088df11b222cc471868f20b335f482c506b83121b02449c73f20d6224c8da51cf85ae0df43da87b905362f945f0836b0eae24f44a0891b14623cd454d884703be3aa45ef51cd921e09328e5c2d71456289448d895912720db41b581d5049a01740f381432393035417e51c385ae0df48e38d57147228dc48d8d2b127645148698e9706da19348e188d91159471e16b837d116622e446f91c71d2e211c326864f115a32c6869826d1962245a8e3c2d71456289448d893923860db28dac83917c5224e16b837d0c8a3a5c5128939199e0db41b5885d10be0a6c44988e8a30b47145c448938c8a3a5c5128ccf10be1a3c348885d06fa0b5c49c836b05360db4515891b1322183c69c8c3d11262b6454c88b3182a237c0a180d705fa168c0e5918c9127264442f868f0d221a1442e829b1b36246c16b8893067a46148da8b54a383035c17e5185987a183c8c291c515ea22cc60a88df238147162fb90f0a30b2aa48828ab49127217c348885d0536246c3078f3521a6470c0f0889291d31a3c34886451d2e28ac6af891b1322183c16b837d235a2b6454c8b331172305440c88e911b630f480a8143230a017406b870505fa072c0f851ad8c1e46b28e1c2d7228a0be406a8142a35b191474b8a2b1236264416b837d1a7246b41a18ad11622305446d8c3d2383050c8dfc0d7237b0bf42d191b983c2463261ec589187946b63228e971456264469c8a2f138a28946678d5f12360b5c1be88191e6a451486982f915a2))))) (q (q (q (ReplayFast.packedGroup 6 0xecc1b08841200e2b445888b971d2e28945178ccf138a46aa888c3b707720ecc1b0884109ee3ebc74b8a2b144a28bc4ab8ccf138a4444344885b223a2bc455891ab170d4476344899107720b5c2c289590c2e1864298841d027625f62d086c10d7e13fc4be511195722be45ae8b8b2356432e8a6900e9f5f19147d744f7876e0ee416b8bbd17b6401c5688b110b0a1a2474b8a2b144a28bc4ac8957199e271430b861910b614c420e813b113222cc4bf88e709a606c427b86c2986f09a416b873f06fa30dc5948ad914a22a6459386350d12493c74b83b9076a0edc5158a251636246c6af8957199e3cd417c885b10322ccc86590871645432e2c280d512b2185c0e69244986f09a416b873f06fa44445e88c372196245c4908939199e28c41b6885f0c223a5a865cc371e92432c5d982d706fa3cd486982f91536077c0f080cf17be44745128ccf10ba217c8778d1b201d44765e88afd14ea2af416b837d06c2288474b87750a1218bc32088b11e86403c5e1885f0b1628e451b895912760db4391813f0ea6223437f8be0a1972f4431d8e97144a333c42f911d201d3d265e88be719ea0df416b8e9710323bd650a8a131276333c1b6861110bd30de5e883b9076a0edc5af8b8d18f60d4c8658bb3196620ac2f485ff201e2f0c5d0858b1dea2f7c5538a9b17ca245c7a48c369deb1d4c85d8be1147211ac77a50cb971a18ec74b8a2b12362a6c8658bde98f72f9c63d8be719ea0df48698be7225a2f441db83b915fa29d455e836114423a5c2848641186222d460a89eb0d321e143d98d72a34b24ec8e7511184d21cfc92a913d249e29c455c8af9244620645ed9111122e24846678a312452217a888d24f234a2a6c5e9924f24b228946678d9b22222f0292cd24f246149568d283b524aa49644908a311d2e18d492b5259a34a49541db83b905ae0df417c92590c6a1a2474b8a2f138a2894667859720b2496e82d91630d8240c645c815f206149661da9257a10e2d7292ac3b7076a0ee41d9884106c2473431a8e97145628945178d5f199e271440c8b9716d22c44568868924a70d448d5525196c22f145d1912317d547365ed8cf515f229c463d8a172399469616b837d234a493c5388ab915f22ec43228e97144a24e4667836b10ba217c6ab829b0d22471a927c6350d12492e74b873d10bd227e3228e97145628946af8ccf1032227c42f51a5876a49248d28bb116b22e1c31a86891d2e28ac512891b199e2a6c42d8bb519661d4c3ae8bb70f5a2eea8d2c2d706fa191474b8a2b144a28bc48d8957199e27146528f35228a434c17c81e101aa4694344858510b6185c4ac8531083a492c926c4d312fe018c5488010a49713dc35f51a581aa191474b8a2f138a28946678a2b13220edc1dc8ab915f24692924d1a717622ef4923c63524794916298841d182d490e0c680bb028548f667a8e96a41b063c8ea51cf816a0dc4449c299049909a6449860f0e7e09a491e8b289aab2bf453a8abd05ae0df49068be7248228ac512891b1272333c17c836d10ba217c6ab8159016a473c0c88d54a4830b5c1be8e97108e1424658923502ba059c1b6923f85f2246c49e523d97662e3491f8343247948fe5c68bb3241a48f68398be6a46b194444b89b0a41b33d41be8afd14ea0b5c74b88470e5e34760b38cc398f60be2397c5090ca226cc8e9806284d3224c307873f0e5e330c59182690676347442f8a391abe20548338b32a2e7006c4e44d1d86761a2c59291731a3a2cca8b9d217202909a65288ad905ae0df489e917310be28e451b891b1a5624ec79a82f91d2e0db41b58269039602d432488b5112e243c46f9235028545ce89e8a9915b20b5c1be86910d1e45cc5158a25123624e466782f906da0dac42e80b5224945ce3458b250d1e1a44342913d1532294456c82d706fa3a5c423862f0c921af479f8819166617a47a18d1b0b66176c067842908c212b417c8b21123a37fc24e4f3f85ae28545098d771276333c79a836b10ba09dc8b94cc385ae0df49068cc306760cf41a1923310be28e451b891b195e24ec1b6836b1a560b5c1be8e971f82211c324826d20ce183c5b48a8915a22c445cb88b1112e233446f8f3f245a2f3279fcb1321e6435435786ad078e3cfa91dc01b140948ce8338d7f9afe2da2661d20d0c1e0b5c1be913d23da330c918d13d05ae0df474b88470c9232c4620885f147228dc51e891b127627146528f3506da0dac0f0905b116a48ea620ce970c5e204c16b837d0d1648c4689800515c22bd42f48f4322e2033c6204d1381fe32946898a58800b1a441be884719623a5c324913d05ae48a444b8005007a2a8446f83210286249449d836ca4631a2c3429231246648de8798af4a4671a2c342913d245248be8798ab4a27b0b5c1be913ca3db183c16b837d2466330c30782d706fa3a5c423862f0c9232c48f6922f246d48ee8ea890f246948be9178a892473378c52c52338c1e0b5c1be9233198728ac512891b1272333c79a90d305f20db41b5885d10be078405a829b0d22330a919c60f05ae0df474b88470c5e192465891ed246648de42f8a39146e246c49d8ca51e6a0db41b588ad03c24754483923581060932919c6850d1648bc918d0f314d948be9119229244f2064568520d8c1e0b5c1be8a6915e22ac49129227067a2d645c39105175e) (ReplayFast.packedGroup 6 0x2efc5348af115622ef45c3834310de2eec3d988171166285450e88e71aee271488c916922d70dec7db51698362400c362501d8c8e40748eb491f90b61eb442f83b9122e247c6b288e121b727142e486c50832157c644501d90be0edc1dc83b31fc60d0c8e99097142a28746bb89c5194e416c80e8aa123d22ad486b8aa8817f02fc41a8b349ff30dcc1b6826b0536446c60a48bf90b2495c3ed8509186102fe45f86bd0d161a1430782d7017e3fe40508b1115c22bd41a19097076a286c5098dff18460c8480580f5041e2c1470a85250bc53fe6345868f0d223fe46038a8915a22da41da833d183e45a41bc8b97223621bc60a87b518053fe634782d70686474c84b8a15142635dc6118ca7223649841da8aa124ad02fe35e868b0d0a495484b80bf1436028457a8dff021217742f185f50a4b11842528aec817f1a2c34786850c1e0d0c8e99097142a35dc653911b017e08f40208ab5021217742fa8524817f495c41a8ad480b709a41b0805b017e3f8c7fc8b1b16b22b8492940bf85ae1a44347868b017e2b6454c8b3316462c6c80a8819076a307c8b58a131846412205fc68b0d1e1a4416b90db15e22ac45de8b5906860ed460f8819142a284c6bb8c2320920c848058fbd0016003405980bf041e305417d89a503d61c0a86dd1f50d161a3c348860f05ae436c6038a8915a22da41da833d183e45a41bd8379172e21bc60187b51172400c47181b10d8e27044c88927187a412286dc2d72356425c5098c2321b6498611e803d007e0c9c550423d8686425c50a8d77194e08f286dc343212e28546bb8ca7143a27146af868f0d220ed41db8fe916d62a8443788b923b62d9c471855d21b5497e0f082fa80b7016c90e4ed59436278c39d405b84d2016c8e8925f16223b5482d525fa3ae494e42f83b707720d0c8e991ab212e285450e8d77138a329c80e86c10d7e2b5455481b110de2394566855d1861016e02d88bf906a2efa02dc26900b6217445f91f5814e028c58886c71dab362c84b405b80b647d405380a31da922fe345868505ae494c48d896f1abe425c6038bcd021217742f185f508c22eac45f837b01ae451417e823b172e1294437855f180522fe9298d5f212e1a2c5e68685021217742fa8bab0bc611845688a89180e264461e896f0d1e1a4430782d7117e2e5c4df886f1276300c3da855f182a127446d8435028630c41bc836ca4a7494c8d59255906a301a929c9c1117d45b6003824c917f1a2c30788bf179a29b455a823c917f1a3c34886850c1e04242ee85e30bea11842928c0715a22e5c5d5886f18061ed42af88b922d914961a19097142a286c6bb8dff194e08f401d8ad515522ab44379065159908f61a188bf0479016e8fa852500b547d66af909723ea2e5a292c68b235614945e651ab86862064629914480b7270434591ab00b601849298bcd156a0d0c8ed52538d0a474c5688b97021217741a885f524a5474e1a191d2a4a727041db868f0d2222e447181b10d8e494c1a18c071756157c601886f172d494e030805b23b646a28d5c3b70d161a3c3488525179e29b455a8b8910de22e48d58bca8e7f400c86d45258a4a0cec1a8873ea357400c8b6c8e321b51cfe42c868f0d221a148b68b968a4b0ecc86a42698e7e09a42928b3f235649545a78e03168a2d0c344863510820d847f1885f166e0ee41db925f145e271459d885f07662b7454e92531689497e5a28b430d12217c1db83b90c6a0d84510884904f20e045a78add153a29546138b44a4bb09341b9525986fe211c136836aa1231ed4848525787720edc60a5255a0e62cea922cd7d0a6a129250cc783143142be16e90aea4670f1c91451ab84d242ea865c85f076e0ee442488450d7e458c1bf85031865309e73f90ca92fb083c61388168a4b2b7452a8b4506c2191485d8b430d1216144be8b4f235628e451b8a3d1a5626844e28a211092186430b827909fa0e041b3806312b225fc20e84d30a4a1afa8d5cb430b0a2d14344864515ba2a7452a83611fc6217c42d8b3707720edc59d9233168e4094510884904f246ac1c083651862186460a8957137a458a812ca2b144a255c30c8617027e0da4298902512b125f62c286890c8a491451c8a37147a264469589a1138a212430c8617070204f41b3897d12b14916344885f076e0ee456e8a9d205a26fc6959244a49714342bc5245876e0ee43228add153a2954424884506fe0e0470089c11472432a919ccb30eba1d4c8d0522995be006400e801b139d46ae3c0877d168e482c5a6511d8a6a412a888d00b166d432e8b188b9241e238c28190daa17720e45a54c37899e185a4bec41d0d7e14944be426984d20d8439f8841186e42ec5948b270c6a493c74b83b307720edc5128a2f199e271458f8b29164e1a2454c8ad9067646aa85dcc3704d21cfc19e8343217644745e88b5f17ce421c8658bb310be18ec888511da49e2d745ed925721963ebc92551118e7a3a5a85dcc3706860cf413482d70e7e0ee41db9111157a29d457e8bd116be2f9c84390cb176618ec2c28e97145628944ac8957199e185c30c885b0a6204fc60a919321762f7a888cc3706860cf419d82690e7e44442cb9233223a416492b86351d2e28bc4e28a25199e0edc1dc83b310820d8482d908723563fa288ecc3706760cf41a1873f04d2444491983b70772)) (q (ReplayFast.packedGroup 6 0x32bc4e288e915ae2eb42af8de9179e486c4168b6b076a0cf485e926d1df937a62c585cb0d8a03d46f44efd85ae0bec0678efc91d318cc51d89ff147239bc7938a3700b6450c6bf826917ba0d743018875180a1a2416b8f81148e2fec51a8bf303d61be43d688e921e93e065ee83b3076a2dac86a8a47146a2f3c5fd8f8117e518ce02d91431afe09a45ee835d10ea30143448a8d162a2b542cb8fe310be216c5b583b30f5a43545fd8bcf148e162c5d6863323d2058c4ab89bc9f03162c37c89589dfb3e0409a4d7f84d213dc02d4c7b8a7a15f24b1c689171523a65468ad50b2e124c5238a3517f62fcc37c8efd226236844d28713081a08c4104843d0fc2256c2ab8963110a163c23848e385ae0de4900489fa29e3da227bc86b20bd016e02d8c7b16662f9c44f833b067a2da44718bbd11d22f6c27b924e91d32f9c3228e97145e27145128ccf127228ac48d899106fa0b5c474885f10ba0db41b58d570d220a6c8d648e996222b445448be705ae0ee41db91a924b6458c17e85a32372495a471cc7b1666016c44f833d17ce0df46bf88e9200e3a5c5158a25145e246c49c8ccf11c53d263c4872091c7271442f83b707722c4456882d724b6458c36082fd24ae22e40f081e71212238c0d88157235d23a663d91d6913f2f9c599837d05ae3d247cd8bbd113e191474b8a251272333c1b6836b10ba23a442f4f4995a22f9c599837d05ae47b45ed90070d12493c74b83b9076e28ac5128a2f1236333c4e292749e7f222492b4c7b80b63cfc5948343236a31ec7a448e9853623a279fcf3f0686016c8e68b270c6a229474b51cd8686487279fccef00b6473454c8a5115b2485442f8d570d22206489e837d142a34ac74b88470c923cfa8e6c05b244647347cd924f244a2ec2911c6452479469e6968e969f3749248d38f9aa39b016c923868923da473440c8a7115f2488a8f6c5971f3644f42cb8f9b23d9491e2cb885f1f36491c8e6405b80b6247a66ac75119a9486e2f58351021243541f48132a3d318dc89344d1986222b460a88850f66134429c405b9c06016a0b1c55f1cee058c36251db9abe425a02dc05b208540b681689a4a24f04ec30c44fb8c3213ec30f502d87720edc45e896711aa495c90c85cb08c21064825874708e6002c24987030e0a1dba02dc05b123f424c603488385ae35dc4d082fd01b6003409f872d89a6187a319c85f07720edc42d87b31166239c0d8858b24ae25e44658fe305ae18cc48f806106f2079c17e80db001a04fc90884d31336268430f46338b160ee41db88b311ce495c8b48c31138226fc3198caf134218642e5813f2095016e9388fe300b6165c134872d15aa2c545468b3510fe2dac1a8888321e62f3c8ed902c91073f8c5b58b3510be0ecc4418fe316d6217c1d985970c1e40b486a8bcea05b0d0c58a8ad510be0edc1dc885b1fc620648e98a15142628746bb8d65138a49dc89381b111c6234490d88b88e5b1cb483c4883a1aa1ac2396d27104d21cb43ea902d110544be801912ea05b0d0c40b8a151aee44646538a1d138a217c1d98fe3205a2a8486b91e88e5b09a4938872d10be0ecc7f1926524d620d4358927921aa0d445748a6123b70d0c42f83b70772425c50a8a1d1abe35dc4e2927723b618cc36091631cc1495636285010d8141be110874e8e5b0d0c938885f00b6165c16b8269106a49f492a92791032162c50a8a13143a26946bb89a11aca27143968ca70b92172c0f5906ea4fb3f8c1a1927d102e285450e8d77138a329c88c902da0b640b293ecaa121e647a293dc21b066149e65c5886f17b147a68f48ab4a05b216c3d9885f076e0ee4816527790be0edc1dc82d706f645ac93ad25b05f140b681688b322d6239c8b452738bce176a938c68924d249be8998bdca4db07ac5f94475894a11d4253526b959a21bc55452698d12499e41a902ea0cb010401d9065155949965aa886f16cd30961078817184a402a931c1e124c3036c17d5255876a436c4379253971243cc7f4516b85ae45aa8facb55229f43cc5c45125a29e0dc286dcb6721e62f2a02dc05b208540a63aa8d96a03b0ed48788b5e917f1bf437d8509185508f616b82f906da0dac06a8191224902fe92b88bf0a0230c2007c3b7076a0ee466c92572096466445e88b31862003c4b389b70d42160c2e689a50b421c0421a847280b70b5c134805b017e217c42d83b9076e08f459a8ad915322c9c5918b1f0c6221bc80e8b30847b217c42d823d177e29a45788ab1177a2ec45c3834310de2eec3d9881724ae285450e8d77138a446486d86372051436e5588af114d240b642f83b70772216c3d988b311ce0b5c8b4925b06f60be211ec85f047a18c4323864314e22ae457c8bdb0686425c6af91da847b217c1db83b910b60b5c11e8c0717b62b445888b9710de300c80ec7b324ae3b964bc8585205a27044df899112b226842d0861708263b9211ed09724a628744e2905a817f1a24348868f14e22ae457c8b2717ba2ec45ed91d3212e46ac11e8a1d076e495c4e288b31716446c473886f03622f6480186c680b70b5c134805b017e407459a8b3316462c7c323886f1662216c7f18b1b15b2217c1db83b915321ecc45988e7163e0ecc0d8835121aa2c942c1881510b61eb442f83b9142a284c50e89a51aca436a80ec85f076e0ee442d82d7203a) (q (ReplayFast.packedGroup 6 0x496c69ac6490c8a42743d98bba98830edc1dc837d1d2e3f0442386490c8a29a45788ab117761dfc84e88970f66239c42d8a3d138a45a257dcc6d241a4492002c4f706fa210402d82d704d2165c002888115f61a1434486910d16494c620913d246228ac512891b12720be4858836c98830cf48fa4afb86fa0b5c57d924f10be28e451b891b1a563a5c301862f246216dc19d80cf05fa07ac416875d171d2bee1be82d707720edc7f48a6115d22aa43018355105a1d743ab8763171e2e445c281eb0df2155c45c8d9114563c9c48d871315a73a3c17e45578f6e11a478b8dc4888316342e4400990722e4a002c05b09ee0df442082d704d200243428689000a403c57d85e906ba20b48798ad316ba033c1da833d05f235dc8b840058d161a44344887506fa0b5c746800508820cf4620913d1456289448d892712720be4190836d016a03f469a924288831a2c34786910d121a141be82d706ba11042ab8efd1d2e28ac512891b1272333c1b6836b10ba1ed404488b3121e237c85a814300ba056412681e105f942d600580b511c6093277ec68b0c061a142ab84410d1e1a441be82d70c5e192432586bd0b6e033c77e885d147228ec48d89ff05f20bf481dc2370fc13bf61be82d70f6a1eb460a882d1dfa211c5158a25145e246c66789c51566238c9074efd8efe1ddc8d48c30800b1a2c30186890d0a0b5c5428b0d1796436c879833d000a34ac8b84e8d8d161a141da8d7f23c2042462e4d7f90722f2255bc2bf0efe1f72559c02b005a0bf22abd22f1541110691b8ae080b302943f0400989ee0df402d82d704d20d84004805906ba110451c8a37147a249c6578d2b1276271474b8fc114422adc32486350efe29c457c88ad11b2155c1b6924315663bf45ae4ab38c0618d451a882d15ae2e7c3a9921b17aa2acc23585ce8aaf192431a8af914e230c44728ab907720edc8b4444189ee002442f8fe307661104020803d1572477431a8ab51d2e162c5158caf0ba1110602c885b0f5a1ecc42f83b70772016c27b800906ba0df42208a2b144a28bc48d8939138a155c54b925712121b049048e60952f029c05186c29523217c1dc8fe31912412c2e84557888228bc4e283b7077218d457c914f11662e7c4738d7e88830d8474b8fc11442192431a877f14e22be484e405984d2016c27b800910ea2b345428b0d17b2180c1ae8635249e3a5c1d983b9076a0edc5158a2516ce333c86a885b105a2f2c2c58e8d204a2ea45f78a972425002602d826910ea165c27b837d216a28e451b8a3b1e4e246c4b78caf1cde34ac49d89ff1d2e3f04423862f0c92491c3bf877706ba01640208a411522002401d8ac11162180c8f2895f155a11042af84a080b30df442387770efe3a5c324862f1f82183c16b805924620db41b5833d0c0616dc06782fd005a08b411b81e120761eb439d87370fc21bfc05385570abe22c44b3888d23be11c281dc62f0b6e033c17e81e1005a183c2cb882d235a1f8405388b1112e233446f922d207546b63da824d121e22d441c8b0880b30df4423877f1d2e18bc7e082d707660ee41da83b700b2180c8d685b72006033c17c82fd046e1f843d987ad239901661db83b906fa0b5c30185b7019e0be417e802d046e400c3f087b30f5a0162801c0a72005491e16b8a85161a180c2db80cf11c60bf4912c8b503d648564f58784a4271d4c5fb50b590ea217c7f1885b07660d7485a8041007a00ec5668aa10f5a2b1452190d5155a2ad42af84a50b9e48066b2896aa16b3f8c1ae885f076e0ee41d9885b10ea3b943d987ad216a180c8e68a2b144a28bc48d8939138a480457090d515e948061db83b907660df492b89092402192c360920980ba0b5c0af8157224a0bf2900ce610d8218bc32485b7235a033c4718c30a077157c81d9250a39b180c416837d1d2e3f0442386490efe1ddc8d690f90ea62d8486a8bc4a35b296486a8a6ca16b0d7443a8ee510be216c3d987ad235a32bc48d8f270c060162513c46124310166307914f0b2e0df44168a2724ae47344ae805900be192c7e08a2f138a39dc85a8ba303d64822513cb050ea62c0482d8777144e26fa8e6c37d05ae495c4658597239a07ac90951cda39a47b641c8beca39b20b43a991b990722fd28d6c85b0f66217c1db83b906fa27045158fc1108e1f5c82d8e610d8946a653c875314f9453e1db83b90b2e0df416b84930bfe291c53e8b0524ae22e4514895d17d607ac3bb8d9114562894793891b12723db438882fd00c2017c37e913a9dcb20e45fe4e8d8c062c34542885f076e0ee42cb82d70926290c5148bf717de37140f586f924ae22e44ae8d9114563c9c4ac8e8d0e2616343c0843c9b230df474b8fc1108e19243c188ac8c67173c4cf8dff20c913de83d805b04d218cc27b8bbf17322a3456a82d710ea30148998bdd0d1216143188ee5147228dc51e8959134227148f486170c3239dc1ae813f027a2eb46c88bf3204639ec5e74ee58c621a2443a8c05162a2b54772514386ba290a87ac461217b160c2e450078abe1eb43ed4f9b8eb6365a7c0d13f02160cca772c2d710be216c1dc83b70f663b9460a4efd867a0c82521c60b14853a6608485f71d3137a620c84729aff157c3628163036123a62f98c1c8c6735fc5cc91431afe2f74344805b04d221d4602860306ba18cc51c8a3d1236) (ReplayFast.packedGroup 6 0xdfc423522b969e2b7454e8a55168a205450a8a13143a357c6958ccf138a3c748658635243b42ec5a1521b902a2d3a90bc3b7077227d2909c9f70f753bb6776885ca41b03ec2e54ff985ba0c848248589016602ec7fc8e68a3fb04248fe84870bc547f61a890d5079248ca8fdc3b3076a435c59b51f5876a35a28eec5f521e14736107900aa397016c84151c98e02082439b51bd8b6646a6211850f08b146164ae8c3103d23db28b4c9c50d85453e31785b6a27b077c8b3512f8b0a1682629cc53212d43d62318440a03b234444284632431312e06785ba9107077c625473f8526091229cc6630b6d016e134805b000a14e443a8b8c8a730014134805b0e7e2fa41be8b2915fa29d455e82d711022f9429c8883176643d442f8d5710ba1ed41ae901d1456289448d893906da064460a8daf0c1e161480789590bee436c5ef90ef105943d65d98a371a56407674b863b1e2f46d45e84d5583aa0932441c8830d0a355419e8b5f21e618526aac8830b2e0df416b8aa71aaa2f7c307900f0bd2289c74b8a251a56333c8b8885d16be43bc1a9882c944f0b5c31786111e860db4067923e9107165c1be8afd14ea2af416b885f147228dc695893b1d2e211c92c836d06d61dd43be877702ba48d445888b500c62f7c456813f0c262334487897f12b207541268885010e1bfc5f087530e46077c441453984d2016c002873f11022f945f48b29076a2d7c1a985391766289c342885921ea28ac51689ff1e2e407448d912f178540762fb901ca25f2af453a8afd1766444c92b899106fa0b5c2c1895921b62f7c77e8ab71766160c57e8abd24ae29d416b8ba1237a1684892c0d7086a4272889c64d0c9e2adc84e4f178d0a3c5a87ac685076a2d7c1be8afd14ea2af474b88470c9a193c3bf909d1e2f471434e8bc2944f00145d9805b076a2d7c1db83b9076609a439f8be906fa2ca457e8a75157a0b5c5698f1714562894667885b0f561ecc3d69257117a2f8446a8a2721aa2f0a513ccaf176629d455e858312b2289c5ef90db83d647248c94a27944e426a858c3b50c9a193c84e88e301aa412c8a44f1785ae0df45948bb3157a29d457e8ad3076a2d7c1db83b91d2e211c31d864d0c9e1dfc3bb88b1213a2f7c46a87b310b628e451b8a3b195e24ec4ff8afb1dfa2b5c5d085551e2e1f845e18237021217dc17e80cf02613c5e23392189dfb182c5144afb916a243c1be82d715f52b4e1be89171242333c518885b1d2e211c3d9864d0c9e1dfc84e453980b6001456985389d1f1bfc81c4d358efa1f6a569c6850c06407430ad1b5201d14e602d8269000a1cfc44083b516be0d4c1db8be517d20df457e8a75157a0b5c5698a37147634ac49d8e97108e1df43bf877717c62f7c51a8ad71742180c41690ef0ea62f8441c8bd1243619045e1909d115a119c2aa8557120e14e43808615235d2b4e1be8b2905ae216c301882d21de2f7c0f58777108e28ac793891b15a644aa39fc86b171913de6ab885d03c2064414d8c80800b016c13484f7000a1cfc59186451d2e28ac5128a2f195e333c4e28d35076a2c6c58f887516623a3c342868b238a2c92747c85b1cee1eac3d68b21165a3e6c3ad8b251b2343d43a3473f800a13dc39f8d35a49e017239fc05b000a2a6456c84f7102609a41dc83b5076e2c6c58f835310ea2cc43019217105a1cfc74b8a2b145a289448d89ff199e216c3d987ad11722cb4488892f148e1d4c1a48b21165631b42af877703da0b043f1473f8c6a017690e8b26800b13dc02d8269000a0174927837d05ae34d434286910d1e1a2c6c886451d2e28ac5128d2b124e333c42e8e8f1b5e2bd439f85f7067a45c2747c03d007e2ad419391c5154136be16b8a2512720dac14d836d1456246c55980891166305448788df239616248c6814303c247026c8cd350d161a149278bb123f60cf489e922a9a6b217c51b8d2b1d2e19148e88fae98831c8c393876108ad09266d78e9680bb0df416b83b9076e01745c38fe914c22ba455486451d2e28ac5128a2f1322246c66789c522c6495c8de925b0d0a1a2c8c2405d876a21d402e86850d1631048fd873f04922a848e28ab48e7f2b848e28af484930ed434286890d16364416b837d1d2e28ac48d8ab3144a24e44c8868f076e0ee492b88bd11b634d406a80d702860dc439f8249231a22344ac8e8d8826168239fc2d71d2e0df41dc80d70d1e0edc45988e71456246c5598a2f138a1cfa6c8cb67238a2f2a69acab32379310632291fa952f36bc17c405d86ba01746c8423b9f362ad202ecc41144a333c42d8a2f138a3a346208a2f138a2a5c5128ccf10b628ac657891b076e0ee411d805d11c6496c1da83b30c8a2d645dd87b324ae232c86a80db24222eba11dcc41145e271454b8a25199e216c16b837d1456246c559893912de26447938d351d1e3bf402f80d705fa08ec0f081eb1e2e42c48b19256a16326444ae918d12b2444c2d34f17a48a168c8c692569dfb0b5c1be891b15660edc1dc91fd1cc21b02747c85b05ae2acc1db83b917761ecc92b88b312122574473912f1cee017c9048b9b0d86182c3eb8a29176a07ac7b64d358c9634d26c8cc41145e271454b8a25199e216c515891b21a63644746cab1159a19143d68e77158a290c5564a9795e2191454b4d9186fa0b5c48d82f9156649dc42d83b70772)))) (q (q (ReplayFast.packedGroup 6 0x2fc42e87ad17f6496c3038c1d179d003e1a18817142a35dc88c82d7194a286c69f89d3092609a40079251228a22dc83a81eb191245f417d8c31221a22a44d2804f0df61bf4121803f185922de134868505ae0d0c40b8a15143635dc652925113c6499c2c2908d0bda269434d8699143a20cc2ee85db01ea118423f847b0f9622dc9418ac916121eb4747873a916f161416b80d5027e22da944c0ab015e1bd2928c343102e28546bb82d724a207ac17d80cf1bc217e4940c66d0b6d494683a92511bc1003e24986bb0d2a003c9405181808200f42e6400f8d2a460400788351571460641a8af8801f1a5434e869f0686205c50a8d7722320b5c6528a13199e359450d8d3f13fe24ec66c800f10ba1ed48c0528791724a16453804ea5030d0c40b8a151aee0b5c940926b0bf219b441a920517a54a06928926b906a2ec2928c5f924d5462e123824305220b0a47cc493112a09a493f88f915aa2c5460392470686286c5098d3f199e217c7f1885b07660ee41db8b6b0f5a1ecc45e88ab11ea013c0e183512316433247cc26911f2424a8e0c063131145fe16b837b238130b616b90d3228a0bec61688ac991310ec3bc912a91f3124c16b8343102e285450d8a1313a635dc69f8d65199e329442f8fe310b61eac3d687b32502378447c928324a207ac8be82fb221a03548bf888b24ad23e642f83b707723f8c2c189a50b9210642398c8912d2028405288f921994a0e8469029213d4a0616b85f90cda479483a920583d6481417d527fa14a301293aca15212d499641a8bd8912b09a444a926524e949f68788b54a4f322cc60a89b70d42161461884350c72168293bc5f121e1499656b82d710e22b5458a8c07248e0d0c50a8a131aee24ec6118ccf21a62a3c0e1925b179e17c47328b6b076a0c848058c1f040e355c0ca829f0112412448780bb24b939666be853309492a3e9238a13199e359450a8c0515ae0b5c42f8fe310b62dac3d587ad0f66070c1a88a8f179e17c472c4a8f96d62fec58a83b715aa0ee445988d718022b5c90c84610e9e1d1c110821f0ede2a3c5df858320592a3e58b8a8f0bfa04d409980e3020a282489f844d1efd2256134889524ca49d682f887ca4e30d0c5cb518f8d2a499a8c0c8bd2302463a936d0f1171113de1b684f706d549ae33691e4a4cb1a144388c07180a491c1a18a151436284c6118d65199e02fc42e87ab0f5a2fec303925b179e11fc3a785e1040a04248058b6aa4b7300434a883917b9463e60a890911b644641a182d70b06451411e88e11862463c16b82f501aa090c0a181d324b902fe4ff8685076a2dac30380bf21e22f3a05fc3b516d60d4430381c310b20ecc6bb911906862a3458a8ad50d0a1aec34a8bdd001e2efc32c92530dde2fcc2a8912d0fc20ddc15c83fe801f1a5434e8d7719b20b5c8a280bf187a003a929c65923c9493e2f68c1c912b225442f8a391abe491c4389097172d225644a8a391abe491c4388b972493406c40b5247a12e301a44ac895248b417c5cc489590b61eac1db83b507720ecc24982d710e22b5458a8c07180a2dac1a187ad0f66205c5fd88bd142a286c45588f51aee34fc02781c30c0e0d4486682b907fe0ddc89682f917e6033c3aa812f0e921d1c080821f08f22822134c26900b63fe444a8875167548fe23592378e6a202c2e452338eae20b244ac05b168a2254344921c9ddb1ed415e8eeca46344448fe88ad245f19243be8844a3fb192c8e5c3811091225613491cb1082220402d8b4d1ff22d1458c889523fa217c51e89c5169639dc31a8839168547f602d8b19168a472c7fc8269108222045a688950abe2b7454e8a5523fa216c51b8a3b147a34ac4ff89c522221f6c3be83b70772058c61891fea3fb016c1da8b3707662c645a291cb1ff209a44208881169a22548fe8b4106a643528fec7b30abe2b7454e8a5523fa28b451789ff138a058c875909d24571dfc90dc2bf0fc547f61db83b9153a2b743d988bd11aa22e43d68b490f560ed452a9111234632bc90c846121362aac324864b2139468e4e08f1d21d622b2888c37f1f031dfc423489595ba2a7452a8b3d1f02217c51c8a3714763c9c4c888ff124e32bc7378d2b13fe468c55b921b166e0b748fe8b492392083c115873b0e6e44441938b47083239ec5a080f901ee11bc44a888911de22a460a81f3009e0af412051fd86ba47f290dcf8110be28e44938caf234628ec4ff8a371a5639bc4c88f2706a647f45a4822b1dfa2d1a115cda10eee08ac63351fd8eb6291c59f8645108a2aac3ba8e7b0e422d042148e44a3471eac3d68b490eb63e6c3a48747168208142309111148e42f459f511186760d4c8884f8195ba2a7452a83b307720ed41db8b3706a63e0442d8a37147628f469589ff138a2adc8d1864b0c8a452c59f8777146a2d1a8d1c8490702468a7c0cadf14ae1eac3d68b490eb61d243a3821f044211e423e8f81008d47ee35f8e9d10893fe68e5884100b62b7454e8a55168a09a45a7887f23f6486c34286910d1e1a2c5a08815142a284c49d8c23199e21748fe8b37202a0b7419080f50bba3fe42f58b3ea3fb20545098ccf142a34ac3458b410d221a1456e8a9d14aa47f43dc90f3245547f68fe8b48a4572cfc3228849108a0dfc1c08c26a43747ec42f8a391abe486a8fdcb4524561a2c8fd8b40a45b) (ReplayFast.packedGroup 6 0x30c44568bff11a6453c548ccaf0b1604f409f895901f607542e88419110928c6267834316222b445448a91122e24846678a3110b63a5c88887b317fe24fc8a74a91876e0ee4267834316222b445898a89067a0cec1be82d721622ef42c18a91147228dc51d8caf1a5624ec4ff8e972222480c327864d0f66225c45a88df11ae243c906863b25660bf2906c58301aa4832959c2d703c208dc12687e106e2149c92185d09523160c16b885b0f5a1ecc47180cf01aa04d482580510926480c5158caf12b2174420c8a90a4073a5c88891ce91c7495c1be82d711c60bf40f081eb239e3a5c515899112b2169c2098702a39f193c326909ca163133c1a18b1115a22a2419d837d05ae165c9018bdb216228dc51d8d2b127627fc74b8847222218fc32087750eee24fc456889717e21ecc48388cf25660bf406d800b239d4ace0ef82370e4e1f842298555175542c62c5885b0f5a1ecc85880cf025e03d42e5899b1a563a5c888893ea163495c1be82d711c60bf40f081eb127e3a5c5158a2512b2255c381841d0c2d24fe31f86412139133e1be82d72562329417c90d3127e133c42f8a39146e32bc6af8d2b1276205c74b836d16222ef4327864d0b3618ec45685cb11b2490a267d2b32162162c8d384cf147228dc6af8d2b102e3a5c31d8bbca34f2c4457884d1902e18ec8d344cf90b61ecc63681e121a60b5c1be82f9194a2a9c92b84d1102e2ef48a280d50c7642744448e97099e4ade51289570c2d134642d87b324ae24243d683b707720b5c1be82f9194a285450d8d2b134a3a5c4238703083245ac31f87d7234a1342858c3b721a60b5c65290b1147228dc6af8d2b1276205c74b8b11177a193c95ac64d15f542c61db83b507724acc42d90b10f5a4aba959c04115a22ac4867c8170b06433a957cc6d03c2434c58892af102e086450a92b311e542c642d87b3076e0ee463681e121a60b5c1be82f9194a495c959899b142a205c5de9145216244ec74b894114614ace16b837d05f234ac49d8e9722d644ea958c37d122e24846678a31143e217c42d8e97108e444440b87b317fe1df45448ad116224274320914f90722f6a49fc37d05ae0be4067929b127e217c51b8d4d9a56453a49fc2d706fa0be463681e121a632942cb893f147228dc6af8d2b102e3a5c5888bdb22d618fc4568897120e233c8d280da927f0edc1da8c6d03c2434c16b837d05f2165c553885b0f5a1ecc6a6858b127e23cc10c92af24ae010401e8ad11b061742957c0a1014a2c4440b8cb9048924fe4658909049a4ab41b8893d127e25644c58703083a187a956c13f0276036a6a6cc6d03c2434c16b837d05f22f6c6a6881722d6469a955c2d706fa0be4067914fa29e3a5a6a6c3b707722f6c55c8af9102e495c50a893b2275314e6018d4d1796314c1a1837d05ae0be406781c320122d9c91eccef1fc540261a89008a23b0df416b8c5305f2033c2db862f247935361a18b0d159a0df416b8d4d1776160c84b8a15142635dc6b28ccf05f2452490885c910be3f8c88e885a9a9b0d0c6298d4d06860df48968bef161a2b3416b82f9019e4a6c5ec92171aba2ea290bc58b0686205c5098d65199e172442d846b08ce485a954c5a5254f339c4c052a583861bc2951c583164520be29d857a896721dc0e1835d0de21bd44178517096614f42bd52a190ee441294fc4ad08421162776cc1524ae3bb294ed29718294a6e32c85b69187230c350529986ee3cd294bd19311c14a3e9479244a52b1bc437b853f0af54a3e007928b04d14a366598b6aa5171824944c87720a5496e66e85a4a48f17bc5e44a8f8ea632ca47cc85b0f5a2fd2007c00f20f522de35586a9227d225621480cf0b49003e922800f15ae225416b826924fe22dc6039247151e0d0c50986851846496c0e18bcf0be202fc37886f516d6145c1da83210af603d429e85e0916f09a447c88b7212549e662488c6a31f27fc3ed48b795ae463c1a18817143634fc945929324a2284c66792831bfe28546bb8cd9251a22dc944885d183e0ee4947911906860b5c65286bb228a49e46be8533093a10e45e280bf16c14a3e1a18817142a35dc9468de0a5130d0c40b8a151aee4a3450d8d3f252649445098ccf2506446416b8ca519b21aec29b92670d364a249475293807600fc560929183d6090a947c343102e286c69f9251142a35dc88c82d7194a274c5da8ab1225a30541bd8c310ef210dc89548b785ae35dc65289d3155a2e8c5cd81eb19120bec88688b713494a361a182d70cda41d40f582fb019e20cc2db85e517914a2e1a188171426333c9418a151aee446466c8c9680b3029c02c4c978d0a325c16b8ca50d7620cc9338ba715922c245dc86990d364a268a29278992f19b464b80ab015e1bca64bc83317922a0c64b5283876e32ae3da885c992f17946558c970f471e843d15251a2fa07ac58050d983860d44201502d867a02fc5b44cab8cda436247cc26921262b5c47c883319553a3e3c88035006e1c9a655c343102e284c6678bc9017e3f9260ecc1d251130b6019803714d619b42de4c1d815602bc65586f691f30d0c40b8a13199e216c3d987ad0f56217c7f182d7142a3594419883517ae2b245848bf50b1640b245bc6fb0dfa30b205fc1c30be23992007d24511f249fc48f868504d20d0c40b8a151436284c6b28ccf001e)) (q (ReplayFast.packedGroup 6 0x21c85a8142986f0cf43ec815d1a9a22b473782d70d7630dc91a87ad239232026a6c07700f201ec574917b160221dc8618c9921f12b4e48d82d706fa0be463681e102ba2acc6a640d1876a45ec06841cf8eee1f8a068d125076a1f6456980d1144a333c42d87b305ae0df4515891b15663c9c1db83b9182a073c0f5877721b61c420e7cad3144a333c42d87ad186e073a068ca25199e216c3d987ad145a27fc0e783b7076a0ee41be8c370eee374406880a7014a1f8a068ca2b1e4e07ac38886fb101644ac48d82d705fa2acc5128957127228b44ff8c1501a2232c4bc9025255a14143964dd1955221dc82c40d19e4e07ac38886fb0dfa44ac48d82d705fa2acc47f8c15117a25748c988f501a208648f98061057e10f43f1849b04812b4e0e783b7076a0df416b8e97108e44443be87770fb2453c8bd8ad30c8224fc45a88ad0f66243c42d8c37147228dc737893b239209341b88c81827e184c44286ff12b12b4e1da837d108e1ddc8bd914f0fb21df48888e97039e0edc1dc8c810c9e473c5698897116a237c48787b310b628ec4ff8a37127628e473782d7186e472412683710286035417e822d046e1cec29387e0990345ec8a787d905ae1aec91a816702ba30dc3d6885b147228dc48d8e6f12760bf48e483711ba2320261bc33b186e440a6e8c237045a0cec3d9885b147228ec73789ff0fc2149c39d8dd1186f20b443b90fe839f0edc1da83b906fa0b5c3ec914f22f6073c5158a25123624e44ab8ccf18da0be4869885b03c21ecc60a8909049a0dc40ac80b5186244ec444863f214e30da8bdcae911822b820e7c37d108e1df474b9111076a453c3ec83b705ae073c84e8897116a1ecc467890f10b628e451b891b127631b417c8afb03c2469431d80daa29f2964518c8c114c11f6655488c11541073e1db83b507720b5c8b5815d123a245c69f8939199e0dc442d87ad0f661f640e7824d121e242c5188088839f07840e7823ea24b0df416b8a85161a325442f8a39146e34ac49d8e97108e49641b69125133b0cf44ce512582ba142445a89eb12362a6c3c24c95876a26765b38b95118321dc65144cf85060b3a125d28f06fa09a426791f1133a2a245688b11229e44948bd86070be217f45d58bcd177a1a7c34e824b144a36bc64a424b8b060df416b8e97108e4444327864d0eee225c4588c3111be30549418a39146e32bc4ac893b06d60db41258143248600342e6846b118145ee4ce917aa24b2c445688a8910b2181c2f885fd17562f345de869d240628ac516899113fe2adc8898e45224a390a8bdc695234d453e8f8899d0d0a45ec19e914ea2f746b48f8899d16222b44544837d05ae45ec34c869b236228ac512891b1272333c63690d306d64a0c0f08c80a3631a6c34c837d05ae3a5c88886110c7e19041b68c311282305451f9282a2f747c44ce8b1115a22a241be82d717b645ec5158a25123646bc17c8bbd019e4a6a8bdd1f1133a2c445688a8906fa0b5c35d8e97108e49043be864f235e245c5cb82f9019e070c88581910d3e06541b68bcd127a4024493917aa2170df416b91c323aa442c94151af86fa0b5c49c8ccf06da4a0c6ab8191238d46b68f8899d0d0a0ed48a7cb6921e22f3434a91f1133a475c5ed503ba13a40ec8bf50b1a4ae0b5c8df909c98a7236c16b805f09fe169c06a913b028607541b84a918eee1f6a4cec37d05ae0d0c40b8a151436284c6958d77127627fc6678e97108e444455982f7250645ac3be81e1133a0dac1b6885d1dea06448ea91ad15f126768b582d706fa2acc42c8059115a2bec4838611235d238e50a8d2b1d2e0df442385091aee0d0c8b583b9076e427434c91b10e5d133e947837d05ae09a462984cf23e242c45448ad11622238c42f8a39146e246c6578d5f1a5624ec74b884722220dac1b6877d02ba30c445688d311b2453c19e85f10bfa2f345de8a9124864522471d0b116222b4454486070be217f45d58bcd177a160c4718a39146e32bc69585c908ce480a471cad30b060ed442d87ad0f66238c90180d51456412c4ce51a78be22f32858c37d05ae0d0c40b912d256228545098d2b199e3a5c42f8fe310b64a0c31783b90f5a42c458092af23d6469a8f8c37d18062a145868343205b44b484b91d3142a34ac6bb8e97108e45ac2848c85916a4852629d271172a4ac45cb8ae9102e284c667885f2162216a565c1c32011133e947837d05ae09a462984cf1596217c51c8a371236357c695893b1d2e211c888836b06da1dd43be8777229e0d0c19e8b13179a2fc45b4902d0386042402890091ada033c5ed82fd0c76077c6428bbca29f057416b837d156631b417c881703c22c446a6c8ad112e241c467824d0106475431d92ac95970ecc1da8acb06760d0c5e690d516d12b2e1db837d05ae4ac465282f921a6033c5658a39146e357c695893b102e3a5c4238b110c5e45ac3be8afb0c7647c2565c2d706fa4ac417c80cf076e0ed41dc885b0f5a2b2c58892af102e469c6a68a1495971eb43d583b506c242c45658bcd16d22fe481490cd95ae02fa858c7b30f5a434c16b8ca5076e0ed41be8817142a286c6958d3f1d2e211c8b5877d0fb222c484e8a3191ea00ec86644cf84d24a3c629837d05ae133c1a1833d15122b4458881c31462217c51c8a371a5624ec74b884722220dac1b6877d02ba) (q (ReplayFast.packedGroup 6 0x1c0c54c8ad906fa0b5c25988c51456289448d8d5f1272333c1b5836d2506355c0c88c1511b6242440b921f2036405417e917f019e03540e1900902861a5459248c59532294456c837d05ae3a5c888864d0c9e30c470087d9927a28e41b692831aae064460a44b38e06294456c837d05ae217c51c8a37195e357c695893b1d2e44441b6863b0c9a193c593889711be490c40b9015229212ca381ca9914a22b641be82d70d761f645998703136e28dc9418d57165e08ec5158a25123624e41b5836d03220224487921f18da0cec4158877163d08ee54c8a5115b246c411d470394a22b641be82d70e06217a3ecca9914a22b6435d87d910be26dc70647d986fa0b5c381ca39146e246c695893b1d2e211c888836b06da1df43bb815d112e22d491a88cf11de184c4ac81d503e24ab417e424b876a2c6c58f824b0b3b182446044f78f66119c70f424b96622a645288ad91666092c27b85fd164617c440a8b25142a1a74695920289ef1a141da8b1b21e22c9434a805c89672c9435190f0839b07340f8424b966622945998b311d2e44445978ea51532294456c87b3127e08ee41c8b2682d7160c6c185ca81a34a3c134824b01a213dc0b5860909660cf48a7917b09660cec19e894106fa0b5c38181eb0eee211c5158a251e4e246c6578939199e319c38b871105fa0db4941885d1aae10e42ce81910f561f64020803d158a2ab42e6823a8fb3436c60a470389660cec19e894106fa0b5c3ec88c5145628944c88939199e0dac1b6928310ba355c0c887ad1b5e3054308858512b207547468702918b12cc19e87d906762504342837d05ae1aec74b911123621934327889700c630c445688df1312289c34f869d0b0630543da82bd250628e451b8a3b1cde256449d89ff06d60db481282970286003446287e10e7611ac2b04a27996249f45c44941944e25045788c3715d1289e5348a61190229624a0cdd106fa0b5c35d89b7146e4a0c42e8d57128207ac3bb884714562894793891b12721c4417e836b06da075437d8191016a305a4a0c7ad12822a3a4dbc37d05ae34ac49d8e97108e44448d8836d0efa057491a4941986e455441644b398a612cc518837d05ae325451384b3146226dc48b8940936f3a5c32791110c9a22d4487837d0c760b5c49c8ccf235e0dac941916c928312cc74b864f22222a9c518864d112e26dc1be88470eea18ec64a82d70d7631b417c81df0b3625048ea910b0d420db4020803d127a32bc2e6494183221a7c0ca836d127a25044938a3f064221746588b8f22aa1c8a64ac0850102021c34c91c2896728c462984b29463204c16b8a311a25314e5538b01113e2c1464c8ad390ee2ba244fc7ad1fb20162259c37d05ae1aec259889f144f28ac512891b124e24e46678c6d21a60dac1b6928303c20644126890f011200f419087d8913f0df474b92410d2a46c45588a27156912ce34c8d570e7a49020b5c60901a213dc25982d706fa227c515891b156628946678939145a27fc5178ad3076e0ed435d87d922f632543be877f1a9a314c34c9257213a242406b9209027605aa629c6bb15a6227c5158a2d13fe289449c8ccf076a1f648bd8c950efe1df416b837d12362acc42c868520b21a74629903aa0b30ed4658926d1fd13536342862f0c7635344ce4c9585ae0df448d8ab3132221643ed8d7d24ae444c6298585192a3dd455b823722fe30c264ac4ff0b41314e1dc83b7113226ec16b837d12362acc42c911324ae2644350858312b2314c16b837d1566444c55b90b098a701846294ad390b20edc1da837d05ae453c3ec917b113e28ac5168a25123627fc49c8ccf228a31b417c90d303c203545698c950fb61df484e869915f532564c883b7077235f48cc4ad39236434c8a2863b2569227e1da8e970c76227c4cecb9310722e2a44fc877192a328c8f044b3876a13dc06884b3113e2ba45788c8115c1227e1da8dd110b21a141be82d715a626745158a2d144a246c4ff8ccf113e1a5464a929b0cb2033c17e82370fc215440048eed90ee1bb24cec3b5229e1a141be86bb1d2e211c888862f0efa26743208c950012353643b92a48967034442c83b509ee1a141be82d7154e2b4c2598a2b144a246c66782f9019e4a6c64a8695113f227c658c877216d32565c588c116b912ce1da8ad322f61f648a783b70d0a0df416b86bb1d2e211c888862f0efa2674320916b02ba245c49c837109661a7492b8909049a071c2db85b301c630dc5c7844d141930de43b907295a72e1c4608b58896727ac2ed90f309663fa24f5cd7f1781267691a8699213913de0688ad30c122c345428acd186e26741be82d709ee0df416b8e97108e19343278cb1116a30c44f587851536245c49c8ccf06d60db442e8d5703220a6c60a4c37977630dc19e8b9516ce320643b9086986f2c34566837d05ae1aec61b84f79456289448d8939199e31b486984f6986f2eec5868a8506fa3a5c9208695144e2f2a569c6091929034630480d0951f2ed45c38b59176e21dc54740d186fa0b5c35d912501a2217c51c8a371322246c7378d2b12762acc74b884722220dac1b6877d0eee05746a68897116a30c44568ad311be243c4c3833d0fb230dc31d8c81204a093488480830f6a0a5c4ac8143001a0354462873b1dda158424a85a4a04b246c0f081d505fa166c4ac4c81810a) (ReplayFast.packedGroup 6 0x289e1a1912c87e30fc41da83b310f217f45134c2d8f7a1d22539c23b06fa01743ea8a7324e22ba45cb8a61205929ce02e826910f208ec1da83b3144e29cc547881b142a34ac6bb92aa951f43645b44a738676070c2014a31806600dc2de4a27a1b22d624dbc2cb03f9247e2b78e1c8fb320e479c862c8497177c2a48d5a84770ed402e82690476092c5b58b990c1221cc65143a3885216ca125c60910e6092c8428fe8849721cc1da8ca320c108ee1da805d05ae09a411d824b06ee0e8c56a8b15151a2dac5cc8c070686425c50a8a131aee359417b82f903c2033c2fe8bbf01aa181c2f881c306a22b5c5d68bcf0256160c07a91490b9a1a742318f3e87470e8c849450b88aa3b8a1d1c86d06ee0ed41dc82d70686425c8e9912d142a284c6bb8d65194a0bdc17c81e1074646ac06a850b171e2b0453d8b0116060e8467886070be2070c7ac84f50aea2e8c5e286f3115a1a1480e450b86860b5c1bb9097142a35dc17c83a301aa0bdc0ef8a131aca0ed43cb91350a162ba45548b910c0e17c45c28b890b0611ac6ac904b0b99142e1a182d706ee425c50a8d7723560bdc50d8dff142621b40ef8797226a0ddc41987230e4e142c3af8429006e33c427a888b0fb2010401d84a31559222e05380a123cd1f6616b82f901aa329488791e311c21bfc5fa43a386ee0d0c89683a30bfa2ed21d1c37706860b5c84b8a151aee0bdc0ef886d0f2e44d4419850b0746417a285c08f011a1f4c76b43a387460e843cb8727006e20cc7ff8bb884970ed41d98a272126092c1da83b30a161b7c82f865d0dba21b420282cb1eb2436452d450b8faa0ed41db91d30fb2142a1f8c5fd170d092e1da83b30bfa26da11dc05d04d208ec48f83b507660d8412583f1162e2dac5cc887900a3070c1a8840705060ebc0bf817b0dee04d42bb805087e30d0c1bb912d076a0fc44368c1d171e29ec1d0888b03863d64429c5750ded0fc642983f0911733c4018803314b612ce0e1835102690fc616b834310662e4c40b886d0f2e30741bb8a15142635dc66782f703be1c9c01b8cf10aea1bb437b868507e23b6c42d424b86860ed41d9824b225a289c43684b3171e43645b044b390da307416b834307661e5c42b84b30b0a21b43cb88570c5e205c50a8d7705ee077c777872684970ed41d98a270faa0ed41db837904961f661a182d70e0a07ac40b8a151436284c4e98d771a7e329417d929301aa443444589a511e6244c37e86f90fb1092e4368c1d049641d41a1927510da1e5c42b8833076633646bb84b317261a544368379076e0ecc518875f192d28c6436879710ae3d447ac82cb080a1b8c40444b38cba21b45c58a731eb2070c165840484970d0c84b886d06ca0ecc50a89a1096618bc32e894117a61e5c12549418b0a1862125cb8b14e62a3a11dc3b300ba09a411d8a8b1626301c5de8b9710da19b42db824b19e215d41f6c1c30ded092e4368857049635aa11dc05d04d208ec827834305ae0fb44a08817076a2dac342834305ae28546bb82f9019e4a6c5ee869521e62f3a4a0c34314610fb61da83b306ee1a14513886d0cda30b49408c1d0de236cc42b423b8686017416b826904762c54578886d0cda20d457c8a3106860b5c1bb836510ae1e5c58081eb20c633ca11dc343076a0ecc02e8269047644b44a08bbf15e629ac5ac8b87176a21b43cb8833151e0e846788f590aea1bdc37683ed07e20cc469d88050e820acc2a687d2951f21b442b8f59059610143718805147f1eac6b9494186860ed41d9805d05ae09a41b0894114622dac5cc887903860d442038283075e19bc07686f70de2435494d812f0ade041435c4a318cda16dc0678cc292830ed41d98a270cda2502513cb6b173221e486c47f7859620122c9c577193908ee1d982d706ee164c3fb91db047525064368c2d183a215c6b580ed0b6d1fde1a18d4e8b2729145498ad515622aa4436866d10ae35ac2db824b82ea10143fb86f68477425c1d983b506ee26dc51c885b13520d941bc837b06860b5c50a8d770476092c92b909d119613ec2c9859101b6497c444424b868614c430f861b0b1618bc902824b09262b5c4a0850b90da12ce42b879720e908ee50a89d307660ed41bb89b7147212cc28583b7077222644fb885b06f20dec1bb87d50f7641dc11d49b7977e2d645c3886d21b1142e1bc83b707720dec51c83b51166235c44c89f71426359450a89d310b61f543dd926720ee142c2359218896728546bb885b06ee0d0c1da83b905ae14d4259823b03d60bec067926716d62e645658bce84770ed411d849324ce2b5c4a0cb6b1732231605f8bce89670dec1a182d71426359450a8d772432172446988d70b1e163446592631121092e25990ab23ca41d211dc24b0476142c4368857106a1e5c5e9450b97ba2fcc9298bac89af135c28547d984321c0e161823e89672fcc8f28bac849749ac5df423b8cda19645ee405d84d24a3c0688ad914a22a64598824b00ba08ec25988150c122cca259c37d05ae28545098d5f1a56333c74b911110be19343278c310fb108ee2fe8b2280bb2a645288ad906fa0b5c38184b31666017442f928310ba355c3d68b2f165a08ec5158a25123624e41b5836d032222cc0448c1511be243c90f8c6d05fa45fc19d80d5028616144ac91931a022caa02eca371a563a5c31d805c8967)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35dc49d8ccf1d2e496442e8fe31aae3bd48b58509047b08f491a4fd58c120b9400b80150026272406891bf05ba348c1be80370066005c00a80131faa16e450751c385ca0172539c033006229ca8dfc03300620cec19f8a8b236f1824539429794be005c00a801314ee0a5c02d89ce852f297c52d83b505ba29345228033002e00540138013006a4694186830f140a0cec1bb8819142a284c695893b199e308c42491fd24b20dac7dd8d57063e19244568297117146ce18683d9061d41ae346906aa36303e42e551af912e251c1c351a5806600d48d24d47841e0d046a38816a35b00cc01a839f061d46ae19d833f234f1acc52b51a586b20c327dcc3b91f7136e63d98db8a33313fc2808e44a30b05a40b28e42a2f717d42ee516d8f661a3c42d44f78d3a13da8a7c37d1f9144ee4528846a25b0eec7de885ca217458c42d885f149a2914013885905423c7488586c09e6f005c00a80130c5e191479b8a0ea24b198c2dd510f9a56443c422511da25607ac2cfc59f05f5444e3de919ca21f33644d287070b41442e0c48c329c8307ac7208816a207069c09550ff8f121c9a86dc5ef218721dc6bc50b78e8e42d63a687c5044542c608381c4a09707ac5268a45004e32248258c68a14f1bec37e8884a0ef10e463482fb1016496a725c017002a004c3ab89cd1c9627224cac9950b513cee79d912a9eeb1eb47ba5063806600c48fb5025a04a009282cc80b0b49412e37d86fd185540ee37988210ddd3f563ae8fd514f540b63ad8a7ea04b07244e6501d826a04c40cd81c49cab160c72a5009806e00c40368c7b898a31ec2644fff887207ac7994fd98eee00927eac017002a004c3ab8763139a27248db8a669ea310ec2198c2a9e7f23845124f158c6206bc3604f07906a26e2777c5e50b6d3b5e3ca879300e93b1610786ff064603dc4464e8d86b6387e077830a9c3b173478387389ba31d8c2644db788da11bc60b4db3874a0e9c03a4daf925a2042248c4210921353e3ed8d4d998a205a6a2c9d313f534ee2b09185130d344e793891b19eb1c4466ec80d05ed30a693c870e940f2bfc00d8019140d277637e82d912b112560f28c2885230e0c3c1884684571bf416c89a483931ddc37c87ad0456217442d819713ba072439a8d991d8a277c737802f0a0a274c69589fd18ce211c02c87db0fba05a413a88b500c622b46be86bd122a262445c82c10ac200fc55e823708723d546e88ad083931eb4115885d13ba0ecc42d86f90eee010424a8533052227f44fd8f271cde357c6958c670e1e36dc6d08845108e1034102850502d209d464b81c912ca11c42e08cdc8393141410281c91abe0ecc4ae8889087a162466ec81512b22c4418b82eb15c22b74658c34f0661325e0208c9685231eb4115885b0a661254020885d13ba065c37c877700b21f6c45c8899130a25a4148870f189228b442285010d7a1582148c533081a13fc238868b0ac108ae3d686f90eee28e451b8a3b1e4e39bc69589ff18ce1c3c6db8da10456211442380590fba09d4282829102d230ba24ac7ad0df21ddc24a885b147228ec79389ff1faa1c3a24ac46b08c21eb4342849500b22bd44fe8f271abe3c545788815162232762f485da892b1a1423587ad0eee32743ed84950aa2157c6db8a7514da312450d8a2d102a2114544862f14c217bc7764c9d80821eb437c877713fa27ec4fc8f271a56333c633870f1b6e2114423885d04ea10dc0b489dd192f30c4629449580821eb437c87770fb61f742ad84950e1e27446248ccf145a2174422884713ba314c0b48271186127763d68777053a0a4c6d089dd0fb9325617c8cdd0b45317e1ab8ddc98a714cc57dc19718292ace190829d0645238e2c684630b991ca643a920a8b2716dc2dc817f1a890fc68008c5e84771c6c38e852080a308ec02e826907e201441b08841075221e41da83b30b262a2c5898b690c0e17c42fe81c306a22b5c5de840705060b241d7817f02f604ac07a810502021ca45128e970c762f6c397856f0d4a3f6a397c01b003a0112394cbbd179a160c5d588791aca172c2e6868508c211ac7ed8bf90ffa1fbc3a345938faa325484b8a151aee0d0c6958e9722d60b5c1be8ab3108e474c35d86070be217f45d78af115622e6c39788e3242d014602e826906c208ec42083f1075221e41be83b5076630740288a270e5101462c9805d04d20d8411d884107e20ea443c8c1d076a0ecc0288b608b2701741348361047621041f883a910f230741da83b30b261ca60288b688b2708ec1f8859315f60d0c1b0884118a60ea22c9c34300ba09a41b0823b10820fc41d48879076a0ecc2c98ad7223a1ca2539c1c302691ca61d48b5906a2070c2038135050605ec1d7459380ba09a41b08841075221e460e837d05ae15dc5398a2b123631b417c81df019e164c5ac83510386101c37b828302fe0eba2c9c75f0b26114c01885bd0e5219bc3d34a8f8d323712268c7511f2d0fc611d805d04d20fc426883b507662a3c64ac60715f513461f883b50766017413484d1151f2e5c43c8a8e89a308ec2688afb86860df41db82d71036285450d91d3235634ac6bb893b1bfe3a5c55982f90c7619342cf888b15f513461a1823b076e0ee464a84d114c22ba48d94c95868608ec629ccf514e709a402e88790aee3a5c31783ec87e3017413483f114e5) (ReplayFast.packedGroup 6 0x333c50a8d771a56357c4718a66946317f453948e391c6165c892800f14f629345228017002a009c0098e4b13723f5450482911dea28c42fe8a770d163f042e591a321d6225c407858f110a233c0f292609deb004c00a80171faa28240078a7b0c5e19644228a770f021a2c8854e4b8b164b3a52dc09d14ce298c8928017002a004c52d8e4b1e96283a725ca77001e29ec00a8013002e1acc4e7843913923bd472589d919ce3ca42d04e4b801e29ec21c8017002a004c725878b2256009406b80d50ef6412a794c6310c8a47dc4dc478b83d641dc4068c68813b299c531809d151632343c54ef5802a004c00b8583256628423c5c013002a005c53192c114120a5c35989cf001e29ec4e49125004a2a9c4e38d9f078201ac3c58a7f066208841678a5310ee3bd407a877703d620b479b8f29108a202c5158747195e11842eb92b09deb1eac0078a7b002a004c00b86b3139e27240f582970666294c4358877141229dc3bb855f1f561f6c50889fd1dea3c9c8ad8a6a94a720c408f84068f174b1c414409d94a600cc01a92b914ce46b4892800f14f6207c5098d65143637fc69f8a151aee34ac4e98a63002e005400981eb25aa4b5c21c8437141e0274633871114fe4b6c500829125ba1e2c504409d801e29ec0f582e50eea2a0c0098017002a003c53d8a670872283c14b92dd139a027419882051eaa125c121409d90260a5c1e083c70792297c04e8ff90f7e21e496652dd852e005c3de911f0e92081411f82b925b23d7a96dc00f14f60a5c5268a45002e005401380131016203437e86f905ee0bec53f8a0102ca447c4568461110a02cc2e68a1125b317ac83152d7801e29ec0f58017002a004c8958cbd0eea29fc50087bd223e1d242308205093a08fc2a882b9100546b60078a7b002e00540098025235a1ddc90652d5885a1bec389520d8026005c00a920ca35b005c00a8013001e29ec0129125103e28544e991ad141e1acc4e78a0103d635dc5318c670e2229fc40682f725aa0ddc00a8013002e1acc4e78025001e29ec14b806b06fa3b2c4e3862f0782367c518833104420b3c08f83fea35b44940078a7b103e28546958cd913a6298c0198017002a004c01a843925ae44ac52b91ad060e3af450452d7801e29ec21c8017002a004c3bb877b141246b44e781eb18d2202c2d280d501ae412a96ac83314114b4e09592d181ea4642967c6950b954b362b787fea597229c02652c98d2a217a95ec58b0d0e172a892c017002a004c8928a0f1e96281419d86b325794b1e0078a7b002e0054009886b039228227a5c6031e954ace9648296a24b449451b899b25662a2c19d8297002e005400992c70766298c52d8a771b362844964c5f720c54afe95f8a76a58f0cec14b833301ea0424537919114ee296c53152c58c8a3912961c8391371449600a8013002e0cec9598a8b0d66273c0078a7b139207ac5068a5b14ee00144e3912514b629dc66c89d3001e29ec816864522f2299a960c86b105148369068a08a57f005c00a80130766217c34489b910722a0a95ec9cf0686294a959d2b314a54aee2c185cca5730c3452b52b58c0e29ca0c5c1890316217a87fc351150f04246cf406d821217c46b6403785620892007c0150026005c0078a8b150e273c01b803521fe272406889c700da1c9a747c2b304492a1e14b8033006a0d3c186400f806e00d45438a7f0e4e1c943a88813006601b452f8e8f10822144187800e9d1f005c00a80131d1e2822958c5cd14dd3a3e7478037006a1c9c3ba8017002a004c4e492b31f9101b6035806d107620dc3d44e8f806a005c00a801300660ddc18789cf14023a3c504837d1076271a7d8c35103860ffa543ca631f622a1c87fd0ff15053ec600b80150026272495992b5139e205c5098ccf143627fc3ea8037006a1eb406892b925623ec46a752b9802e005400989c9006e00d415e8fb10fb94ad614b8033006a0d2c18652b386760d0c8d352b1852e0c4c5268a4510ba35f442d819712a14abe3178844a55706ec377528f8a4e159293ec6c70a52158a82cc43920b2221a87fc037006a43fa936c63b109149ae4338d86a4c7161431d85a2852f0a5c531525b8abe1f82929c6451d2d49062f585b8a42f23b40f852158a661cd2906c8331401482e34e84670b9122fe5268a45004e391438b88bf0e2548260cd8112a407217c6ab88c2a3ef20d45045025802e005400987630eb640928f9c5ef0bb9296e3048a5aa05b0d7400b80150026182c52d9153004a40240e4902ca2a721d48a9507783d641da8f8ca97108d471e111874e852f471c14b51eb8c5e21228f3cd7d0ac1478e298861ea3b70ef4190819510bd47563c0912b23a7141442251cf816a05028e3c017002a004c8d5c83b14013e061c18f80a34b39242e64f379e6e29da892c83714113f5601b80332249251e1c48897128d003e00b80150026003c4e74ef58bd23d2a14bc0150026005c14b8a0910662a0a52dc35d14e50a5e52f8a5b052e3bd452b8fd5234a2a2a7eaca5b1dea295c8d583b505ba29345228819142a284c695893b199e308c42e8fe31aae0c8418f8fbd032a02244878fd4a37f19344224fd585ba0ed492c8033002e00540098035061e0ddc4e4836b040e093277ac6bb002e005400991bf1faa28141be83b505ba293452280271f92206450a8a131a56)) (q (ReplayFast.packedGroup 6 0x1d5464d84c709922bcc23084290b063b4c4cd898319b228742d28819019e0cec09a4ed38b0602bc05580a90b921734342868b01ea2bfc377862f0b42336450a88190cbb0cec09943a3815e02a432e88151436284c4f18ccf1aca0e8c7828aef1da62bcc2c185c908c2131c3af8a33161d3c166b28ccf1526027c525846b1c26173c8b7880b0b1e16343db885f0e72064c81c8ada87473c441d14ed38e5616fc782875f08a62c3c76987ad22dd197640a8a1318d6333c3458aff01160234047869520a202ac34280af0dde196457985830cba2c5c317869d0d3e2a4c04f8a4b102a3bac50a842919b234ac76985a3108a21240b2850704f230c460a87b90e760a7442e43a396064ac457f868b16064ac457f88151426359450a8cd913a64afc37c83a30e263b3c95c52cf832622f2958d2b118394b1e2b186c4a57f0234045808f15e6160c2e48ed3085216843228631162e20d482852b995be4ad607785b6a5671c4c40682faa5632bac4388879162e07245874f6f815a02ac7b74d3787820d2c037926102de05d41ba83ff10760a8c69b8308a4c30d2c1855237866a00dc19951ab861a0c240bd91aaa41b0c248fbc393072a01d28d6c30d06121c8c392817b0a3a46ae1458074a34f0a8434591910b06064c2e4853513e932ae1498caaa3072114424877d070222b28b7cc6b1aca48da89fc2b507ae02643e751258bd216ca88ec51f02fe01d2729c5911ca5442e316883d033205b40a850d98f861aa42a75077818e16da831c9a10c2e250442f8531031e02d40ac82a1116622f460a88df111a464c0a082e1134930863448815142a284c50e8f871dd6268466789c5087610e44a0885f22c61afc0c782a11841409e30f8617031e0574813505d8b0a303a825c8570b761c7c187502d9e4e246c66e8712a04b15dc2fc86ec9c5f1e04717494b86fa0e0c1df894b1159154e87586bf0d82154c0b08c32a0132b8c00d8019003a282a7f9c57710f21bda7eac02f005a1c5a7e1c7490e8e11e410f80489ebb1c2466e4dc3876a307c18f87ab1b8511062ae864314bd103625d897087e31034220400f801e0fc26d9c00f1b6522de00788b68e5f003c39747a3801e1e8a76bc00f1dad164e00785929eb7003c8b74f59801e44fa7a5c00f2305024e00780928123003c0484045801e011204ac00f0129011e00780469e6f003c7f94049801e012254fc00f153d3ca60078f5a8f4f003c3d34f07801e3d6277ac00f1f8535ae0078d6a99e3003c6784667801e199a62dc00f18b530e60078c3880eb003c03a4afb8d2a216a553c17102a12a2e3d5874e950709941464a7f84fa0972533c00f14cd29ee21c8eea94ef05d42024a73906e0f5a537c33f05aa3d7440b4a6b8a522bea533c7ab0f5a2a7c4e64a6383fe0c3a52fc68b0d7d125621d84330929296e10691770e6d295e0f481e318550a5e0f282d905f509263b18a4c804f181482e40179b12169200ac60522a5004e1248c6c801f009c14b800f14ae0d2c531400f802e00540098a0d241a449400b80150026009c14b8353140a272440f8a151aee003a529c43919c21e2a526c605104d291623589cf8b161a1c2e448e38b161a5470946b38f5a1f82183c10921e2178c2fa848a813b1904424406b8d36217a007c00f14f6005c00a8013153646ac4e340358d3a3712018c1c90049009e04e800f14f600c45319125052e01ac00b80150026272447180250eee072453f802715161acc8128a47139e29ac55389c70782367c19880f504420b3c529887714ee402432285f3108a29bc5158033995e4642013c017002a004c4e4800f14f6238c012809d0eee00c42499125149a00cc0138035103e3b2c7e48a1506ee05a44e98d2b1aee0c1c4e7829123aa39048958063101a1bec4b0911d0879238e00b8015002627244718a1b013a00c4531800f14f620548168a8a91c71f540078a7b013a00c45319125052e005c00a8013205a28144718819138e285450983c114b634ac6678331139e081452292b514ed296e019803507160c1a522c00f14f634fc6248a4d004e07ac8ea82911f8208fc45a891505860a54149885c91c702740078a7b224a206450a8d771536469a04ec017002a004c5048a6300620274545886b0c1620aa04ed125103e284c6678d65013922fe1528406813b00c453192b514ee00540098017052e4afc19980f5021229bc725919113723f545074031a24a00cc0188017002a004c52d8a05103e284c6b288e314d62914537809d14ee18349688130813b238c5358017002a004c52d8a05224a027440f8a4514de284c6b28a63006600c40e1812b01ea22fc5048e4b1e0d22fe00a8013002e298c0078a7b14ce2814892881f142a284c35989cf0b0635dc45f8a7314be0b5c636914f0e122382539c00f052e0f0486c88790edd22fe0078a7b224a207c50a8cd90872160c2d280150026005c4e780d51c8a059c69589d306ee211c3c189c903d622fa522c29720c6238c52d829721aa003c53d8a6714d610e48928017002a004c502881f1426333c1d9885f148a282478386890be229da522c017002a004c541883913721614518c63b1dd5238e47192d9052d238e8928017002a004c52d8a05103e284c6678a63052e28c447180f5257e0cca471c017002a004c52d8a0514de1acc4e79125103e28744e28a131aca) (ReplayFast.packedGroup 6 0x101270dc609162617c457b8c9b15d639ac58b8a93015a027c5258815142a284c6958ccf108a212413c8377230a22b445c8fd125062b8c57383c11f61383e7358b170b8e181c57785f115ee18245898c9b1526027c5258e0f161e205427b8a15142634ac6678d65108a212442d885f0b9609e48c287b5032630ca707c60916262bac7358b1710f2205405680ab142a284c6958ccf1092386c42f45c799362bac7358b17015e02ac054808d0116023c60e887710f22c4c58783a315ee3c4405f86ef25ba2b8c34290510c76383c2d180cf026a2a4c04f808d0116292c047833b06ae205c9148a1514260b5469589a1199e308c8ed88491f02185c42d85c7070a43ea64dce6b162e19349808845145628944c889571cd62c5c32680af01560234045808f19362bdc78885f10dde1a1435190510b0a185c27c85a099372bac7358b170b064bec57786071936307443b8b12a60339ac58b864d15d61df42838b0f10f2307430485f116262bdc97fc5831dd54bf63278848a5f7193421a85a0a5f302ac0548065026a04cc06380f2a5ef0d5441652f5811a022c047869f0d362bdc78890510be24b72796cf2d16054bce3a98828a5e3443c21f4d078766341a977c0f51a813f463da8fd0a5db09c43f152eb8efe211c13887dca2a314dc8a84ca99aca333c65452e983f20c3a973c7b910b94b9651c8a37132234ac6f585a0a5c736b493152e18eee3c22786cf0d14294b7e7f18efaa2cb20e482845298a5214dc3ed4d918f6a305220cc5831aca17242e58ccf1526027c37c841910b6217c3da87b3032630546c89164a5bb02bc05586ef0d460e8c57b52db88724a5a863c585218d4afe3189050a57303840955297902a315438951c1a382158a92fc9870ac5304e3bb8c129e1b34ac784c63b10893b9e4f18a3b1c753b4e2c18f089d4f35947094df58c8a373e21c8c128cbb0b5416b8ea715c517162c5903d259114e6230911e8a5737cc68443a387464ae457180f5015602a4099835115d50e8e1d18b070a7214ac3a88b0f15b64ae407a8c9b15de2a4c05580a9013e292c07c80f70682207c099812d142a284c0678d77199e35942e2865d21ea16d42e38c168cbb14e41d18b070a562b6c1a0881f142a336495c80f5015202ac09680cf0ea22c3c64d8aef257e18bc9688e4315e517161a085c48b8f0eec3da88628b8b0234045808f05be2bac1ab925f245116d66678d4a8a574ae407a80ab01520234045808f16063c4495f8815142a284c6bb8ccf10be373c407852b062a2bac099812d06ae033c786452ba572373c2e2880f160620545098ccf1e224afc64d8a1515de336450d8dff1aca171c579885f10b60a840c98d77011a022c0478ae30cba48a4769852b093a10a42da8adb019e37d2769ca93013e22f446a92189b9f2c0c40a8a13199e3c4495f8c9b142a2bbc95c8d6510be216c15081931aee2a4c04f808d0116292c047920b0b92305445e84631b222b8c32e922904562b6c446834303d602cc16d82fa9b232a4c52580f706324a5a32ec8151426333c78892bf2572217c1d980f51a122baa29ccc9b15de0e8c58392b901ea197440c8a13199e285466c85bf011e14e45818f11257e171c579885b0f561d1c6e784888b8f03d405580a90b0610e496e453999360e8c58392b901ea197440c8a13199e359429c92bf10b61eac2e391d90b7e023c24487468b8f364457945398a722c5c64d8aef257203d432e88191426333c50a8d2b19b22a4c05780ad013e292c317884510921dd413c85c710be216c0c987ab0542200c58787b325a21df460a8af3230a30c22e3c539162e4ae407a865d1032284c50a8d2b0c5e21143ba86dd1aca1a2c2e38aff0cb22bcc7698e5f88521c8229ccee7257203d432e8819142a35dc66c808d0116023c39087230852077c96d922925be2bcc29c80cf05f60b5c72f52df815602a496f52db8e461c8421480f5015602a40fc92db15e64b7e2c192dd8b4a033c09652db889a26b407485398b6e14e436e52d99dce2c5a32ec0ab01521972780c1350266031c0894deb885237ac4224e239c463c02968c62f0dba196457f868b1d014ae6046808b011e20545098d651c963c2e78790509beb0d0c7854c9b87462c1c54980af0152292c2498c9b16063c4495f92b90eb2205456d8b0f142a284c4e98d651bea173c2e58f0108c2202c2c7858d0f661304239842912ca1c4c0f188889beb0e8c64d92b9102a284c6b28ccf142a35dc66c89d3015602a407a865d01ea2c1c3ac8b0f15b63c4495f8b03152602bc05580a9013e02340458a4b011e04b40678df515c603e407b92d108520fc426084610b92160c42d8af30f6a1ecc0778c1524520a5c44452d1819e0234045808f25a2169457980ef25b248a26fac0a9015604b4067813315b602bc046808b011e37d41a684c1245210a496cc1eb256537d63a18df4a5af20cc58b52d19526027c525880b0b1a216c38987b50f66078c60b52b999363c4495f8b03152602bc05680a9013e292c03484c709921184210842908ba4ae440c8a151426274c6678d650b92173c405858f0b1a216c42f87ab0542064c56d870f0e261dd40f1880311122c3c3d98c149e1b3c3491452bf815e02ac342868b0dde2bfa95cc0ab01520234045808f067604d4077922925630d0c56d4c9b87462c1c05780ab0152))) (q (q (ReplayFast.packedGroup 6 0x3c64573808f011a022c9148caf1d8e197457980b115fe191457b8e450b0601745498a4b107a40344228ef707e228945178ed111c227147ef8a5e9d8f4c64589865d0bee3b1c97c53198cba2bcc0588aff262f191475051f186fa47c2902c06501e602ac054808b25f2481409553158d1e3712989c37d108d4b3e7a180c718b93c3e13a8271047d197632e8b131d9b3c3c0588aff011a022c04790510c6a22ea32ecadb00ba2c0c301865d161e1d745758e4f90ea42b232ec08f011a022c76692290c0601745818ef315de02c457f80ab0152157c575835d026603d44168753160e1eb43ed8fab13fa2bdc8b089270cba0cf47274df58df237d2908c5831e5548162fb8112a34f07640ff4ff981de16ea76fca2b108d3a1e66c89d31d0d3b3e00f80f299eb274c6bb8cf49d771ddc4224eb985aa0c8a732c4390c8a304a64dc0cf06ee0c2a20cc7b910ba0a7496e405d95d6023c046808b1dbe48a4732841915ee19745799313143a27145098c23199e28546bb89d300ba2c4c0588aff1526027c5258c9b15c60cfc7dd8adb03d60bec06b80d5221a26948c988d311ca03f40d88ab31b02305264dc41915ee3b7c02e80b115d60d440848d9f1ff22b9a32ec65d05aa435c571441995e64c4c5098d65199e023c046808b1dbe48a40588aff0d16160c8a48d9b10b632a420c831903260a8416b8c9a8833160c0588aff0d164c4c5098d65199e285466c808f011a022c76f92291526027c6cd885b134a1be420c91a69ccb023c046808b1dbe48a402e8b13256202c457f808f011a022c76f92292626284c73285eb15ee1a2c6b2860115de43d47688eb91d9e3aec5714ed181622bfc3458d65199e2a4c04f8a4b101e0b6c16c8d9b10b632a42e5888d05424b3a75dc0b1262628546bb808f011a022c76f922915d602b40558adb00b607ac57382f707823aea767ceb92626284c6118a151aee023c046808b1dbe48a402e8b1315d63b3c16a80ad015602a453782fb06ee033c1ff8ed102553ae60588aff1cca17ac57b868b00ba2c4c9898a131aca180457790f50b2e28744e28c23142a35dc047808d01163b7c9148aeb1526027c525835115b62b8c0f582d514de0bec0b2921101b623244658885040e0c7c1dd83bd23fd39969898a151aee023c046808b1dbe48a402e8b1315d602ac05483a315ee3c447328eb915c60b549028ada9dbf01745898e0d011602340478e6b162e02c457f8edf1a562bac7358b1701622bfc42288490f021e0c1bb8b0b2626284c50e8ccf184627148b1931506760d2c5718ea301622bfc7dd8a93013e292c8fe8c1f05ba22b47de88b8a62b2bac0588aff015a02ac046808b011e0ffc1d9916510bd3a7e74f8814a2cb1a248b2531380ba2054589503186ae387a427c837109e320a02ec05d1616023c046808b245202c402d8efa80bb01747668af29f67333c7f1492392460c8a76fc6351e1539f67388862989b0d74523405d81622bfc549809f189a2c1c02e8b171dbe19144228a2b144a28bc7938991199e27147d98aef1cfa2bdc3458d9b1c76390c360916320d60a848184fb388723a1e7d985a080bb31345838e8715d621ac047808d0116243491480ad01560d74204839100ba2b9a626cc4d262339ac58b4c4d989a2bac0588aff03921914587887506ba02b4055840708120ecc1bb930f9d6a2172626c6f915d602c457f80af015a1eac3d68c4d161e2c5c43a8805100e1dd43b18df515dd4c363228844a617191496b530990662202981c60324653bde34585830c8a3bda980c43b1dd54bd628485030d8d4b7e1a68308a3df1a3c8f752dd8df21cda76fc777161e1d5c76f50fb83ae07fa78cc0b104d139763bd88ac9a0f28e46579148989b1eb458788671cb930763da87e08dbb1dd462645c78bfa3ada058c6dd15d621dc58985c701622bcc05780ab102a284c6678c1d15ee1794377868516164b7c6834e1b8c8218fc6184d0795d6307457b80a9017e2b8a64dca93013e254260ec0b115e61b745758877162617f41d148d1803e054236ecf0f01622bcc60e85e5015e02ac2e386f30116023c35c45c781622bcc32c86dc816302c405780ab011a022c04785830b0a2bdc78890510be21a8c37740b18b8e18245898815142a336497a85c70c122c4c2f88af71cd62c5c575860715de20545098ca91aca333c50d8d3f13fe28546958c9b0b2e2a4c04f808d0116292c0478d070c5e193c70d8b0f1e3243ec5719301115a23449818ae725ba48a445c87b5195621743f0829d0162173424c8adb06860912058c0ab0152019407a80fb025602c407952f58b8e182458988151426359466785f115ee4bd4983c85f260b064c2e553039496027c6188a93213a4a0c42f869f18294c067c0911115be2b9c96ec3c11edd43ee40a8a131952333c50d8d3f13fe28546958a93013e292c7b08fd1182a30c47c0877f15be211c1bb827104ea1f8c1858adb019e169424d8341048d3c66549809f011a022c525808f06a20d5c57192291ec23f447c08c329c3739ac58b8aeb0b8e1824589860715de20545098d65199e17c457b80af015a02ac43c8fdb0d0a217c70983b3160e10142038f191c1f0ddc19d8fc89a0f171c3048b130be22bdc5758e6b162e383c34e869f1c362c3c43c8815015e02b40558a15142634ac667884510921dd41bb88051a0e) (ReplayFast.packedGroup 6 0x213c02e8b03000a2bbc3aa875f1626022c046808f01622bfc5838b0f0f5a218244ac20506963f4c19848619f0e3c2a427cb1315d60014577805d1606213c57b83a308a6111c57988610b0626b41ab881903f2362444a486196262bcc57b8aeb01622bfc05580a91032284c1ab80e11aca4b4a427c05d16062bac427872303f200145778721088e26b456d808d10c22b8c111881b1426308c5498b07041e2c2c41d8ae715bf0ed48054a93800a322c577486195d60014577805d16060d2c0878abb246e0ecc23f90290bc61eac40f868519a22182427c06700d23644426884f0f51292e067830a8cbb057c3ba800515de017458187210cba114c579489580ba2c0c39288950619197602e8b0301622bfc0af86450eea397c72240ad81621a2c57f4005800a2baa04fc0cf0b51001674d809f00ba2c0c05780ad000a1d7443a8808800b2c2c047808d000a2c1c58787ad01622bfc2af808b107220cc8288b170d12216c51e8065938a3b32002c00500d2124c032845700ba2c0c04f808d00ce023c3a987231496007c41d865d04ba20e43d584ed0ee5197632e92d6949701745818753135a39ac2f487d186ba20b232ec0b115fe2c3c2af800500d2124c0328457013e3c44046808b011e20e482886b50c6a4b3c57b8e3b1b26297a032ce9b01622bfc02e8b03000a1134579809f08520234045808f00ca21d44358b0f162e157c3228b0b107241442c290d11d990196011805d1606027c002808d00ce023c32e8b0b00ca1f443a988290e460d640fe40658846008c046806700ca1dca32ec05d160602bc0568cda813f3a8c56f865d161e027c43788371905027e58b8b0b16260174581865d161e372458380b115fe205450e89c51426333c50a8d2b02be2a4c04f808d0116292c0478ed110b61ee441c90510c6a212436082790316154a768c0b115fe0234045808f22c93b3634486350d7d197632e8b129d8f33647224c1d99563072751c2e50162016c7514e6b811e008c0eb84890e99001600283a380ba2c0c74d872080cb20ec12e4005800a2c4c0328af700ba2c0c3a98b070eba2c3c56d846b01622bfc2af8a93013e292c34587ad22de26f44fc896b02c61b143f087db094a127415e82bf0a0e08cc618873b23fe278c0c48a3b10c500160588aff00ca2bdc249805d16060234045808f102639ac3a88b0f16160e8c30692d11ff248a40028efa9d372c2c426c05d16061dd43c8884c9cd702c457f8b0700ca2bdc40a8a1b1426278c3458f0491070ecc07a868b0b9e32446cd406580ba2c0c0328b0f0eba1d445898adb1b22220c19d834306822b7c57181091c661c9c0eb9236910701945878d9100ba2c0c3ae8b130ea22c1c56d808d11062b7c39381df03f208947198ae3041e340c02e8b031b221c9c0fc808f00d239ac07a8103135a206c50d8a1313c6308c191880d05ba1ce45738461107620f427884269cd7364405580a91cd604ac1ab8aea9cd70174581872703f202c457f808d0116023c06780ef01c22bcc4d6881b142a286c66c89e31cd61ce42308497084e178c2d48627257d39ae0588aff101639a49858b0a9c6704241a68334910701945878d9100ba2c0c3ae875111062b8c1728b131036284c667849300ba2c0c033808f0e4e07f401181d70916042419c85e319fb0ecc67e488380ba2c0c587875d1626206c50a8d771b223c4416a8e3315e61c9c44185ba9c6701745818b0f0eba2c4c3a88b071036284c6118adb041e0b54191831f0326333c50a8d2b01622bfc5758e33162e19140588aff16262c5c0af8a93013e292c1dd8fc1109209e46134e3390de38ca6c8c05d1e590196788805d160619745898753224a019451c8d911cd62bac189805d16063a6c3ba815f25b13a6e02e8b0300ce30e400f835d240936465838e6b15d60d6c3d6885d183e0ecc7b78ae680cb02c457f8f110cba2c4c8928af300ba2c0c3a98b0715b602ac05489911cde01946c8833b1cd6083c575890d0bee2c5c09a86450f5a033c39b880b0b4539ae74d8ae29b231974589805d16061d4c2df8f11224a0194493916100ba2c0c56d8753160e083c05580a906b617dc09980f506460c9416e83b315ce3dbc5754065924e2c1c56d85bf092602ac054808d0116019404792291b22458416a820f064603d42fb812d01e6177c010848a9b230cf48b0465d9c021972426c15f162d197632e80b115fe157c046808b011e39ac58b877d0efe2c2c41c90510d1202c457f8a3922da2704549809f14963c74362885b1862062c6c8465da622057e32e8af301622bfc322815f11762c4a0afcaeb1d8e0174581815f1e322c3a14ad2e51c75057e14a815f15dd0a565758ec706b2017477e8b0282bf02c457f865d15e6191479780b115fe157c7638adb1d9a2bdc57583590cba2bcc2c186451526027c5258991195e168c97d80cf06160ddc4268a2d145e27fc4e28e350fb639dc36382bf052a4544346815f18653b365758ec7015602a47668b1306b23b442fb81349e331d746474ed1819e1974579808d0116023c7688a2b1322498c7854ec79d8e197457980b115fe19144228a2f138a28ac4c88f190676197457980b115fe191497c860b0bee2bbc57b8e450d163d3c77b4f19811e0234045922925622c4a763cec713223c62763cec71e3328ac768c65d15e602c49868afe9d8f)) (q (ReplayFast.packedGroup 6 0x28429b3c2211eb6178a9b2c4d90a9e1454213528f89464a3c253536380ea11542d953619a563e42057c749044202ba9afc281059d4d762fe91fb0b6d4d6e0fc830ca6b30c341858a4f04764d129abcad702654d560fd91ab0e4d1bae56b813102561bac3064d959b2a1b0a9a9c5831ca14d4615282cea69f0d446cf51a58b06469440a534d81d60c2a9a5c6071c66042486a8f531bf202a29a4c63b0c394d1e3fd87f105194d161ce839b00e94d0e2c286311cd14d060768074a1a30f2c674860b0ed1359e43a8d66991718c421c90d119154cfe13f826098570884198436f86e60dbc17082e307020dfc615533d8eb64b0299dc66f1de942a63a490a90e99386e0fc8726927f28545098d2b199e4a0c70d893f0f661a6442d493f8772444449f88b92305386e5098ccf25062854695911110be355c34d88b9182a386c8c1533984b2006a99bce031a194cd604d8ffd0e9e1d243aa8488a667087c3b647f98ff21bc2998c38f071a01d21ccc755015d0e5e1cc839700e93a461848e91061d4cbe1e08330a65b11ac34a8b9ea65711ac72849f590ba355c4fa511d86760c3480a4005800a44728d5c00523554836002920ca35b00148d6400f800a003a6d9c0051b6522de00288b68e5f001439747a3800a1e8a76bc0051dad164e00285929eb700147ad4f4b800a3d2a00dc005003500660028018803b001400e4f29800a3ca23d3c0050f4d3c1e0028f069deb001477a4d6b800a35aa678c00519e1199e002866698c300146304c5b800a316a62bc00518ad01d60028074a65309e48d74c0f8b06303a993c5870b120852992c1ed18ce4c8e13c82f6a6431d643e1847d0e954c7e3658678a63b0014332866100e94c6e0bb8e1ea5a703bc969523b800a007491d53198a92153471f531198d6308c716930b901a0c8a97ccb5f041e2f8296cc8731acd4b5e67792c8a3ef00148fb52d3800a387c186800f25a30a1c967c17f07594afe145828906214ae607592b186ae0c2a925c75b0c1612fa902c5f50bb545ce002801d22e52bbe00283350e9a2bbc3a44f739ee61f6a6bdc33d041e1be40f5871313a2276c6358c231146248496e8739063e0c8c52d823f05ee0bec29a819304e2059445c8d7aa3ff0acc11151fb800a19ac3378074a3cb218c73892dc9cfb1eb473e8da0a39f001400d8019003a271a8c4ca3913821a2c71d86451f7600d43dc86bf1e3a21244228c152332459613c8c30a2c3001422991e50e421c9455f851f051201d27cec9e314763e7287cc68b1d5904e62a1842509d90316618888901a604e40624c219f0e18c42c287ad18412c4e0d08b128feb1bc43fa86eea1b3121c2b790d8a0831d443a4503f8872127281cc47b0bb536de0d58db6a01b083c10981ee9fbf156c21b849c9f5f070c37a4f6f8c3a185c0c891ce9eb30b2c204410d821a0242797c7750aa21ffa796c6450d16310c2c18a39146e28f44c88caf1a5627147228e430b9221144248a5f08760594237878323813c4640388010aa21dd48fd4f0b8a76492a782ca37183d3bee1da82dd064d3bce1348b389da307245a64ea384f60b3274dc0050dae070477a88049cd705649264e6784421d22730c3b51c83269451b88649b9f15240544dc990ee2d126e1c69f10be064c2e84db78d4a48a26c9cccf12ae217c42d8617054214c44fa4d9184420d4c19844af8c120d742574d8f8c0a35561ae91529a771d8c30284be99b72ce416e8b3699171a1c35f4c838b06314e79f884498972de40f58b1c958f2b1c58d4b1796fe1ddc5bc4b1381960542587c00500321cba585c6f90e1d2c1e7d78bb30c762f42581c6871ca12bfe08385dc95ef001400d801d00322822579c4c5098e145422e4aef834e315a575c2b3011d2b9e08885dc811f00140474ae39f5e211256dc2dd1b852a4e4058fde8f9b160c81f405185ca014202dc2e500b51f2e002816f00e919f63e5809b0f9919e633c80710cf929fe0538d3a92970e144a54a6b8df2373a52bc02d14ad12560168494939b01046db49ad807e40e2486c3431c8122760518e6090c329f487c450b8f32142a427c415208121360538a6a8cbb0104629449184da35521d1c2ab23110a560ec8a7e82bf001400d8019003a2732058c0050036006400e8a0c815f2274056c0050032007400d8a9e8157038c06640a9800a363a047c01b1eb102363228d3081172efc8c88bce80d3312c17d406786aa3bf2002c08f011a022c0028ea3245101763228294800b2bac02e8b03000a07e40548066800b01a40028aef00ba2c0c4d68447074602a602e8b03000a2bbc3aa8b070ebe2c3c0578b1315b6057c57b80ad1d5501a60578b1301622b6c1a08ae3067602ac05481012571019e058833b00ba2c0c033806906121c8c1cf8d91109a1ea20afc0af162602c40028aef06822b8c2fa8e66815f02c419d805d1606001457787611cf62bdc575890d162e19744c68d65015a0174581800515de3bcc57980b1067639ec57b85830ec202bc05485c908c22a4a058c05d1606001457780b115fe2bac4278ef3121a1d841ac8af3162e39ec57b865d0b0626346678d6510c217240af84610e8e1eac71d415f80ba2c0c0028aef109e2bac1ac8e7b121a2c5c3b0815f0eea1c8405780a9011e1244549c60b098d218602e8b03000a2bbc4278aeb06b239ec0568af6909f) (q (ReplayFast.packedGroup 6 0x9a45b653f1a87e0ac415a874f27e21d9aa27c1c918054fde7019436a7e350fc15882b50e9e0a9ca2493f727e250e4a0c53f188522ffc80d8817142a274c9f8541d88b6117c0108aa2a7ef4fdca0e83cea89312e428a845ea83b5124a1f82b1056a1d3c5ff8f3d08525072a26c42917fe512479e82b5283b1dac25c83df283a0c22a25c1df252d512615382b5268a0f7428a8804a7ef0ad441a82a7012e0eac27483b3078e5124038807328864fdc0a880c914c5512641a83ab08ba117c01084bb0972201443f93f5288f442c37754458d0a4f02a21c07100e60eb2a1fc4ad0842116a274c83d09d150c66008acf10be28e49f4cf270e1e2e3a98cc1f50519406642f901917fd13a627487d900360ab405493190e3a07729f2c5d309111f660d581a30fb14c6641c93e5012e0ac415693190976077400f84e91e7250c4a1f842927d150c6a18862ca63350fc2748f39012e008c00f842908b201c40a8862d27d24c62a1fc2b5287e12b47fd543f89d23ce415a809727ca008c00f83b30852116403880730a2a4c640a881df0c5a20d43428ffb09121a8ca1f8757287a4f3aa1fc835287e1dbaa20cacf0e2e211c5bc837d168d50fe15382b5100a080c43f83dd20614f9641e93e484af095c0ee53cd9e7a4f32a1ecacf180150ee0e48bfca7cb13a49f2871d263220e479c543790be21749eb87ad27b14f962749437095a008c214845d07564f840389319003e054431688390d0a006c15a81df1ff63cf49f2876317fa2fb438993c313a14f9600d8ffb27c950e643c8804a7cb3cf40ef93e4a7d3077c1d9868527d150de011845b08ae1c742879319a6324f860d581a30c594c6600d80a9055a0772274c83d09d24f8425d84ad08a6113c41c809901360f5c98c83d2a86350a42db53198132007c2db9429263250bca1886a5283150c62db942f106a50c43b18c81286b509ca19c26916f22dec0e48b7ea8631d9ca0c8879204950bea0980f103ea01d298cce3f2632151c316542982de05429f0c099107a026c1eb83d309d24f8438e8455282650a4352942d90725062a14c8390132026c1eb942507a6007ca14876d28573204a0c5429813602641e994190ade21e4379910b07ca151c402542784d22e0aa12c09b0132007c41c821f03ba4c64130806f02a218b4a11c5430a8e38fa9f0c099107a026c1eb83d309d2008c00f842908b201c4287851502a218b441c88350d0a1a942a693190ed64f841d9842907be21d4402882b07b616bca10c30b283f09a459c8c4b27d150760ef929717d94fee16b8ddaa7f32b3c9898b1d22562de2274c83d0136026401183b327f61c749fc84db0a8613a429d85451882115c25d83d30bb6506e9e394178dda0fa43774017802e2052a05c131026605d407954059776160c5e552f9a5f22ca29fcd3fb0e3a20f404d8099004610a41eb83d3280a4fe43ae8c4106a6502c34286ad0d4a20e441a9417061250661348b7ca82f0ecc9ce935b019e505642f8a3913222ee42d2940d8b062f229fcc83d27f6026404d83d707664fe4a0686ad0d4a20e49e35413a68a50461a58308a81f2dcc2c18b70a81b5014a05c0990046007c41c862d0cfa05440388457095a12e42a754098046007c316815100e2115ca03c4bb095a176aa02c71d0136008c41c8755043e115c0ee807304c14fe641e93fb00461d7c22b8099003e4fe29fdc83d0132008c00f83b3085211741d5845b00e205449fd94038ec61d6c41c88350c5a500679e93ff8d0a4f366008acf27994ff6387884527674ecc5da53fb907a02641d5801f004611749fcc07102a20ecc41c93f78c5a4fd634293bea7d34fd479e8f2727d14fd651c885ea7e7217c51c8f2727e32fb49f7cf3d27db1c4c9f5cb4b03d62cba1efc3e307be20129f4c71317d94f9e79e93e597da4a5c5ff53e38c8a16829f0cc0127bf3cf45678bfd279623e26bdcbf315aa2c545fd8b3516d62d4416a8d7aa7bb2f3c3458be8a7b74f640e493b5a76a2f129eccbe10d162f1a9ebcbcb0d162f929eac46b17914f4e2358ba6a7a32fdc2358ba89e7b3cf45f653cf90be28e479393b8a79b217c9e5ca3927933c9c9d753c797922ffc40a8a13199e366c5f153c5979a1a2c5f353c3999e23e29e0ce0310bd4efe42f93bd94724eee6af93b6a7731c5c5f653b7902a2ffa9dac68b17bd4ece3228bdea7630b5418f53af8e1e2fb29d6c4b72757145422b53a98a0248d29d3c279186500c601889caa74b06840658112a74715ec37784ef22154e865fd863b17a94e7e2358583093a25cc4c0539d80e201cc1d7539b95ae04d27d7c8791f5d32b665692dc90a721e442953998a2a146c37b5397878e101a9cac7bf0f822c3a751c80505463a8a9c9ce450b4216145e0539180ea4d149a6538f8a364d1248cc57712314e3617188e0a71717ac95a524181de490283ec13b20f94e261588222a70f1d548b05385865e1d3a9c1c5e722c14e060848351066d40e62f39038a6ff1214024537d95ae04b29bdcaeb0e994de63a787c30f8a006a9b7c48707920f1c9b75377890a1d3a9bac2a710094dce10f8e3d0e9e15349b98f6703522c3c9b58ffd03f21dba9b9c54d03560ad400d5371879202a41a583c7161e0cd29b7c01b26d14db63e487c7161d4dae3e187c5161d23b647688b0a6d3121424380190091284600e80190036) (ReplayFast.packedGroup 6 0x36661788cd308aa11345c98ca10e3a13a41d98d9907ae024ca0a868520323a4e9a28e92a82b32841eb809b1e720ecc36b862d0b5e04dc8d98db69b330ecc9fa8d98801f0d2c00783089bb70f741464d9985e2334c5c98ca10e3a5164a0c85fd1b31334e5c982f10e3a334c6ed875d28c21f6434283b308520d6418483772366033ca3586a3282951ae42f8a371a562f8c60094699092519e3228bb8a8c332841eb809b1e7218b49ff9431a3661f626edc2f11726334ca188ca107ae026c79c871d076618b49ff91b31e7218b409b8db797fe405c50a893b16963d145be8ddb1801334e5c983c719420bc438e84e919a61d743a98761044a4edca3094671b6e5062a33c35318f20c2418683dd02364212a30c3530e3a18b49ff830d0b3a5062669c3b327ea334a6dbc6a51b6e470c8e7541b8f9e02b2669cb93078e3284178871d07665164a33946128d2506c316813719a63002a0dc3b31e7214ec9db84bb283551a63af941910f23f6c28a856f003a115aa30c7510eaa4edc316813720ee2ffc40a8a15127651845a5546785e21c746508b9328b20ecca039467026e18b49dbc50f0846115a669d3b7142a334c49d8b4b27f62dec3d68b7ea8cf2d2c60093b7142a24eca30d3fb16f9517e589862ca8b3504c1a5850f061a4ffc3165441902a50865c091c3169d505e9a2830ea80703a407383a9051a01d283bcb8323862d426a9cb7323862d02653c0e50199328604c8f3927c1318e096832b02692a8e3ae87d99696470c5be45d3994e2972178c83d05e10f9643f88050ec90bc641a8aa30fb213a41d98b9307ca354c1eb913f01360ac4a2f85d30d4651b417885fb10ee1d3c415942909721da2178c68508521dbc25d84450126318c600885f146e34ac51c8f271dda5104a2b82f11695174e3ec8d530ba60f5c04d86b7076610a42f48685287a4ad4a0b93ce8ba71f646a983d701361adc158913f194212ec2e9874f0ec932863ec8d5307ae1dbc22280930ece41dc6504d538fb20f1c6a994031aa61a141d98429284216bc9df8353287a217c51c8f272772077c1869416a843354c34283b308524efc1a98ca307ba50f41d9885f14723c9c9dc81df0612505e13493cb98962ce26a9cd531902519c6ccc7d90dae3ce429d94169aa70f1c3ec83b30852354c79e8d9918022b3c9e59436a7ef4fdc5ff4d99a8de12ec2f487649aa71f646a9875b2352180c36b4d5396fa354ca3386d69aa73ce4211809518fa2a541344c7d8696506236bd46b0c591b463d593bd10b90f965c98aa30fb210a463e887907ca0f5c04d82b505620a9ca2f88050da21a8c36b94651b3216dc06790c310560cec6008bed27de276c4908b4b1e8a354c17c837d189536663ec83e528d20f5a1f2cc7d17261f6427483c728062a8c5c98c7d19020f1c43c87d9204a46a41f2876a8fd311ac6cc43e590f21fa4379910b07ca00643e194388fd31fa42b780aca0d30d2c5274c7d97262a8c3ec84e920d20f5c04d82b5054e517ca2e880510ea31f42d7946098fb1f641eb809b0d6e0ac415a94210b6e1dac256844518fa031c04954218b6e1d3c2109475009141a65c98aa30fb213a41d9842920d21a14a3c85af28b21adc2a6853f07be4efc3ab8875100a0f6ca105459878e1ab4a2c54798d0a4efca3bc875194551ce00e80191e6d41a6a39887520d151ce3ec83b3085251cc5ff94770b6e12ec40a93e723520d4450a81df0c5a24ec09b830d16fa30049fd8b4aa8ef4ffc3168f3908460254a3ac0e9283151ce3ec8759235218b49ff947186a2293ca0c546f8bba176c587810f09020122a36c4ad28c551ae9ff85b6a8d350c4a2f46d18d9e1b4440254658eb251a23ecc0990fb1517e551809b012e3ce431693ff0b6e517ca325469a8c61d3aa33c4bb0edd519625d86030edd518e2108488a8bf2a8c04b93ff0b6e12ec15382b1056a026c5c994610bf650e428a945f08b15186a2e880507be0f741859418a8bf10843a7876aa8bb12e428a8578a83f0ea41464aa3907a2a8aa01c6a528b14fe6100828c9ddb217c51c8d5f102e2ffa551c8351dda5124a1f83ab09d24fe40d18629283a12ec25e8aa30a9e500c3b1875b0cf9500e31481a307a60f5c9ff94030cfa1d04a0f83350196442c9f8541f867650a41a58c0117fe09a45678b71262e2dda551c01d00322a8c22e540387a60f5c3ac80372806153c3f386ed28320d2c9ac5403961e1f4c1ef8334a7f30eac1d984290c5a50c4a018eed075618b40d583d307ae13a4a1883530d0a51241d9842908b6117c00e80730d4a1534a0f8c0110be28e451b81ff1e4e34ac9fc945706ee0c24779541f86a60ecc43a8757100a07fc1ed8309283d516e2359352a8b30074a2ac0191401514e4378804a8631a141d993bea8530f8ca1853ff819250a29f8c0cb285204d2776c2b1056a025ca1f83b3106a1d3c9f894531dda4ffaa18c3e10ded3bb62149401289250fc1d584290c5a507425d85db279a2fb47768c0127ae07249ec53ff879e50fc15882b50e9e3cf441a944907560ecc21493ff097651543429430a8af2b3c42354558c5a515437686ef1046442c0658334a8ab22046008d8528654ffe2148835287e0ac415a874f1e7a025c1d583b3283a4ffc3165453a7e220d415a82a7289213a43b1880508be21d4439882300e6510c0ff830928a3))))) (q (q (q (ReplayFast.packedGroup 6 0x398e3ae876308b10ab615682a7051934be5dc8bc925fe2ffa612c68b17c50bc641c82f0881b16ac2064a839a5e20521d4c34112f90bc6178862107511b4632f807487b32efc2c18bce879f1a8c1f2868287530f6438e82f10a3618bc21483a90842111c2268835150630941e786d120ee50546a98e45132228ac73146d18bb617bca0c43cf8c5e50c41e7834f25be0c341bb91c5019e1b445158991177250342d34c25906a1c7428d8429184a1db4317842928e2178c0d39475227e507c054874ea8eb10a4317947100da5062a38d42127eb0f846a991c325fe2cfa612c62f07ca1a0c6129431079d309696f806d2792393451589911abe4fd2541c3a905e220d41ec844d08421c7428d862f076610a43a8875d140a2a0c1e79431184a512e2f885da984b2ffc80a88a507c2309474b8b4aa8634d141ab83089507281432f8075004618bca18806d17fe22941f091b310920ddc6ed82cb078e2a0aa18c06d17fe0d3418488a51c9a46ce5df92ff179d2816341941907cb05f40bf830e87530f6438e82f10a360ea432c85b10b56198ca188a0523661c74a0c800f07c9507e04c947c940b19642d8871d140a46ce1e791b32831281632c85b10e3a146ca0c800f263a0c34312830f06520cac066827f03ba507c502543185e20ea42d883d90cb21c743ae9419286246cc1e754318cb2506428d800f0cb216c45ff9419283f198c9fcc62f061e0ddca3a4e6396963a5c5be43a987b21c74178851b12e2103462084bd095a12e43aa875f106a0ea2311c26907c32dc4a078eea8753146c1d483cf0c4605f434183e10fb20f8e9a2830887c30f841f186f48c4750c41e743a98a36188c0be868300ea0ea4a0980f3018e070c73143a990fa1bd40ce83d305620ab4153828d075203849e3c1dd0125188e2ed867d0a360ecc9e3865f00ea4fe41e383c90c4550565b891c3167d188e31191b30a9e473c8e19228a7f321f437a819d07a64f9c15682a7283d4fde67b8e44a7cf0d3418643d990720f629bac68b1d65282650289cb14123be401251cd834e068c06680909bb70df459d4c2597062dac5fd8c07184a2cd26ccc9271abe205c5c08b3317f247345b44c638bb612ec28d845f0b56176a1ecc2f10c420f623b2d34506150f7e15a937487b30bc46cc931d0cc616ac2d886590a360f7c1ec84450ec650641f28359268a2a5418881f514010f961e788811b090f661ef876505e2146c94f8d990b56198c98e85b10cb218bc214845900460f641f2941504ca318c89f91c698c7328c83483e707ba4fe21f2c3d3079e220404c882b0f9e0ca43a7876887b309943ab803707ca0b2c43a882b1af20f649fc43e587a60f3c0d38c7928310f7e3b282f10a364a7c6cc85ab0bb64c742d8865907660f9422283df27ee2df41348c63268a376c1eb913f034e068c8d980cd0e9e07d40234ddb98fa0c2a631c3d3079e02640d381a30f9e38fc0668a9e87bf36641f284b905e2146c33186590eca4c742d8875918c650649a28ddb07ae02643e983df0615376e28d9419268a4982631c3b310fe318a1f2c2f10a364a7c6cc85ab0bb610a433186590eca4c742d891a908b2008c1f2945d01320f4ca3883d68da3212460043e584ca0ecc9df862f1bb60f949eb8bc90d162fa45ef8ef917cd0f961d982cb0da20f942a780ad0e9e0f241114ddb876621fc3b78c638da220141408283061e50623b2c2f10a364a7c6cc86650b56198c98e85b10cb218bc214809b012e0ad415882ad054e5174a2584450e9e0f943b2941510ea1fda3b2c3cf038a2b5c63143e58eca0f949f387f703be376aa25c2f11b32196404d945d0a364a7c2d585db263a198c317842908b2512c3b1875b28f20f3ca408d7928fd52061e782a7055a0f741f1828d28fe07d454a8092a8ff50cc60054799e7a0a9c15683b3078e22046c29437075250cc51c828d17e63c9c0ef8712a8970ab415882b528fe0f3ca3c944aa8c32f8c3458bc8a89751843fb8bff17da0f74a259346a8ff0a9c15882b5078e21fc402947928c151f604d83d6a7d350f442293e9145551ee00e945580365152a3cc74f1e795186a308e0d19a750f46695475902a28546958849173151865f88c071826300a6ccc8351b31514e4358ca2a89f21ac882544d8596514aa15cbb525fe2fc2a14c9d91892339c50d93f5902a2ef47228bcc9b330bc428d845f0c5e0ecc2148d9928564fd26ccc42905e2146c1d5943f2892240422f84bb097a18bc6cc942928571d8c3ad9414a853176c3178c0100460ecca14943d108a3ecc5128ccf1792217c42e868b0f56153c3a7801d044606741e4887d0dea2f8aa14c3b30da2153c00e819d034e2e4c1ef81329b330bc428d845f287e10a431782b505621d3c6cc8763282b3004a1e8fb39e7a3eca6ccc2f10a36117c25d943f0bb610a43178d9927932efc5e792ff180d366617882b5287e0ac43a78f3d085218bc6cc943d1f6721149e48a2a9b330ad4a1f82b10e9e0a9ca248805172621e4a26941899a734ac4228c0085e320e41784ca197e2301ca278bf889d3205494b8a1316f23ecc5b042f1907a20d45c98ca105e21c742748cd3089a114c22a8d990eba1d4ca0a83d70136024c79c857b09163a4ca1594610d6e17ec43b9429105551867a185e9018e177aa15c6d70bf65062a0ac00f285540665fa87ad17f9) (ReplayFast.packedGroup 6 0x2ddc3228b70a9db21e452446eb96ca20545098ccf183e2df20ccc1a90331023641c82f109d2023400484550e3a1baca72cb7d04d252969a29030a5572d7c3458b5a8dd7026422984550af64aac63087d883330684316408da9d6026479c80970e3a10a4046845700e6145413082cf17261bac43d8199033e52920ccc62d10f6025c03982cf03325296202840706ae4e72375c76d0d4e06ec524862d026e053c0d0809103ba1d0c2f18bff102a1bac50a940f1276470ca52837707fe0d5c5a554a59ed62d92375c815142a24ec3ec83570dd60c240678377002e2dc47b58b5894931a9ca72862c811b53ac04c8f39012e1c7425d84b90eaa114411494a5255621ec0468a490d0a2ffc40a94d39426333ca54d4a710b529263168a49029e066403a8091080a09ec0ee54a5885221f45cb94a52952534aa75cf53172553a6a099418a9cf534c5ff54e583321bcaa71c0ed26b925f616e834112f953865bb868b16e5455e8ab8b94a9bf16dc37b812301c6045419b9333008d537614183aea9b73f8c5b354d9807e1ceaa6bc33f198553568b59234811b0ddc2298451268a5054134942120ee2c745bb8b3906860232955c6a72555534e40a8a1519b22e1c5cc8b8d258a2e229eacbf5174e41349ea849ca9a30dac0c7814284e71f8413987da91270dc4449836ca99f11ac39d54cd994a2952a65c46b1c5953265ab8e1316c5531e0a8807102da115ca62c4bb09721bbaa61cbff102a285466c94c198022f245f192c5177152fe5db8baf1c262e6a53bc17b14ed52f682d8afca9772f0c3228baea97351a45f144e9906a13a2a5bc8ed03dd52d600b81671dd52a7e16e8b68815b02b47fd8a9ea96703dc4e640c7818e0112274c83909d152c63228be0a95f2de460f8b60a94f2bdc3d68b671fc62dfa57bcb7b1fc62d8a018c01915ee057c00d8030a9032dfc74b8b4ca88f053c04853bd8eee4c4a88ed48910b93e1635185da9ddb2d840e48b669c1f07245ca4e05a6262d12313cfe916f918962c18c2889d313a41788e0f0ede12e425684bb0ece1894a3c929b0c4e1d3c50494810d0a525c08cc33902320cc2313c7670ede52bc34286a70d4a506c11094968c4b50643b78e0f089e12e425d87670c4a51e494d80f101d201d431387411412520435287cf055e024c0fa81dc9413151c79c4627897212b425d8a9f288e07d431394870dde21f41fd8e048c4b383c3b784bb0c4a188495a46259c1e1dbc25684bb0ece501c95a862f0b624c743128bff14121eac3a08eed149e0ceca308d729ddb07d40ee827f061d28263a78a09152a033419d832d1dd928265ff8a091f0a07d488e8eeda8c23bb27c2ce3f153d383e4808e0f0f564ef4a0c94211f0a52ca9dece0f0f56117448094a70d0a4ef2a53c07107561dbc31694b1003e0324a534e0f92021dbc25687670e9e383ca0c94b30d0a1a9c35280ad0442508480a8eeca9671dbca57c4b90976521c37781c310f9511e54f8ffb288e1a9c352801a9c1f1dbc3b38e0f01c212b43a7845d00e20eac48084bd09762a7c10f94af29621a140d4819f02660cec77654b1875612f425d862d22162c4c0998357172552be9ff94ad8c5a52ae34293be9c1f1d9c3b784ad08ba529c00f8e0ea9531abca0354a780e607fc527830f06ae510a707c74f287a2a7c0eb830d061e2ffc7078c0089d320e427454a58d4e521a6cccd99147131561348b8116f22c749e58b3916f60d0c62a54a386fa0dc279bc5df018e3cda4bec3b512f952861078caca93f2e2471d8b8c98ab205c62a8cbca93b4ffc1874f45979e2fec7098bac99b73d1466d549586660cc4022821b161d13a641a84e8a90b0ed45ac44e985e213a43429485292a12ec25c93bf17fe51e435386a50d0a2e4c43c8ff3293a20143d58aeb10b60cc451c8a178676285aa4ec3f70592526e5878332a92b13a4a42868505e252549df54998f8a0b24a1c549797fe17f477692b52029525635186a50d4e1cbc3b553bda77a216a742cccf1d09519611083388e5f519400c872f011e0ce2a32c7c504425192a47c6ad0d5e177c55d8b0f24f63cdaa42c4e90d0a0bc4a4284bb095a523c9df5493876a2d92a48cb6506822cbaa47c621085230d4a0c92b5069a0ccc1988101008e2ee46e980cf17fe503400b548d902a284c6678ff0806b2ffc79e8815142a286c5098d5f13a637fc667888b10be2fb494b870f005a09dc6008ac916fa2f245fa8be3006a3c7484e54858d0a52149dfd489277d3bb6a448eeca9172e0c1da8b6aa90b116ca4285af28320d349f3833103ae293aa42c6212909482609a8a95241204c2a41d0af16c913a65c984292906146c20689010b6251e494f84590bb61d6479e9419268a505c18581df06962ffc94b93b509d1520e5c982f1290621e4a4391a908b2116c28a85fd290152265b283b516f9521e25d84b90dd9520ea41948709765212a43d4832352116431680711626521aa3fd47f16c9521e8d48ad7290a16bca0c8357152a442c0955485a56a5062a41c45d08b60eac0388759280e18b458994191a122ffc40a8a151abe33646958c0115022c245648b6517922ee45fa918917c5098e22e83ab00e618b4885854f0332007c00c822704c60adaa40c62d0dde066436b547f9ed62df2a3ec1eb16a151e632c890085e320f4178547586b20c2a89fc6a50a9d)) (q (ReplayFast.packedGroup 6 0x3504658819921f65164184868506ee20e46008bfd28ae4f0c51242d390723cf46008bb91d224fa2131c00f11f2116c3ad8763097650fca2482f104c612ec8614263885211749b9807305a620e433e826329125002131c90104c61bba9b9c073069e32c486190fb28860c2247cc83511f14cfe5be90191ed228e410dc96f04354cd666d8b8317f6301459a8b5116d6522c10787ad183e0cf473a514f876a39d460f4fb18f5a1cea620cb6d20323da451c8927290523e647c800f18823ec441c8c3728313ec6620800f0eba20e45be8fa7a3862cea620c8f908aa003c38e800907c70d641f148f9801e1c741788c4110722a8c03980710ec24edc4b887530eba1c745c9835906120c3447c8fa7104203840928407059e0a8c15293c69f4f0ddc8618fa71f624476a2f85dc9f4f2b5c7d34fb18d0a5224a3548f986b2435447c4fa786b233a41fa8f01033204ca683c609218523e66a08f5301ea51643428bfd17722f2468388f89d4739dc5d34e938b063cca748cbe30c8a30021f0c3e1176d13a6a5d8bce881b30143228be487c352c45fd43cf86b60c22007c83523ae13a41e78751001e1d544b886590b62103428d862f0e3a10a4004941704d22dbc58e8b7716fe2ce484b855f1d02286c342868b1bfe2dcc7d3849c879f003c28d84e90e3a0f3c3af89710b6219641f08b8104d2505c5cb43e18cb20f84a0b942c9b6f20e45be43e18c5e4fe41348815170628546958a16879f475c00784e90eda103428d862f0e3a10a4256845307c20f3c2ed86850d4609a458e8b7b16fe2ce43d683431ae50f3e1e7940687c34fd41f08d992826505c0678815142a284c66c8ccf0b522edc5dd911516b136665c392ff1711285e4248a099bb62db2417c105161d003e41a800e811b455c42d400f89d220e40078751011a20ba4becbff015720545098ccf0156189a417cbff0c5302ac5fa43fb81562dec5b18b2d15ee0ed41a08d9881572df4597897d16c90236274800f0ea21d7c046883905e202ac1fd8629283220e4274800f0ebe1d4405582f1011a0fec22a871d28262e4a1fdc3fb0d465064375c34d21a90fee22b8071276e50243168b130bc60ce4245809b044902ae274800f10721c74055845507f653a45c943fb97fe10a43af87510c1e09841fd45d78ffa101a1fdc6bb0b2e205450d8dff111628546bb8d2b15022df46008bc917ea2cbc5d38b4b22320d0c235914f1d2e127428194d484c317f495a40ab907210a4a6184e9001e1d7c22b8515276e023441c871d05e209849ce8b9310f23f6c34286a517fe21e4a2a82c9287210043d580aa84c34f9c9ff862d0d4a09841a5949b059250e45758ffd018e0cda130d44325bd003e046883909d2003c13085d707f518ae2a4848a8c531a8c2f286d71e72150c2ed45d7a7161f621fdc2610bae1c7422b83fb0fb252ac9db86ea87f7145438e944307f64edc5ff945106120cec40b8a13199e3fac342949d0c590fee43e86a30be21bb2130c26117260fec22a94e487f7175c5c9871d17fe11543ec934507f61a147f88a39142e0c221fdc4551d2631849a286d70c524e8c29d86ef07f60c22130c5d7276e2e4c38e842917fe18ac13088151426333c7f886850dd718b49ff8357061918ae3158685291918ae2eb84570a2a4edc5c9862d27fe531c00f87d906ae4d62314c6ed105e1b5a311c685102a33447f545d797fe1d541fed0190dd50b46667911c815b307c5b2400f811a20e427482f1001e0b443b6871d05e20ff40878045284a3ce4a0d8ffd015a17642eb86d728110ff6a328f4b06710b4625d84ad0eaa501ca47833b0d0a40646b98bfe84374f545f140ab867635ca007c0ab011a20e4274871d05e2086c22a82d1001e1f62196cb7f23862d32168c4e905e21c7441c808d0156086c22a876d065a160416883fd284a040404a43fd9e721adca0d862d04424cd4065c0cb00890b467b3946505a2506c13280950672500c3a18741019a18ac314854e865b13a4178871d10720234055821b08aa1db41fe86230d4a509404a80c7019618b450485430e9e0cb418687d88c4721f410d857b0bfa537a1fec4e905e21c7441c808d0156086c22a876d1ece5194168941b04ca0254a0185fd0b6d086e3b684291726086c130834b1a12516418686b70a924dcc0634261a82a41dca3882690c8a2dda10dc45700e24edc3b6821b162618b434286a528da506c110874f0f560cc419d834b1ae6508210dc07328ca3424167939d1f6102ae046883909d21c741788429097612e4229875508a219f40559413282a41dca1094411aa6284c97f8ccf0c8a406442d8685043609a45bb421b897212b425d82f10436521c31686ef0a9e531c0b683fb07ea0ff400c80cb00ea0cdc155828c843712e425d8f390a8a070c37740ab90fa539c37686f70d0a1a9480c885b1472357ca2093e7022a0d340708337008e086c047408d907213a438e82f1011a1d7c3a8826108aa02ac31194e48c4f4f6457b46238d4e21e40dd85fd0de102ae04b84e9011a1d4441c80991e7206643af82f10e3a0984a7582290fa6188c31686a728ba21fc75181dd01560242311c097045204dc0a7809103ba4cfc74886271b6d098604c8f390332122c67f80970852115c039851504c2188c11481dd0122053ca56462383322e4ca768d0917fe09a431194ef9706) (q (ReplayFast.packedGroup 6 0x10a49e1809b012e048c1d586b71546364425d875b0bbe0424a4493cc9b2310a422f80730ed207fc6c89443079e1f626c8cc01287a36443ec83591d7a3fc2551c71d089650641f18b928757048c0118aa3075612ec3ad93592857430c3ec43ab88be01cc3b481ff2856510c1e783aaa857341c3ec4aa38e3a112c5c983e31545048e9e180970136048c35b85e928a911261a98b9282474f0c04d8445089215ec09188771725048e2fd81230ded4f0e342942b28825164a2f821ba8ba3004011821b27861d6c1128cb128654f0e2148c01287a117c3ec807303fe4b7c1bb93c3108d517e35686af003951760118753044a086c6589418a8b31084011844d088a51043b491c7210e2084a2ad2b50fb151062a687cea87f0c2c3ec542b8d4a1a9c00e542983922fb29fec75b15ad4fce5af864516b14fb6a338be2a78728ac4c894c08437108401191c708524f7c51c8a371e4e34ac600821b287a3cf49fe421b8852111c10d53a397da30d661a8b4aa6b32fd461fcbed1c1e2e6261ad12b165d175641a85d490fb0b2420245d581560bc44808023084620e461a883d17261d5c3b1875d085221d49d19449277e209443e8333066206642ea822501361ada43ec8251e7a1a1461f9359019e17dc43e4c3f8bee30fa9dfcd7928314e8e301882b18ab0d64a164c3f9e7a2fb49d193ec986b20e4055883d0eae21cc3ae8685085230d4369882b06aa0d6ca4493f28247048c2db4c3590e61d7461a94490c121bda61ac87320e62e4a43ecbb917920fee2c185a5131a333c6b288e110be452418c94c88157240421483fb107220d4055887d186a1114a0394c2986b1dbc43e8423106a20e441e862d00421084214871d089a530c2f18199277d21f60108423221653143b78423106a008c41c883d0c5a0084885842108961db44be8099012e15ec3e786f3238e3d4c43e497d8e3a31f43ec40ab92020fec41a8839107a0bc42148c3512fa1d7c2218445280e1d6479e8c5508ba2e4ca1481df278a504c055497d8846008c41c883d0c5a0084885842112fa2b5c9e180990332517467f941917260d5c9ac8c3f02654f0e0a8806f03fe4efe63e941892fb108c0118839107a18b421080210e3a1d44a0c8c7d012e06641128cff067225f263ecaa7293930d6480802108460fec88587f909760fec48080210846442c61a883918fa2e4c3fc94ed0bfa51223fcc7f90ddd31f6316883d27fe0544a0e806f26b930d617889010042008c21183fb107220f438e844b0ea218b409b910b18fa025c0a4819904ca089403a833917fe30d41bb8815142a24eca3f4c35851a4d1c61a4c7d954e2e4c43c8405186b1ff437943fb906a20f448082f1085220e41fd8c3528561dbc22293c329861abc00e87670d0a2e4c9df8c7d185550ae61a88390d0a1a94353801d0ece1f64a1593be986b20e438e844b186a2e4aa15c221069a0cc261ad4310fb11cbe5de85831799188e41c93df147232bca0143fb907220f448086230e5e2e4c214883907f61d6462a844508861a142109429186a52aaa14cf3d277e1174a04c1df28251cbe3118901107a20e41fd8b93085220e434284210e5e1daca6186ad0d5e00743e2874f04424efa9f4c34116b11cbe41c844929c9188e41c862309762e4c0e18ff28c471a8c35386a5120220f441c83fb0d0a108417893e928525024397862317fd50a63539428a7d3240435286a7003a20f441c83fb0d0a0b24a15944927d150ae3538839084250a6a14876a87f71a1438e8447089a112c3a8942b17262ffca7483faa7d34fa45ff542b8d461a14a0454298d0a1a9400e87c520de525aa12c81714263594a01d403174d506e3dd89ef234550265ff8ba71332500e5dc8bf5179250062c18e12a7f314fc2a68804a7eb2fd45d38bc917c62ff480c8f9d9f3a37929f4d4390f563a929efd01910b54f6e42c873aa7871ab49e153d597fe2fb45a58b2f16ca07ac53753cf8a9215343a7425784ae087400d53c784a607729e1c6a529854ee680c8eb0a1f32e9c5fe90f917c54e8e4ec8ce729814dcea3e8b349b47368c534529b90f23f6a8d4c40d17752a56a648b5a920320f413145af871640c222ec45d0e264a5ca148bbd180e19145f3445d97e62f149d9942a85a7033c00b425784ae006a131c83511f2003c178826305a611743ab82d10eb646a422c80710a3601cc3ab8429256a16bc4108825061a2a5448081df21f632c441c943d25361a149e78ff11d7a522a94dc62d221605442038097059d3af651c8a371e4e34ac9dc81df1d7a0c2222ec2d3001e098c22e929b28593f8604d8fe0a537002443a835920cd117647c845d0ed13a4641c8c0117fa4f6c9ef4e6398024f649eb8e6303922f12731d3d90d1607245ef4901a886220418585af1055117616988f9286a0024131844f001e23e41ac9345152a11742d8931d062207d40498095012200c222ec26309764ad222dc1c916f10eae3ab82d085a7003c13185fb253623e4a3c82d31cc621cc28a86f70247048c41542d385a2003c13185fb11f251e495a426384c6003c47c845b0ec60b4641c87d884c7003c47c845b0eb61d8c22e890105e2098c21484f500e60b4c1d58839287a3cf4600901905a2515c42294ef276605a41bf870f13a2333c60f8fe510ba2f8c52c8ae115421a3c84e42d185a228921d5c3590756) (ReplayFast.packedGroup 6 0x2ee49a98a1b13c6106469f8a191a5633643428a8115922c243ea860f172608f46ab919f17920ff45f186910dae02240f18209122a1c0a8cfc69f182a4d5461843fd90f215dc4e98a191a560ff42f68775255e1bb236bc691233d08f65dc89d3143234ac66c8a8115922c2442c86d7047a4d56327918510914d4e21d87810e1d1b5e5dc8a8115922c2442c8735047a325c21d864d0dad170629985c1082e11c299fd3450a3a003a97fc879258f070c48c5025906a409291dc5770bda1bb2812cc0100da2fb45a58b2f0686205c50a8d771536309e41e8b7c887b258421e4a1f8d0a1a2c5f188790cb24092314c989258d14a66b9873508c21a1493943fd8c1e16fc1fe87ab04790ff643c85770bda1a8c3fb86210dd908f640b8a13199e286c4f18a1519b235cc39a91c910ba14cc0cb919f1185031607a8d0880db20e45ff8aa7107a01b441c87d90eda385c0048835107a01b441c87d907fa1db42498815069640645098ccf14924f7c1d98d09066203d41028b7d17fa2fd450d89ff00b20edc0cb89e3142a34ac50f87370e762b245408c011772202c40686ff0e02197488885290efa0312036c009106a20f441c8aa7047a18a41a591c7180201b498e8ff880db20e455380090ebe08f40368bf48cfb21e41a585750ffa15bc9a29371080101b641c883d0c520d2c8e388150cfa2df45098d65199e285469587b916122b245408bb9184e2f8c91d806d2805309e322930d23fa3ee4424837f184d48ee342883917722e9c1a588790c4201b45e48fdb0da215bc07a91e7a6e20cca8e3c07326a946ce2ba80748cfb20e441e86290696284c667885d1072286c4f183b317ea0cc410288390cfa46ae86a8bc8847b20d441e8839047a30028c7c0e90b753ece4ff8bfd17c641343ed4f7b96fe307c5b34ec58c9e193445646bd82020112294ca151a56444450d89ff00b2284c6678847108a1f6c29483810a021af48f38985130e22e45208c308e371c6c3c991aa9d231bfc39a46dd9aee34ac98986dd18d9263e235898f1ef5398e80c8a13199e02b2506c091141a024c1a5949a9b330b741d4497d81e225f2669c8991312334a6c8c37d05ae0daa697c7011d891cfe106873e99a7128c25284ff0ac931f632c826098c72c741a08b52954f1c64007423d969620543078a15142634ac6bb893b199e2df41348e9726261aec2848b2f06fa0b5c02891190686217442f8d57194a45ac5848ac904792a8e2af918e9493406442e4a0588d6384c39c85830f9d28065d6846b179d15a62b488049143228442e497da63a16ea47cc477084d22be37683f50ddd21f61ab93908ff3006491d46d18b0622ba310c65b0da112ee2f88fae88bb0f0c43e44238cb216ca1f2c38310910f8e3dc88b885e322e448882c2851b17c40e187f884cb1fdc03a426389be28020ccc2870761048e40b8a1519b22ee47218bc8815702ac28d800f02461d4c3ad87570c4211642d88023107220f400487d906b2293a091c835001e048c055851b0c5e20e441e82630842099463181990cb253945c942658a3618bc214871d0ea21134132947117fe50c46cc42658842176c3a8844d0e3a146c3ec83e50be21a0a007c8350246003c055851b04ca117c1469407084612ec41e88390c5e2e4c6698a3727be50ac731428d801e0994055851b08be048c31784291072501c146800f0156146c132845f10723cf40919407107a10a41788683283211740ef83e485e310a4132800f015618bc28d812308be501c17884bb28923eba178c83912f90a36650943d1f6646ca132c2650156146c0078423107a1c7441c8b9307c61f62132c835107a23e4223876d1072003c41e88f90e3a048c05582f1085218bc553897d0046146c502865f00ea09941bb8aa3149109961658879080a0a343718265055e1fda553c4210bb617c4502c51b14092a8e9dd8a2a949321249e4497d9b322ffa480cbb30abe2e6a3e7cb23041e2d6236bcbff25fe2ee233ed3d30e7511162b7913e801f003c05586590cc6048c28d8429088a19f494f8c9d1d211116551800e806b1be46f2400f815616ac091851b001e19f494f85da801f02ac32c86630c5e10a433e8839107a003c2228bff1802205450a8d2b108a2fb43c09461006919f622689008c431d4c3ad845e88471d743b1845e8437086c5f643fb96de2ddc5b88e5516f5086e9f58f32833310a469741238c4202ae17889010042008c2118421015620e441a81230c5a20f41fd86d712fa2a9c0cc875b280e19f4a1a8e631492025c10d4199a83a026404b81990f9e1da43ec8d41238d2a9e2108423004210a438e84470ea6112ca0c8c7d2862066467f8d41267d25f641e862d221640ec25c85150af6512404c897c8daf0fec2118023107a0084210844d088a1b5a524c15127fe2a9c0378a628daf1da436b8099012e06643e791c71a820b4236bc62d27fe2a9c36b8825287d0fee2118023107a18b4010910b084210a43ae87630eae2a8ca0e845f2892025c0cc8073044a33fc0ff833914920feca2183cf28a10fee3ae87630eae21d46c88359061a033c1fd4ebd97062eb45fd8bcf17d22dac5df846b0d160b749a943fb9e7a2ee45e48be30d160fea6c8d39d080620949df4a4990e62922551c3ab0011175630192b4875721d48394123907a17543428901107202ac210802305e2)))) (q (q (ReplayFast.packedGroup 6 0x2ca45e18bb316be11ac2c194c487c71d8c37c83e3145628945178f2712de32bc7378ccf138a37b471794970a523ee45028b25175e2d6c8128a19076a483c1c0945487c71be41f1899b13be28dc4f084e9140b1a2c50249e1a3fa48b437c88450f02491c017802d14da3a4c53443e38ec61be44e9903b1bda38bc95183e309d24fcc2358dbf1ce238b21f1d1fd245a0f8c4f052a3a5462c924f0d247147a271451c8caf124e1be44f086910d8228140c38b5b041e3bea923cfb913c22c6c840cdbf1649278637c8529204a2784235846915ea30ca1f1d1fd13ca278c4b989c51476525c7dc889711ce06c4360868b156a0f8a81dccd9134a0b745ac93f3188d2b1e9b8949493c314a4716873515c21edc61948d787c6432a10dc21b00da175643a8b9284372fd4600806d0ec61d7410d89e117da2b1c5d38b7d15022b245848bc917c61a2c46b85d504d12b1e2f48b7d04d23c8c5c949e197ea2e4c036875d04361d8c4ed8b7d04d217dc6bc49db97722e9c5f68bc917c65234222c68b1885086e10d8b9284b7336412d8e448437086c0368445043601b43ae8c370ec62f242f790db1ada20ac07a833b18022fb45dc89db174e10e49f749db93a2276c611892116fa42bc5634445a48e328a10dc06d186e2fd42df806d0eba1d8c84094d500da0ecc3b189e10ade16fc03687630f56086c32d84db2076442c2228021091942065fa9409174e0d4c2358f3d1772160c8408e1da6323872a42d48516e1096e12d85a493c31d744f054d597925354a048bf4a9ab0f1c1e4947aa8133cf45dc8ba716fa160c2358b2f298a2d924f0cba71e7a27846f2421b80da507c640856f0eba3cf43b18bb90b062fb45d3821b0c5e1824376421b88723ccca04821a99ef33dc721425b82ce096aa64c5752689531e19e8b4ea98b0b748dd8e2c892b035c24a4c838c8a320a8a3d1471799530e0fd87269d07141474154b1833a069c09954ad971e21143bb8b949fb3006400d8fd913953aee5fb8beb07c23aeaa55cb83177e2f3c5b5858305ba23829a3cb710f9e402c5ac439387264d1aa2ac6f90c8a21245158f2726a6289449c8991087231a46fa85a10b521e0c407858706da0dac0ac81cb28a952761a18a9aa92f2c149e98aeca91f006c00e89caa90f521c5d1548da7da3002a43cbeb176a50045e2548396f62dcc5b7940f1c2551fe0e086f29bb7376c423497d80de25f2a3ec1030089125606a8494a8e303d4099546d8c8a3be295fd2bf263951ae41c8acea71f21143179458a5db0bbc3894e2183922f924d9d24128b24e3c81846538ac24bb212dc0631366194a0f1c33f1c41077612d81dc80db078c0368766a8cb05d40bb830aa8c32eec0e48bbea8bf2f2c0e48bcea8bb02e406d54598c024ad2a2ac8ad271b44249c68884a8a311846d2534784a607d49a3514183564502a24c2d71c813a6e16487c11d3551060678e42a87f160c5ac54318f3e0e8442b4a07803a281aa15d3310786101288bc9d31aee445c4d2541d95e210e4445540785de005a9f5cb9d0d162e8291fc0a701461b1a46bc46b0c5e4c7413388d7147228dc51e8caf1cde34ac4e2923f0b9e212436087b9030e154a46bc46b0df2155c42d885f1fc63ee43dc93eb1166266c46b9218a7d7274c6958e2f24e54f4e05380a115ea11ac25253cd9c5e202c97d53c985de1692939d22d24e5472e32791ca89c715d42714e2b8b52168406b8e2a87c71a3c34891fd24e622b41f1885ca45b1e0c91653c39152261c947c04d251d4efe0be807483c7078c8eb53bb83161b0a9cec7b708de1cd29acc225066d4cfe1a58330a633081419848f994321e0c47c52fd8f024d4c47ccc112619095612a931889d713ac47c52dda1fe2ce2957c26916f145ce00c9172a4e747f484e4563930a158a149d17710ba0a4c14e823e89c71e3405584e2a3a7158c36351a79092467e0b086c6a04b08343dc92dc9d07142438744e38f1a138c50fc65b0a411c0e69589d30f02474c5854529808200fc39c41e39072078a1fec507108908f61c292fc83c701b43b587d51e7a40945f68b2f03c608f429488351426333c1fe8c008a532e4c40b833b1c2e4cfc70f43fd97ea216c3dc8dc515022b245848493142a28746af89d31a56271450c800f07fa2f8c78e85290daf19243c088448a53018c6188989182a158c211c18b0d890ff62fc8422801f10a4741800e847b2cbc5fa8bed1e7a20d411e432584fa469a11ec8151426333c5dc8c0110be0ecc5408ac916120b9450a8a13143a357c4e98d2b1aca27149a98b93064a2f8c43c823d0676181c0e18ff30806196c9a2423d96122b245408dc510be216c3dc8b93047a2f248a48c0f0b06064c05e85c9063202244e6895305c20efa192d30d0c8a3c748659329109108f635183fc83c72fd40368bed204a3cf43b58835102a28545098ccf18021a1459781e30a522f8c3458bc9047a0d048798b64847b1a142948be30d162f2450d89e3047a0c92294c5f90cb24ad2192cb2f0bce0c945b29273280e177423b85b30b72043c0228661285e2e4a192ca131846286c4f1820f0e723e7c192423d90b214a45e48a1f1725078e50d89e30832274c50c8d2b19b21a145408ac916122ee49a981e306760d045b2823d1aae467c8ee8bc8847b2a045648b090766216486a8735179214cc8cf41e393a6) (ReplayFast.packedGroup 6 0x36da85fc80b217e3012a72c35d0c16454aa6fc763196552ae39e8fe2a94f006400e94a693e7006400e801b13e5529e00d8a0e8a3314642be54a38c0e06e437854798252475aa30c0d70c8e168aa25c77b03da319a831c58520c5460e8889182a31f007c8c753ef8d76016a95cc39d25714d262c293489a6f0e5469b50cba0b6432a831c02b20c5154e82d8552a31334e48c44a7f9faa29fa8a5c0592295322e2c18c8a952701045494f6d9faa3db26acc70527dd16d634e85b488df11bc6ac4ac786962b1a2ebc5d71ba10bc605282f0a7e31214a25539b83424fc2018c01d00614c4677e939a9fb3083c98840d185ca0342108c70104213a6e00e8fd88db31b6474d4a0d812a28329a5c34d269547c616b91f09e9708847a5544d8f3e5132a18c2d729454f962f28f84959717c45654d3b8aee34ea7adc2211eb54ed643794308cc7198c2d950d3869623c279fc54927c90016145800498ab0b5c3228f3f1d2d1ec63c8872284231ec41088736988302d44494129906a04a2168c8091fae15e2094c151025231542f78d25104e20b42ee8873067603d4168834f10723102168c12902a231542f7882710e60b4262ad0d318aa0022869d3b50253054400490d302524e7e43b8d16825304a4869800906b24e7ca308bfb177e2f3c60293dd0b063ab477e8baca8c335fc0a88129273e017287cc83921f101768e8883920322f8c2c1805ca85b3934a4752f783f246b2946d0ad17c946ee28d8720a1a700240a88dd1285942b62c186450d164b94a538e3a9e5f1824732c35b1061388630492f692fb077c18848d783f23162193c64517122d542c192e51b7d096e1ad8efc82530544193812904b634945cc425b82522fcc5df8bfb17060c9c35d81510c1e2f3c710887712fa2eb412d88d705ba4a324bec87717e61be45c18d8f0c0a20c419d835306b252ac5a8897d166a245c8694e2182522e6246bc5830df2235a6e8c8771ba104a6193812910ee05446e8c609215904a60948b8e99070d3c4144129972204a4707482592562eda094c82506ba0c9c4398151025217bc4134129904a0d545c88b8f064e20946418b890df2474443981510b060d6c66d89a513be04a47978b84825321cc2bb89190dda04a46e884c7084251e2641c609064d235e8dd8f2e904b0c9c0a8887310510f8616e8b54864f4e7c19383e117220f845cc83e1154e116c412833b069e235c5c34327a73e0c9c553cbe917be38845f043e186b250d2193c327273e2fec5db8beb07c22fdc3bb8ebb145626446578a25199e28bc4e28151154e2d245bd82d7276a29f45e393d90b06320c2e491630f992a9e5fb8aa7105a17cc5d28e559cca202c7954aa7954e189a193c3271ca94ed60a883469cab4e7ca1a4327a73e0c9c72a8b83177e2fcc5e793dd180a098c37c858310b628e46578e6f12b2022c6d082dd27690c9e9cf8151105a17cc1934e55a73e39540a88f8c925751845da48d79fd219145c78a6115d22aa45aa8b1f0df223e410792fd2016249449589271a56271451c91fd11ad53561438074a73f00241ae94d49e5f160c37c88c7189210e401a939f0e1e1eac79754d582a23232a62c80905521f4aa4ad0af1635523e4079455989e0c2aa1dc5831711502637c84391c2d37b66f68b78888b2d5c5ad844516c14bbe28f8517101127865ef8b7717421be44f052a79bfe129a0a8c83502a1463e0879236a21709a45bd4e17a54e16826fac4391e6505460a891b8954f2f845e3943723220ecc977415182a22a9a193c839064d2a9e10d82d092fb2e0c5468ad5162a30145f98bbf166a2f3c9b9826305ae1be42c19055102223844ef8a3712422744812939d22fe322484e88ad10ca1a7c45c4825865a41dc412845a84b72a3458a8c0517e62eb45e7826304b520960e4857fa3862d1a193d43d180237d45f642638f5a30120d1c7ad17dd054603683271c2e2a9c3f4897d0ec2086c41c9409231e16cc4128821238e01d4131862d034605441d68099061215fc11d42638a261c9c0fc82628347442c3168151012e068c1678406a81301b470b8327154e20e498e91c706b22e4a8e2c6030b65385e193821b10721e940558e170ed11fa632c85fb0b650c9e41c8c01281220e403687e90ec2086c8e2832721b62e4a193cba720322ff45be8ac9165e52345f18b651b6241341da82dd183e083c1c08a39147628f44938e6f13fe2714193873b0fc239dc363819508d20af444e51c580da4714a04c83900da1fa43b0821b281114ee29d850d0af5502687c8d0717254fd639e930ca1f34fd45e4880b21f14fae1ad860901d606fc9cd4df5839251845d48df517c91fa69f5913284b7160c21c80350fd2277c3bd877904b54fae41c8bed1072086ca1d4e1d9a8203d470e4f739ee621129dac0f5040a31e45b553198032523a712c1df1c49116e22d8b7e9cab4c645d18bef176a2f7c9d993b51caa2f1298cd45f28c207242068ba927ae310a502d45f28c207245428b0d17ca4f5c5028b66843720e410d520981de0d6c3019208a48f1824842503b86b24d146dd45d790e61d8c56b835d0386182409986f51e02069c2eb4dbb88720c2c18480cf03be36ea749c1d7008d37c62358df09bdb2dcc5b88b6f16ee53bc22243e38ec61f541f18a6515da2e845cd8b9d27d62d5c502cf2d1fc50f8e37c83e313c3)) (q (ReplayFast.packedGroup 6 0x54062a4854d0e8d53fe5e594050b9153f63bb8b8ea9f70aa41528748a9f310e4590c1eb16411c56793871505de2562a7bc483084d315e2a580a918ae1d22023c04700921d329cac47d249530662418c18a6eb50f45f18bc9180252349ba528d803a006c94650bba2b62e9a575cb4705aa2d822a5c74d15d61d1a2a3c5470a861d1a271c7490a961d321fdd331080504a63d5930e81e7017407986a3107a04a21f1d3951dea1dca079c05d1026138c41e80f3001242ec43b8359106a0f8c2c683fb294d53d616a91cf841e39d2311c7ad1ce9138e02e88130c4621cc41e80f30252002485d86a50d4e0d6478c83fb239e138c5be54f386ee537e7c7885ea967008c8744623907a188aa53cb7916f62dfc0e48b828c4704a43428622a7730b1ca1549db86ba070c4ed417582ea1022289d3b90e42144c03a549b86ba070c304812ea87f50fc5ad492b92562f1a1f0c3e1172152063b48e20a7731c94144872093c327845b14ea39556520202ec05d107a04a4342800910723a8c6b3949b106a2094553943d2771526e0048eed1d4701740048ea328f321d48824ea3907a20e40948685106a3a8a768cb4916a23b445a353b9980219149dc88449d473a8c9ef545f95022b245848c32a7eb29e45608b0118654a3602480450bc5483608483551fc243528ebc20f163d46265fd919b17e543e640487ff05520b32856c111161d15f6a468848898b131c26285150af942263ed855f171939f6a428bb50f9e39f2823c35b068d40f619d882c9d773aec5fd4ea3947a27145f18bb917fa30043228ea2a0773ecc51d4fe181520cd27ccc045008e0cd202ec813107a017273ace7510b92a5e54b88489ee321d4a6f4efd834638ea61dc6450d16217c61d8e429ddb0d7477e4ebd879a042c6a04def8b0637ba748c7991ee11ea6038806f0f51399603781fb18b539468fb920d061607ec07580749c3b1d847cc4e0f85b240426fdc3f108e537c641d8bfc9bdb20ec5c94deb88da3a426bfc4290945320e3ae8f48987f118425f403380662702369c2d518a51636302876110610fee09486a70d4a1b4c41a835910ee1a142c6803107f62fac5fd8bf70eee2bdc51b8d2b108e0ddc0e18a0588120a9c20143fb851e20d41fd892ba8be2f121fdc9e11256160c1fd49e19dda2daa1fdc3271fc61be43808a39160229e459581a3124e32bc737820f07f61cec07c94b2917f1814861458d82521a9c352835910ee16340af84e317e9163609486a70d4a1b4c4f0858c8da70d6443b88c126e20cc436988bf2935278609486a506b221dc35389e114222f24271c2c90f821b64204934509c63eb24f0c1290d4a0f8c353868513c21be45d18b61280232447f149e18b060c9c5b0900916ae0b2481d8ed300e215d43d58b651dea50e22c6c3e306b221dca5382c90b1a23049b886d3080d16365da8b9b175e1a142c649db8c123c022c6cb5908d61be45348af11fc60c9c2ab8a390b1a32bc7378da518a2173a1f1c76307c50fee40585d10e623bea1f1c8730c0a39921f0ce0f171d017602e91d6864f0b7482342158c8a33646958deb258901768dc8835226601741f1408b861207ec43e405da8f20c9c02e90bb0df20854045872910723cf210acf1916f1022ea3c832700ba42ec37c880b1e322f145b08bdf076a37c4a728ba280bb46e409486851de620d41f0808b16e62dfc5c194ef07f6017422d408b906a0f840948685042a0f8c5f4826310b628e46578e6f011603d463c82050e6d0f8e6bf83e321f201763b0805c87c7474441a81290d0a2a9c41c93df287a4fd210ac83507c204a434283e3179e2efc5f48a8d162a098c5b5858310b611bc51c8caf1cde022c2e480f901ee11b410a873687c735fc09483e1106a1a141f191d1187e160c12d928d0f5a3ab442d908916ad0f8e5538a0512562d842c182dd207a36fa1f0c83507c23c641f146b7896e1c821f1d4e51bd90f8643a883507c21ca465987631072276a1f0c12907c21adc2a6853f23a221d441a86851e3227845e18bcf16b62f147f183e3146e1ffc69587752619278641a8c831e3247442c181290d0a323c3b189e10c8a111416e898111c239444ac8ce712e62894020949723110f868e88875106a0d640948685035606a40cf8d4108060ddc78c83e1179e13a45ad94ab10910f861f08c83a9ca3af21f0c58329ca278456b8645025621240678dfa864f2e446db83e128f20c9c59d88350df2202c44091d117122e3c6418fe9171a2e646f890ad0ec22e12641cc83187f1d8487c43278df204a47f08f57167620d48e88b8f0eba0c9c1a794f319610c9e37c8b8f0eba2e341938b9887c32e445b6947923a20f840948fe11eae38741348cb11a8208946e9811b1b0a20d444043e1a8f2474441a8e1d02521a144408b3b07c20d6c30588310ec220e461f542d99b234aca1689a4a9db3a7473b4e1d82523f847ab8b3b29da0d3c5c4858329d22e142358e1ca9e74bdc11254f183ae0892a76c68507c20d6ca74c7631f190f865c483e129d1539e43c82c90f121f044005479a3ae03cea3c94e71b6e1a94353800905ca03cc8e14dd590e61d8c2bb8dd510121c8c00d828103f953a62c18981130650045c24a7790722e9a079c87703860d7430494e515ae3c0409a813302022c3c07982c9078e29da6eac8730ec615dc6ea54e780b6) (q (ReplayFast.packedGroup 6 0x42da180c0cd0eae323c713926b10ce17fc3cf83a5060221446d990f90a2a16ea3cfc86710ae1e7c6b5879d01e216ec531802308b142d69f090b4aa4320ec5b2549f8eae323c004457d907215f2a1dd11f18014b3e5bb920190762f8a85acf2f0eae323c5c690b5107a033441b8f2f0eae323c80782e517322e3c5aa8b8717122e2ca848b8508724b144c68991199e565a85ac757191e480485a52339786160c5d95201a8762e1a85acf2f0eae323c5c48b8d1ebe1a2c6cd8a39195e1724230911f17253fa63458d9b192242f2797c75710e63cba7e1c69521793df690084a29e7f3cfcaba8bae9ebf3fa45b643cba4c616941cacbad08722fca0d9c63b114105c631d8bb8819b1d5c06681f9226a1e246478b92819b1d5c066802102e20d3c0d9909b20823f0c24284210906088456b87212aba053c3d341b3879603343f281b282e303341ca8485019a0e542108170872b1d5c1ca4171879621cc3ab80cd0042323c39087a70fca03ac8208223012e044c0b84f3faaea3df275ec5bb000a0c2a1e5c757079536d65cc863b170d329e7f4900a819b1d5c06683ca872b42d4aaa417186b65424a839520819b21cc9f08757008e399464781710132025c0668145194e03d40d3810b04461d243a687ab0f7a1f94244825f0e4236d41ca84ab170e566c919833b16aa527c51c8927195e42bc8c88b72819b05c404b809910ce4f843ab80471cca1e9c03a872108a2143c244911f0e9a088c75e80cd107d05c69f087571cca323c79f81710f4e01d4390845128c63d7c8fbc09b05993cfeaaa87c32a7905c63ab804727c20d6c072807110ce1d5c7328c8f1a020c2c8fb8171259e096c2448f3f0136151c31682cd107e1e247af4395872a0dd2653c145194d47ce35591f2a7c31d5c82341b38eae1c843e287c31cca1084223844b003a1d3456b807504460d3c0a7c105036603ac09540cd8216053c6a080cd27c2039428d8074ab37209c43987bd17c53f861aa90f321aa04246fb854907a23f82accc26310b51ebe10784690f5e1ceaacbca2b13523f8c5308ae90c6a162c30c86172b2b211442484fd2b27056c994559196be1a245ae558f8d1239daac6cb7f16f236ac5bd4f699ed22db2125c5e904963172ac5c63529da3e42a8ac6032a2939763bc8e5cab13337463455879d320fa486a558583f601d2ac1c1d7215156060f587771a250aee2af81630d8a061c44e81b111ca30c43bd82bb0fc555fe5f28a3317c155f65838bdd17d218c45df557b896a2b5a6a4d0a70f0903ee852870506aa1aec07d801f00463524746908701de0c3474983ef11013526011801f180a18d41aa8687177655ec067830b061a0ddc749926d066228941d98d48aaf7390c61d898d07663594abd40fb8e0a4294602863506aa0c4c2c58687150a2b3452780cf01de03845dd8f991c86102c4c689570c2e18647218993189226346b28def2292477c296818d01f6234c4bc919326a6134a42ace8d01de21546d9844f0b7955ee1aa8d41196203d48c88bbb01de374c52755798c1e182c3018ba9177610e4318939288e722644b4858322921724744800d08e536365df8bcf17ba18c46c64ccb902a332c6d25571aaea55c42d15577902a301aabac5850b062f022b3c47d0ace130aab9cbd917ca4af45e55571960e18c45ee556f8eaa1c82ab6c5410a9a1bd26e5c0f1069e372c186830b0e3a05fc2de531b86b2400225bc0f106b6180c98d8134855355ac390809b055212dc3ff556b8e423f5c40484b7896e438aab4c10326fe1d3aab3c5dd020e460aab2cfeb0e7a285aab1cb8123e22d3aab0cb750d122dda892c06d2a36449407943218312061c1905541aa822ef2aafc1fb0e4546fe3be91be9ae335c418f555d803a544aaadc79b100555665df8bbb1df22ed2aabca131846078c5b255558ea21d1aaa9c76f0e8d4a365bf8b79170653bc77c518380324a32762d1111d8a460aaa8c1db0445553e1078244aa9b0d2c5255547867e551aaa5c14306e1552613e825eaa8f0b546075523820a548a95dc041007a4aec55a5545808200f48d28ab4aa8710e400b5541975610e45f84c1b9766306c5ef553f88ee48128d8c2dd221d1a3634691b083df23ac0f7553d8ea6152aa9dd211170953fe01e8e888a4f19142c18a13143a357c6b289c51e3a42f48a491810d7e1b0429394feaa7310042039331268a0a2c0bb83aea9ff061c44e4f4f97523d3ca7f490192022eeaa9bcbe117662e84a008bc2aa6b0b2c40055338ada200aa98c75900d9494656e925115b154be59a8777166154b665e8bf29fdf2fcc6d48bfa884b10947f7552b8a0a13fc35f552988f2109a6d3cbad179e369c5f9552783f644daa92c62f1ff100d65e1803517bd48c645c9230aa470d3419952a58bfa4a92a90cad70255547e0fb8722aa3b03bc18854dd8f062fb2a65cbf517922e9ca658b2e9e73100ca6e84068f532fcc5a8890d1669144e2a38f390e421ea4289551b8e3202aa702ce0516ed546621b8c329833306400e551788f212fa7d9cfb31459545607185b8a57f180c95a80ef06b64afc301835b181602ac4164c938ec2324aa89c4890a95544662c90e903fa01cc22b550f8a8e10942a5550d8eea1c84a1e550b96fe402c5b3550986b6290aa83d4650389541643a8cb2aa070d744144cb7996e006a75aceb510b5) (ReplayFast.packedGroup 6 0x1ffa8c1d331078a10128b9c60918ed1f163e287c3003122de45b85e2a18b1a545ee5071841e3d5249ec47d1fed075649e89a914560db41b586171096075420e84fd04da41f2828ceb5180d3f7e5fb8b6729422cc27e9cb7305ba2d6a76ec5b30b6e113c078807494cf3cc4604881914ce2e545748aa914c22e4c4198839173224fc5c54a678faa30245aa8ae915522e4c41d8b6d1ebe0b745338edd0e56329c40b8b1f1426082c66791db13e9040e64385db0bba040c0838cb726fd3e663448fbb141e154a798cded16d93b766048cfa9d37333c6118fe30b8642ba685cd0b215d371e0eb822299234b246488e4a991f4c74a2c4b0fa56a490428d92d294cf2e445aa8b9310762db47af8a3385ba0ea458f429783ca002c14b82f702ca41c2508c03d007e3ae45504a0f90b60a8442f4a0d8eae470a505c357073e100a503c55f0c6a3dca4f9d06113c1272e57d8b5a939321dc41849c786b628d24dcc35919c926de28e85b287ab026c1ea49ad869e0c2a4c7ca33178d131680284c48ff30c9418440b19cee00966e38f46803b1ddc7c8401ba08e17dca8381092af6178200cc0b1004a45cc00e801b0032271c3fc83b300a20ed49148a0d14151fe600e8019003600943fc89c91426333c4c7494785f60bdc0b28279128d26aea9585a0931f217c4c78a1128f64b24961498f8d0a460a4aac20f2761198e1a0820f15bd19566e287b70a661cea2e4c80d05b20b6c44689ad117a1ee439b42bb9426308c10783411436278c39b880d06460c7c0c986ff0e7647246b28d3f131e03dc4e68885250a1cfa135c61d09fa21120afc58b0d2a409c76e85c8816320eca3d408f86e63dac135824c8093458c023c89d0d81009601280b080873f4c19c40319e621cea012c031004a4a2450340399c961a548624031804a18245034025807227cc00d8019003a26dc012804302be1eb400c801b003a00e44f980430062057a021c75b008d00c66478a110d1600e44f986bb0e56216c51c8f27006239bc0474031991e28444db801b003a006402480431016160c2c58a0f137217fc2628761139600c40078662811f323c5088deb0d1600e400d8019003a26ac4aa8b0f011e216c2378a39146e32bc2e582bb0e6e31445058c79245241544e38339078202c215dc9f30d7626dc00d801d0032012402186f926321d8430584c48073323c508801b003200744db802500723b9c0af40398036007400c89b7004a0124a9e89cb0abe323c50889ab12aa1a2c5338039010a16d423389bd13f225ac7ef816323de09cc8224039991e2844345801b003a00647cc80492a7a26dc0128a6710b6006c00c801d136e00944e5855f191e28444d58955007228e451d8a3d195e27fc4e2827322621f6c0b186bf05763a6c44b8e4b136219527ccc01b003200744db8025009254f44e58c8f142226ac4aa80390b061a2c53384f710b628e451d8a3d132232bc4ff89c5203e0aec8c84c8f8bee006ca3949b78162007400d801922e621d47cc9009136e48a41ac80cd191e1d8c3ae89f3139641447458a10a0a3057c107801d003600642358da513ca260c47189b920e603ca647c9b7191e48a24dbc2e5003600744db83ab107a4144a7295bd14221a54adf8a1113e6006c00e8019141e3e64024804313b6281c3188c432a2157063ab911eab7b006c00e801907560b940218b0f06ba17dca055511ab7a057a6eac5ff1aa926de43a90730036007400c89c7009256f400d801d0032283c7cc9009076a45cc19e82d505ca21d40af80f3041e414418f8585124a415437c931928f61d743c488272a221c8c6ea89b72ad53e6600e801b003202c41a98f98ab7f4c643ae9510ab7b023c3ab874c958f03b40df812c93932064058801d003600644e4801d0036006484b834124522b1c50555bba1d63c7490755b990763002adbc5b90a363d0a6b1c5ed1ac556d628a851b0de53e263358f88ab670e548978bdcab63041c0818cb7008956be2ec81a90a9556b6a80854b0352177a831d06310b556ae1bb926ca16b03341a790b4ab5320ec5ba55a7a6be0ffa858c5e906b612dc077959d026204d443590b0aa0f0d6c74c90d5033a541a9b5cbb117a22f74abe8e54a5e320ec5eb51ffa13646768ff874c9a9338548ce810726d527b66958cd90b0a49b442285a104f2059428388ad112e018c467896113da569c97880d905da35244d252f1801a02dc97855a799b216142d0850708721e12297c00d016a4d244a0852f09a556967a185b908aa19fa773c7ad1dce1a2c4058eacab471a542c58eacab43546c3f44ee79dce3792acec603096e4afc92092b50a3619fa608c845182244aa76fcd131dbd258e3ab8c8f1bda258aa4fc3771d69258ea4f80cd069e1d5c647833b1e5e2e344b1959cab3f28946678feaab3b2e4c5aa87bd0e923fac1028a39124e329c5b640cd9e5e1d5c64780cd171a527c4b1559b8d122f729f0cbb910762dc2066c757191e03349f08b88ab2f55d40ff4301970620f45ee40cd8eae323c0668301260654245c9911f08c22e145c78b87217a10e4763cec7133555d610f8e2795de0cc2180c757191e0024180834f0eae389c7978c8f17162e3431a8b98a7e74fcc5b5555da3c22d7285bca39124e42ba180c757191e3cbc31790b506022e6485b8b8ca4d71a2c5c450b78c6a2672531c0230842))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x20d41899247201e40cc3188aa915d24abc5c4422f90ce125c8a684971bc220d4b1087571b66219c1178ea797a62f045938bd5168610e40f58cbd248e27448078ea6845f20dc11752af887216844c6895712823594667920b1c96477c0c6960c845f58843ab84971bc236cc4338b890d2a491c9578b911c26267c4f18dff1336274c23584390df24cac6d284a318d208bcb0b4de1906a58a479f8de10b0a513c5c556318b0a2f5a6f0d6291bc15286a508bb0ac5f2f542c28bb6ac5b2f4c2c28bb4ac5701cc037867b276958a643390872c421d8c56b8db30f3e589e83a9625a412125a83ac8671d16125a3cfc86720e516b61ac8d79073e0c2c2d6879e994f3cf44d249299b6641d224bcdb320ea58843ab8b91092e2cec58f8b55041e0cf4653883716d9125e83f96210ec642ac49489e31a7e24944e986f9163e2d541078e2d03d60cf412184971979588e4198f3ca6571be4995562190ce209c4148833106e18241ad9418ac3f394c458561d9066586e41b9418ac33026404b87d2ac2f2c7416b8b18888b1a245f1410b96c611145af4045821601129d6cbc70d2a2f526d9c75d10ce209c6d9875d0f2e219c414835d055136ceb0b875d0f2e1c8c140872110ce17ec78388571b6620a41f581fd21f2008c9d656178f2e1d7443388270c1255aab0ac2b3054a2002154d56b05521c8a474c5f30eb611fc474854d2b5d41e60e1887908113d2e71981091ea63d2a748c75f1d2104a6094907904d22c72b09cd2b1342212430c8377026e0dd283cc1291652405480d83c1067643545929079164e4d3c07a8999257941e6094907887e7200c1f987feac2320dc59a4d8b902a362c6ec507984d220f458e4f598d2a3aaa094cb1920360cec80a833f025221e48e18283963a20ec597427b87fe41e4037827b06ea20f47a9934f0202054a094c1c3163204a47ac840708063d641419079a6a20cc27acc3c123862c72094c1c3272e3d6409485fd23f60b2c2048407000a0f2400c856f27f21bd2094c1c31eb20e8459a862f272e2c8c7a980190ade41e407a8109164a58441658409080e0ddc00283b302521fdab08c3a1166a1884593960f08060ddc9368a2b195e392ab07c3b319210e861d08f06a0f3070c9cb8f53003215bc7ac862f16322cd483c840308120ecc1e082cb163a188474b8b27144a333c964885f164a1a1425d5079966a070c9cb8f53003215bc7ac862f06ee001483c83b307b604a4a1c507982fe070c20382832c1d3d660e19397163241e47ac801907920414201840705064d5c3038ad7025605ecb07d34f075d4d5e0e18ff326ad58365078e889eb32cd40e18a5115b215bc37b86f30be217f434286a5164a4a8c5918b270c7638044d48a2b1472186430b8849108a4b2450784fd031e252a1d0c3a11eb14e5e1649396ac1723844e8898d18d20bcc2d25609838621bc1ab839f08124ae41658d6b1e0e5812b03c1c30c0e1bda0e8c701134a074439c519da33a1d1ab02c39f2c0721c442b56018d162d02affce711cf11fce23087f291af008c46b55fd8d124262afdc721089601d23f9c7ab213505d61cf8d6b0fe605d418542a9855257e614082cc9b671e5c78c88670eba209c7328db32ad60aa416655f781d657da6d9c86d1e0e43e442b85751b6557de1a6830a81cb039404855f59a2243e29d5c4a9275557ce6e38e92abe30d6c3048d00abdf1fcc20455edab0a0c22af5c40308120a9c16754b38a9206a400c54638bfe4582854c82d10561d8c4404e9389c61d34854946329653706011801f1d261d0439147c18f7e1f0400c401b86aa43547198dc1003557a64349246abcf1d4ca8152b7a56e21121eac09907a910c64448431186136be16e8daf20153f763e38fdcabcb180c1ad80ef026156ce243950119391f4630187d0ab27058444e50c986ba33921e9c09901360f4a6d5d0c9148925ee37c8433087600bc73785851b421eb46d589590a52216c0e88a371342250430b80c10a5a25ea64dc9c1137e264469583cb193649b2883d3b126d6564c73b9107297a2a1460295df132228ac78e8845265249b2ac9c585138226fc4c88d2b134256cc7a38c7f25f6211493686191602564a9d8c689276251eaaf1cba9175a2e8c0e48ba4a6d72f649b58bd2abc33c9c4c8895918d20bbc2d340b197ee2e940588beaabbf2ea47a38beeabbb1eb457d55db967a50045a055d98d123acaaebc17300e9039e0738090a4631a4491855d590764f7aaccd59917f5574e65789911e7e54dcab894beaba34f9c1858a4f03ea0eb2ae7cbb31762240476652e3a5c63c22877c5f70ea6124c56b90ef171a0d646bc95cf2b0e2d7aae7cbe11cde124c56b8e7910160d646728d79132242c4079957d1766313c6bc8359111e4c42ae6c7b9076e2172ae5c635256e3e42ae4cb5f1fc62ddaa3fc87928fd571e41c81390ee543b637f90ec9ffb08747fe8748ab8b1214ae1c5db0d5256be2ef95af0bb54d8e8fd936289e3151427855bf8e461c840fd845500e956f6078866f0b6d54ae14481feaa2354042a554ab8d1252aaa50c689176551ee5ef868917a551ce7ea8a78a7632f649b58b9ea63324fc40a52d38f8e1f2400c52c3878a006204ac695179d024ea5880a88123024404a809300314a1655a8af514da2f3c5b98bcb127e2f02914c8450d2a52aa8f7c78d0aea) (ReplayFast.packedGroup 6 0x21dc5f28635081a0e9c5fb80fb16ce0b545868acd150a1be4598833d03d636f41c1838505e2274c6958d77134a445c8ea82972c3d0bc610788fd124a277c51b823f23b6409432a82f08baf083c19e9290881b2e541ae860b169a03ec5b383a717ee28a467290c317de30145f286f90d122ff4206883b08b5103616e83b5064e17142c28bcb13662eea07dcb9506ba182c1d3806717de10345a6908511822f9407d8bcb021238cc86a923707ba3822206c067074e0b943058b9506ba3394602840d1be250ca206c3a70c162e5403382e5081a2f2c598835d19ca30145f78bf7161a2b345428877186e070c5dd85d708b60f0413d8331080e0e349a845d78c761a542c581eb0df20b5c82a85d7102223844ef898b12422744812939d0c3245fc50c9353027a30ca206c35d19ca04246cf88c128690e9e6538be5074e40cc81d43a7881a329c9eb8be5074e33644df898d13221b7c5e58acd1776501483a8de1180941d66b29191199e3c743228d9b141e32a436081931139329e36f887717290e9e36f9033169a54241ad83a70c122b5c6538eb70dca4ad2653d033169a54241ad83a70c122b5caf88bef0dbe21a46028877175210345e58bbb280a10e472285a50c76033c5ec8135026220f40df81b92ba2044c00f8a4e874f40cc36f840d17962f9481d8bbb074e2fbc83a8c051102329c96250759bc21b7a80ec0f51c950e9e1d3840d20662f9481d8bbb169a54245d48bcb087255e47228bd9106a46a21d3c40d20662f9481d940517762d34a848ba906b61b7c5e58d0117de2b5c21c8e450b4a46a4067886b203a0e9c185503b969a0d6ca84840d1796180c95f8d0115ae2f645f780fb241140ce1728db29e9f020c04287ba994f1b7c435887723522eec20693d717ca30145e58eed0ea608544cd89bf1e9d1b7e2068bcb161a2a14819831306aa421c979903717762fbc5d484390dbe30146538b4d1296491c5f2494b8d161914962898d19b2264466789bf1456217c50790eb109241ac4a54ca78dbe3014819835525e62fbc81b8ba9210e2eec21c840d17962b345428d850c122f948d493d7258a03ec4c68cd913222f6466789bf14563c7441e90cb16fd1b7e819835525e62fbc189840d17961b7c65380fb24c940ce5b38b95081a2f2c1ae907325e62eeca028bef214a40dc5d48439206618248618b4d16622b5c19e91b7019e294a819cc0517762b345f291a9258a011e345898d19b226446678ca9137e3c747b08a0f008d3d9e66f912a9d4f0b540f59186881b23a42fb8db319d22b5c447840d1bc321ac5ca488f86b617dc95a90b10dca3ada206cb95177636cc823875305ca2ea454a8b6721b62f94206888f076a441c41e8b7e911f2ea45dd8db321b62f9420685f7208e1d4c5f78439180a2b5c674835b1bc216a4067888f026937864c68991199e28ac42f884528d64ec26d9cdf10659329e41b832c98332f6441e832c9577008c24291fe952b0d542fb90f1181a306455d8a94983317dc606848721e206ac9064c11a6de0f243a69511065e4d9a581c39d07fd2a569bf85d91ecd29160d58c5694870d5452148e98eb623a20a8c0f3105a568451a8151107a50620a8c0f3105a546c2d9931d106a20ac522875d11020e6c0fd90191c72377439381510eea1a1481d8ff0948b03ccad088730ed1276e077901c91d323a46cb492998320242433c4850e8d214631895fc8ffb0ac4114479f8d7609a41968b6f2bfa2dd236fc10b17ca57a45b3467b88721ddc60845ad8f6a09ca246c3e1173105d674e926c8217219c82f9073106e05d42d688670216378441a96210ec61d5c6d98bb517362ec45db8b3f0df22dc416b9247229a2ecc5d7846b160505d62d6905f06a6219c65188352c4236cc869848d073e05d442b8e390dbe58ac87d811b18f1175e16b89808b5b16b42eb96211b661d8c56b96268baf16b40858b868b5b16b40858de1106a58843b187571b66513c3cf8bb517362ec45918b59175e1be42358e2d13be27944c18a45176620dc419932b19b6329a2d6c10b2c421d5c4338bb720e641d408596210eae2edc3b18ad71b665892246c8672c421d8c6d985ac845f0ed46d7410b8216123411796210ec62b5c433944f03860d744ed86090bae0e840d49356821708bc43391052c42123441b88330eae36cc79e8de10216336c4d289df133620d43b1900f29962a52085d6210eae12341178de10ec636cc433883706b220cc1cf81751e7a215c185862f1af2033c36f85a3131a23845be82dd289e042a246c22f10ce328c246867b024a434a33dd5e9106620dc4338de1106a58843b187571b6619ec433914c891b57a4b1087571b6620cc41b822f10ce378441a8763091a0e7ca27867ba01e3cf42cb8ba716962df44948ea720aa18c44cd9536891b219cb10822f06a621449cb95e90b2e20d442b840308120f243fe87eb003240cc0be867b0a2257a4117835310ce328c41a96210ec61d5ca27811b0d6248dc2a78023091940ce117835310ce588442888570c5e20cc41b8de10ec61d5c6d990d312533cf45d38b4b16fa2fb421c82d71c2d214642895ee8dbf1b7c1d044978ce233c2117d6210ec642ac41a8b8b045e24a441b96210eae219c745849720654cae43392af8c1233a2819cb5517222e245b682dd0df21a54a2d449790ce08bc74589291bc2)) (q (ReplayFast.packedGroup 6 0x2fea7c7cbdd17d21a1c5e74dc9ab365662510cbe10f9f2e84ad18bc28c4720eca5441b397b22f545cf8ee717810236510879117321e2441c81b30f9e20ec51086230eea3f846a9808d0d2a29365a191c316e902365048f8f011928863c48ed703661f3c3118353190240ec41d8a210bd22afc38c882c944309a48858e8906591f3e3c886230f121f3c4c7c83b20ed1f3e0d987911072188c3c987890eea1f3c5a68b4323422cfc31d8f09114228b451283b313fe333c3ee885b16760ae434483531b9254e23e7c1b300ce06cc41c86230f2a3b5c3c987890eea1f3c5dd8bb7282a2ec45cd87ad140e2e1c5d9835310ee070499895ea8f9f1e2456b81b30f2220e476b87750f9e263c31d8f09145628b45128caf1cde27fc6678a4d238603ec5108f7590762c72510c7ad144129361aa8609037e3a64099901d178d288618980590fba0af4510859d1721288654791c31142216c0cb83bf12a6022402094d8931f18244608b8a8f9f55f44228a2d13fe03ec3e78bd514422f423e7ca2b132255f40aa83550f9e421444081bd026a208606792628f9f03ec51789c5144a333c5158caf0bee50dc80795372576216c150898f0f9e458c835889c836743dc77681b28f3f21dc52641b38f3e43dc3c888390c461e5476b87930f121dd44108f7522ae070443b81b32386401c5bd933106ba57aa0d9cb43234206cc59f50079eea401c3d680faa00f21dc450862f0c12441a410c79f0f22188c3c488211eeb2d445fd8b6b166a098c85f48218f121e7c41c86230eea09a4410885f147228dc51d89271a5627fc7ba8b4517c22d7c59482d521653dd67c88bd917aa28868038b9e904320e441d95608f9f28945178ccf138a1b04abf479f8f12288456b87cf076643dc31188390f2a3b5c3c987910eea03ec0de835d229620843cf953908060ae41bb817b236e442c7ba90768f3f21dcabe826922161e7c5bb482186ba4cc41ff95eb059e0a8c41083750f964c428a5d0f706ba1f3c3c888390c461e246e883472afa403c79f883b290a41dc97294a894433bb487b47cfa07643dc3c888390c463b5c0aa87930f121dd48ab883b266a28845168a2513fe333ca549591032e21643e783b51ef62adc52e8aa522962dda8abc8770cde17ec883c1c1252943de3c4862321ee20ec7af4ec995f611ac76450f7a2ae2e4459d8b1f16aa42fe16a833d239d42c65c58585170d429606780f5026142267098b9ea0771d84a314dcb81da180c096462390763b5c311931b0c463b5c3c8878920760d3c6e5871b0bf62204414503b8eea3d7c81d888119262e448529437172a28ec3d689ff21122e12852c5e91a361c6455f503b8bf656f23e7cb290d122c9a311c79110721e543c987890eea188c38d887d0c4620a444086091059188e19d8359069e3d7c5cc903b20ea188c31d8b8a8c471f3c3115075a7422eda81dd15711410a9e1538408a0673aac5fd4fd98766100a275c44709d537f61318dfc9f3b20547558a1514261a3c6958ccf250648c2752c7ad17d24f747524f9397d24f745fd82631d4b2f3c5d690bf1f393a265b78b771dce2dca716d283057a3e4a700ce0113f938467088a689c134bdc072830a8c472dc45dd948516b22edc16e86229bcb0ecca794db38b0632a2653c4472a2d31460e186070ddd302e30f84fb09a5166640588450b321c3a494c6bb27ad0a9e20182a726bd1a5e1a08b308a4f284c2938ccf141d163e13c90448a570d0450d8a130576278c6118d651fb238b407c880b101a34bc8a88fbd11790c6e5d480fb18061aec2df8b0d159a2a142958bf727a20c6a295cb670d160d4407d8c03102a284c6678d650a5603d475285cf0b1e1eac23095528a57367c295832c8b1f03ec601881514263594667868b06a21aec2df8ea50b9e55cc3d584610e8e41bc42f8e3f2a360ecc0808d9f1a120cb2080c105020224a218dc815142635949eb86bb0b7e384c87a85cf1016163c2ab88151436284c4f18ccf0e7250dc5078c5103263a2207dd0a501f50a7e406846b0b0a266c4ef94010d2617346f287390d2e02f418d829f1d110e9e084835515ae463ca83940a81f730141d38c0b01e62f645dd80fb17522fdc5ca835d194e36cc5e5910515ae561a6f7cad7236d329e5b38b95074e302c0798bd91776301431d858501f62ea45fb8b0d159a2a146d98bcb1be22dfc1da832d21b62f94344885f147228dc4c88ca69b6718ec5868acd150a11ac34a8fc31bde27b44cd4ca793da168a605cdb301f6302c0cdc0ef06b62b5c25b819b111e482422a8e1f29aa0c32447c88f1d15066eaf2835b0c063adc0cd95152482044a605c603194e40cc6058b4c994f180c1aa882d194e1c746d98de181de4f9a653cb9501f60e9c3b487d09023180c41646df86ba180c672440d8c6a576207dc3a70c162e541ae80fb17b203cc51a92bf081a2d9c6408ce5107a50d2206cb9501f62f641d380f306ba28d45f792bf169a2fdc305840d1662175e16a86f9067a43da206c0fb17b20e9c07992bf169a0b545ca835d074e03ec5ec80f3146a2fbc2498bf7161a2b345988a3713be249447e820f067a175c812865523b64a1a07dcb9506ba0e9c5fb8acd01f62d9c20682d50dbe2cc470e9105067a2fbc5e586f903d6162c40889a51d4e248499182f08dbf2e5436f8eed17dd1b7e5ca886b180a) (ReplayFast.packedGroup 6 0x30045c9943d165e2d2c1a18bff10ea0cec8338bb929ca2e9c8828f3d01e62f5c79f863b1ffe2fb282bd057290d516e43a908aa8170f1c1e48018a80b4dc437553e7977e3a2c9578bcf1f1e55f462146879d164abc5e4868717c54f4643c9345080610040e093b9859601d29d8c7590ada1ffa9bfc3b515414c8e6688d0c9a6f28ac5128d5f199e206442f8bdb0d122f9a396c38b1a6e0d2c1e08d9f066206841ba82ab03b655246ee41a18e5a068400f472d81960684010415f8bca4c8a006ca131aca28544d0858b02be477c006872ca60722b472e81ed0e2d4a1e28d8458a42b37143db9214a50310e44059297110e07ac0f681e52212229c4568503009a129a908cb39010a2e045a98cdb29ad461e40a8d2d04793ede19f82d523b532fe3db8cbe9da70b5419f83851f6e34c22cfc70b0b3d3a262b087e29b7b21a401349c986a62722042d187242236f45b880850eb62dbc3a98b7908723a345bf8e89101616146098ed2a42336f45b88085230e1d6c5b7875316f23a345bf8e8916fa3cac9435187810a461c59c904706b654245b9882d16de18245bb8b6d1d1a2dfc2af8dbd16e23a249608b832422297c5bc918f842a26fa8c3d18717060b947468f84a30f2db48c38b791d1a2dfc1ae8dbd16e23a240429143068e2dbc9088b72a30f3a345bf8dbd16e23a240428b6d1ba2450c1ae8b7716de0d1c2af8b731e4b08544df8a5e9d1b2db47468f2501093a36305808516de18242fb8b731d1a2de45b690f790ea579a746cb7702162e0c04287571b7a2dc421c92c5132228ac7468c8d86ba3232746c10b17063a240428963142d31de2fd8c769a4717ec6914d878c06361a6dece89010a180c6de83552606291c6808b7f16de2db46408ce516ee2e0c8c394ed231d36f60428dbd22862db26decb6f010a2c747468b3916a60cf466d86031d1229745728aa516da41cc1ae8c3710ea21ac6808b7716fe2e0c5bc93cb162e157c7b9918f1b7a1ecc3da8a2b144a0e0c1c28f27124e333c89591db2a313a360428e8d219354240cd4e8d810a07161a78a470c06421c0778de11d1a2b5c0988287096e3adc082807507ea071443494429d133a245b890c9186e2db2864d29516ee18d46db4f8590661f62769d37f17053a2694a863b1b6d352e43b8026911f1a746a5485188fe3e12042c88f10a21d845b68dd1010909264398248874f17dc1d3485196da223c4288b7f0eba37444478085810a2dda428cb7b16de21445b9846b1d122dc40798b751f862dec4288b731d1203cc5ba8caf14725772428cb6f10a24a845bb485196f63a245b880f310a22dd263ac75d18e93a265b6888f010a30dc5bb424b849616e26dbcdb716e9223e22d888f07562db222dc45b16f5387634486310b0a577451c899112f6168222dc45b2529223e0798b7116f6223c5b64d958c164322343c6871885223e5ba8b7906ba36545b7888f16e617dc6728b8308b621d44154d9586ba53943059280911f1a5437c8c431da618ec3d690f7170502161ae808506431d74646408596f62dfc1908b7101e62dd4318835d0f5a1a2484c885b16de28e451b8e1d132234ac4d0886b010a2e0a190cb7f06ba2dec52e8ae50c0628d458e8b6f15ae3a243d6855f289e223c5c18b3927622dd43448635140e216c6ca8eb50efa1dfc51c81af02c230c44938e9911ca2d4c66d81b1067a0c829d8c83902a13a2635d8e88a6ff20d45ba510783ca441c115535783860d4420353019d064c02995cccf1ec14c8e24385daa52b4a1c5be52918ef607a48ad528790662e0a940cce508b62e0a042ca5d0b0a18c42d1884902ca1684422850715ca09e4456897711b2185c20785850c32185c2978141010a134a932c6ab020e358a904c21f00890ff640c8a151a5619341fe93f6a39f1c0c20c8c32a31f2c5c42251878d0a1a2c8798b72a2ff062c0d851578d22062c36049ed99b227b4931514b85b6035417d51079016203c88b50f782162dfa218d1930e221c3c0f28430a17f3b5cadf50b3888e54a280ec47f0bda570a803d2e515f53e0e0fd845110f91b36940866d01da47643d193632a3e038a2bdc5fd0b6e4764071453d8af614f435485da89e311847c1410d8bca12148ec90a30bb619ac27840c78bca031c35486ab003204342d985b708aa039c064933100ea093c1ba410d8cd647ec36586cd2771031e2f285db0bba121c06580c7021a16dc00c866b23f6093c99883749eb32fa42af8c04874f2a541d34f2d8b2e55c2697c1c91e591f364068d2e82a7350c3e640e990260142048c0e90121052e0a58090828b0514048414d829a0242087c10f0121037e06f809081c7038c04840e181c20242064c0c9012100860108152803f007c0a94113803e044a551cb270c762c8a4c7cdb517151f6e23d85f50bc118e62c28639086a3baa3c8cf590f223b5c3c487db15461794ade898e95473d643ed87890f2202346028bfb1dae1dd48038be9180e2a8c55f8453175a38067008e3695472fa42f39577175a2a8c50d50078f121e4413147db8f2202346038bfb0f121e4413188391dae2efc6028bdd162a2b5454681550eea20547558a1b14261a6c34c89ff199e1f6c3ee8cab182a401c61882bf1669401e2c2863909fe3baa7f0cf5300313d663c8883917ba023460387891eb13416076866f1a093d665e78c051eb2))) (q (q (ReplayFast.packedGroup 6 0x26c420805d00862d943ba88171426333c61183cd17920ce47dd83bd1f6e2f8c42f8b4b10f25264342869b0aea4fc45eb934509de101441e86e90dc6070488e433990822b3c02e8817142a34ac6af828f0eb22e9c676833917c6119c61d8f1d23fa1a24473493d959227d2233c817143a27145098ccf143637fc6af807b01021a3c63994dd2b750ce64208acf00ba205c50a8d77051e010c5b28ced0eea52642ba8467067230ea233cacf0eea52642ba884100ba205c5098ccf00862d946ab8467076a1a64473cc2717ad0f364208acf00ba205c5098ccf051e1d645d3804316ca33b43ba88e71ec252642ba83cd18761a74233cacf10f2205c5098ccf05923f8c5be81c328550f3656788e7102e28546bb83399da62d2c1ab93d080872b3c3ba8841127a010c19c8bc91726017467f8bff1036239c1e68a1303061a7c6678d6510be0a7c0c9858b0b9e2f5c230810120de00621e6cf87108224f419c8b9300ba2cbc5e4831319da206c4738a151436284c6bb8d3f199e35941e68b4b24a24a4c2338c3b070a3c0c698868522d6254442f44679026119c34e8d57243201441df88d5129d0f3649e83391082017440d8a131792239c7c38ced079a30ec5c9834b0eea2b3c49e83391082017440d8a131aca333c50a8cd91792239c43c8f530386415c9cb867d003247cc34286a510be2f5c966c3b3018a392a8f9c1c3159e21e47d786f30bfa18bc5dc91851a613e1e4208775159e24f40218339172601745e4828f19fe2ffc40d88e71426333c50786850d2a2f5c7a9801920ae04042b7854301560f9a781cacf10f20e148c38d31177218bc9524cff97262b3c3ab9504879b359423383cd1e0533b63c08bec879b36cc63e8bb8867333b41e694eb1eb6042419c4ced879a4dbc5c947458d521aac00c43cd972604241e646cf941e30ea1e6c043159e1dd442085e30bbe0f345f186cf0766502c29f86ad17ae01743a28bff0eae21d43ff4745a646206a367c35106650f3635586a90d9e526400c4043959e1f14a0d8bc90222010c5f186ab0bc62b3c1e68bff0f8a506c5e4811119d9010e4208acf079a2ffc3e2941b179204443d5805d10363e1c5eb8a1319fe333c3a28042879b2b3c3e2941b179204449668b4b23e62f8c9f783cca8372b3ca0d87572a0a2e4aa0dcacf0f8a1eac5ff88151426333c42e8afb17ae20f45be83b3165e0144a918b4a9e073ed45eb493d959e2e9c78184498f8624f21e6c085079a11241994f039e062e9a9b8d3ef17c5334640c8cd115f53c0e781941b26e20ccaa0dd40b17254dc61a88b929ecb28246984ced908201743d5874506720ecc6764f0397264dc423c847d08c203d48918bc91082017456787590eea3c0c5ff8f6520ae15dc43c81bb03521ffc37988090f560b2c310803917ad3d9607a8bc9184a3d92781d40b10ea0d4c781920906614dc60828acf0f8a3fda939c78115922c24540927316f94c1e2f28bb91faf18ec2c28eeb08722fb23e9c8011fae1f4a966c34f019945fe07990b5227f20f4881c269010943ae16591faa0cf0d5c9a280eb2206100a82bc8790f8a4b34781c7c500320b244004e31890a121cad84d8190820174473cc2517c620645098a1d1abe333c4e294bd1e3a43ac47391631c61239e61288190a1228744e294bd1426333c3258e311b022a045f68783112e239c8bf4e319032284c667885b141e217c6af8acf0faa30ec0c98f6317da1e0c540941a98772fb43c1945e820321e42b7913f0d4a1fdc26d810087cf21e450f87f7020301d4310947e80bb50f43ba833b17262cbc833805d17fe0d045b28f031ea61f141f386eb1a1230ac1988bc901ea006410f86bd09061d1c40a8a131aca392c5eb80ab02010f9ea1e8f0318022cbc02e8bff06822d945c990671ea61f1419d877507664dc41f393b115ae15a470f8bb918763d2c05f881517ae2c1c50985851dd6333c6868c1a98771dd4a1e8b9320ce3c0c6008b2f00ba2ffc1a08b651ea61f149b883e70ad24ec41d9833b179220545098ccf2592217c6cd8bd70d0a30ec0e18be28ad34d141ed85689877387c7188c3b059615bc3108fda87cf2e4c6008b2f00ba2ffc1a08b6520ce3c0c9b883b3287a3d4c3e2833b0eea21e41ee83e907ce387c82b8c3b0eb254ca61dcbb91792160c56b860d026a033c61d8c1b002d415e833833b165e01745ff834116ca2e4c1ee8e1f17720fa478193711ea638cc0848f4b043e2f5c2c28e1526ce2b5c09580cf01c2005c2148ff49e07419c597805d17fe0d045b28b93067650f43ba90570dd638cc01b81d71e0638cc375803703ae5014084930707b60c22983cfd727f21f6c3b5505798022f2402e8bff102a285450d8a1319b2278c6678d65260e2ee470895450b0636cc14f9463230a415aa31cbb92a8a2f247088d2b1092193c82b5307980201745ff833b20ce2cbc1a08b651bc2387c0ef837701de3cf440a8a151a56212431785bb17da10a494b50579c2e2fb2746c6071fe5385e3c18b09239e2fd214fc69f260d01768338c0117260ceca1e94e510ea03348828ba71e7a01745b2819b177203cc5eb863b255e03340798f3f1c2e0b74746838b1b76523c5608b01178a2fac66c829e9c2f3cfc70b89810872260c82b405d90ea0334923908700ba1cb441f5067965e2e4c19d943d16960d0c5ff88752116) (ReplayFast.packedGroup 6 0x13be1a68e1e899715240cf920c88d32e4c0a3c25f17fe051c1d58ace85a717a4791414785a62e9c0a38bec85a7097c5ff94e5159d051e12f8bff1772010c0798bd70c76051c567887505a6310c8ae4147959e097c5ff8875008611a45dc80f317ae1a2431d8be317da363c0a38ba688d32b3c12f83ab17fd119e16a81eb0bae0bc212fc4cb08d214dc169846704be2f8c5d388151426333c50d89e3142a34ac66c8ced17da10643488c3b0c963f048fe884916962df40b285af1e262ee2234c4cb00863cf4169846704be2f8c5d388151436278c2948a13199e28546958ced0e6e1cd42348bed08321a4442e8783187649cc5848fc123fa19744a88b4b11d640342d792db1771132e1698467174e205450d89e300863cf465f82d304be2f8c40a8d5f1e3a2fb40218f3d1436278c2948a13199e28545408e1705a6119c12f8be3174e20545098ccf10be3eec1d9819316ca3d8c1a891aa88cf205416980431e7a285450d8a13143a357c4f18ccf138a14a42338bec862f0c5c4d2446784be2f8c16993151a56124c5408ced159e1f543c18b090836062c8e7864b02c2212220dc419262a106c34891cf1172192c4c291d288373c748e086c4867319047df42d380862fd215ac62f1a61097e567887903860b4c5dc8339258e097c95282cb0c5e010c4098acf0eea210402e876b1a6220043e98377056a101219cc775159e010c43c81c30d0a0b4c5dc85fd1026210402e8d730f560ce437b83cd8fee47ea19cc5fd10f215d42bb856f0ed62b5c40082cb059201d400c81a9158d0b4e169868510820ce45eb83cd1426132a1e6c5850c7633b44208ccf12ae216c42f8a0f1282185c0c785311876017420d43398d0a2b3c43c881300861dd403686a70d4a0064164881510023a1450942d383862b3c43c881300861dd496388151426333c169806d067201cc16587d3100250ac3d582b516fa4d5c056433985a6010c40a8a131aca333c50d89e3142a2a0456786210de61bc42ba85f100ea2f24aa28bed02aa160c6d9829f1c2d0b4e5d38fd717ad097e8fd92a4828f2fd421c94e506ba161456b91b7019e169c4c98c490d0e3562080cf4717d9010e0218bff159e1754567804317fe422c040c35d1725010e5c9808117c621040a387ab00862d942658a13079a333c5eb8c1f184d0206420804316ca02040808147099606ec56788790f56060c6768775142a284c66c8d2b199e307c42d885d16fa1a141dd825f0de6202431782cb109247ec3108bb917ae498c34c81651875097e0dd88790fde15d48c141478202060c04b80811082010c5b2872b159e1f543ba833917c621e43ff8801165e01742ba82cb00ea2b2458488171436284c69f8ccf18460b4c4fa83b3076a2df4998814706ea097c0ed87488673119c5eb86bb0671119e420804316ca132c1e6c6890c6a284c50e8d5f199e271478e916309e504060408043159e1dd43e2905708ce2df41e6801909de2f240808d8116962e9c2b693b12642200c1fc8dc71bb913be1e68019159e020464343cd959e1f143ba808120ae2f8c42083cd17ae0b2440185511d9a27046af84cb80ba2062233c04316ca1dd4567808120ae2f8c1e68bd70d1248f4420805c879b1dd4567808120ae0ce641e884100862d945be82dd076a2f8c395805d1036284c6678c23225a119a080cb65067e2f8c6768c251bc620645098a1d1abe333c611932b138a3c745078a1120b62fb43c1920e810321040218b650e562b3c3ea8775165e017419c8817142a286c5098d2b1a7e333c611808101560b4c1e6868516122fb426587c50032148c2778101127a2f8c41e927289972c24420804316ca2b3c597805d102e286c69f8a13199e308c04082d30e561f540c1893d076a309a1e6c0811082010c5b2805d102e284c6678fe3184d02061e68339099600640c1884117ae2b3c02e8759174e205c5098ccf143637fc50a89a11aee204c0218b650e5633b43ea8a0f1ae63f8c5be841b187601ec0408d7d0a6a2a045f68783207e22c45dc85af16964f5416a82971086394c6c9441b80a61904698815b0c36186420d853109a62b248cb43cd8672132c00c818310822f5c1e68acf165e017440b8a131846333c50d8d3f142a35dc0218b6519da1a2434c8be310f206ec1698c3b1da619045a58d3106ee150e1ab840285a744b416e82d316f9132e5eb84cb17c61a242658be31082017440b85231426333c6af804316ca3c74279cced1f761b3a265cacf0a4621045eb805d0eb22e9c40b8a13199e28544d0804316ca33b443c84f3141e217c1de8c3b0c8234c40ad861b0c32132c2c590d9179113ce567856f17ae1a1434a8bc927e243642798511260e1bb21f3c439146104062b781010a860f9a1e6cacf165e210402e8339102e284c66783cd078a1f1400c83b310be13bc6118a1b1a7e010c5b2872b0faa2c24169893c89df010c5b28acf0eea3d8434d8fbb17922f5c5f1848702010b4e5f6912d0526203c16a81df0e1a2d2c1c583570b5e0c441698bb8879b0ecc5678b2f1082017419c88171426308c667804316ca1cac3ea8b7d15922c241e6900b041627d21e6c18307ad0ce64208acf00ba010c5b2872b19da1f54147833907660f0c40b8a13199e308c6ab8b7d05ba476c1e644679aae217c6768acf0faa1a441e6cc3b00a624f219ccacf0592)) (q (ReplayFast.packedGroup 6 0x542445f9137091927563c089d526a522fe45f8b049cd707243bb93a110892c1689b8f870eb603cc6ca8825154e55f42588e6b01f603cc1728b0516022f4c5f58b2b158229e4b1687ad1d6a216c1bb8a39146e28eca3a89911cde34ac4d089ff019e47248df86190c2e2adc2d39595081e41f2582c0f303921ddcb178bd514fa2c145628c13908a4adc51289570c321ddc4228a25199e28ac4c8885b10be283c3d9818f182a25e460984f90866134a609cc130b4e02d48c94e6b951a2cd45f98c0517ba2fec8948dc90b0a1be451c8a3714763c9c4c88e6f12b225ec4d089ff2a5a3fbc8e485a70c32185c89881e9082a14b405b8e6a89632a9ca3d84b10d12566c0e48bd49f0f0d647c6451995f62f22258cbd90d122f92072c76106b24bdc072808d0e461c840fd8451088e4d1482d807481cb1d841ac92f71a0203948ff84790956422cab740e58ec20d648d681fb273e3404072956f1f0e12c428c87c7213503963b0835925ee1144223934500ea03944d651379dda383a86cc83b2205408e39e8f08a0171a545e44fcd9f9a2eba707c25b201620ec61243f1947a271451c8caf132239146a1844107e230f470790229a2b1d8468a50c19072403a858c0ef0b25132e6fb8e99099643c2845c7931dae4d1482dc0e528e90a9615283fea09b06ec8c1503f9076021281cc87704d11f4e3e987e0a01b026c04b86b8a0173bb45c94fd799263bb44404fbf8b4210a47384f9b885211847634f8786a6492c9ca8479281630ac198833324120062763cec721793e165ce8bcf175e3cac5e2481186aa2042789c35d068d322e4c68d651c9502065fe8c8b1e262ee404088109e27322c7898bc91f0a02044164f138b2e3c4c600901919161eac2fb8f9b174e2e4c6e8835d17c652346808e5517d93e162cb8f131802322c3058609174e2f8ca46855f1caa297c8c78bec9ed30afc3bf8e349e273c4c5c94f2988c23ed2789cc8b06ba4b02645cc8b00ca1b7c5c94c8b97723c4c5a58b9320321d6c5d38065106a2f5c3a98bed10d6341c645915c9e2701941728eff906e1f62645cbe3209a322a33dc6312bbd02ae071812c80cb01945f1928b1725019603290190ea62fb46008eff174e1e9405586bb0cf618bc8e293ec8cf72ff472a8bb9257e20f43ec4065a0321d4ca1e8eff172630045eb867b17c63fb4826884500ca28ba33dcbfd17da2cbc5d38c371a0e2ee45a5863b0cf53c0e31a88450d1253b24edc5fb218512de1ad8603096e276a77fc75b203135bea5389e1102e35bc5094e859436284c4f18ccf183e563255dc753157539c63a987209c4b033c7124e478bd217bc72393ec9cb7502c61580189c8f17bc2f48839160d38961bb89ac9c2f10cc389431b86a20c6c5e58df721e61524a0590d48637385c5ec80fb18060d441898b3115ae0c6c5f28815038617f463e8a13026604d41968b4d1aca03d406783c104f60d0c2e58377101e330a70bc0fb18060d44189858b15ae0c6c5f28815038617f47238a129b3b0e7c6c7c2a706112abe1ab8aae8b270c340fd85930615310606d800b18813606aee8e711b4131ce3d986991ae50e9687487250e42075c3f28efe861f3ca41d28f2903f631cc1874d6d889a1c9a639cf2903f619dc3d185b10e4d0f9631a83e48dcb01cc3d08c3884ff38542fa827e879f38542fa847f04ff40a43aa81070bb615349bd4131ab7241da049c5ef187633a41ad904701264ad492080ef0dca1b2c3359311253e3272049cc3b208e17bc674835b254204c438295f127d62b5c6f68093172631cc13f81f903f61c74a3e807509c2109c23091551ed228e47378b910e76475c5aa427fa54230ec2f78ce910d204c4af893eb01e62b5c6f680931ebe2e645c9808d079e0ddc1d681fb226e09fc9db87730f56263c987409386b604246a08e3307a6024a0b8c17117ad04c661d85ef19d221a4098883b180230ec098835b254203ec6ac8f79107a35b431d92f09adb1ddc41e884514563c9c4c88b85216210e48ad8e250b4d356641d8bec99ff18ec6094131826230ec3b49046826330ec56b8a950bde33a4434808506b64a8407d8b8f170a2c7c5aa8b99170e1ddc21c8d591e4e26444938cff0e1e42bc40581309ab32e6451588450012263a67fcb8708723c9c4c8892722b61c3c116880b1df604c607a8d6d0262263c72d4ced906e3e1261dcc3b10ee309a639cd9d0bb930ee8828c279bda30967d3808495cf19044584acf80ea47ec37685150b652aae5b2883316d508767498aab0136025c10e95132a7a10848744aaba1823a4a518cb39129f20ec5a548e7968e2d343bb88e71bb6253c9508268929f2d34473894f168e1ddc42383811556376c9168ed115ba2a7452a8b4f04d228c45678851168624fc8919016959f2c6456b8b3d159e02fc80b4acf8b2e1aec3bb8add153a295450a8a1b127e274c4ff8dff168648d49f285050ab6118438b87e304721282518cb4d168e1ddc59f8f092439253e2f8826891cf28ac6af88e7102a2d3c2f7826891cf28ac6af8ed111ce2d3c80b924904d224f608480bf1c2a2b5a473cd2b06c2239c66d8b37076a09a459d887710560cec8b848e784d2230459d47ef810a09a4042859d1f4d1f4e75f8afa8e6b2d94301947717251b3e31d89ec8d0f038435e81308bab1aa481c456d8d562b9a279c63517c5) (q (ReplayFast.packedGroup 6 0x29405080a71036286c4ff8d3f1bfe45f425381df085224143934c418e861d4c588833b06822ba4570871b1ea62b9c3a0821f04422a6c00c830d061607ec1c5934509bb097426e877295cf1d3c9b6833495371d0410f822101c20064273877310760e8c14a807328251d0e3a184610eaa2bb43a88753162220e454d8af906760d041a18ae115ba0cd4719833101ea583c57a4a9b961a2c4405280a1014e206c50d89ff1a7e37fc3f1917d09421dd489e493599560b02499c14324e9242e93e86c08dc706ec37187c1287123b61ab907891bb01d48fd8d608e5f17b442846138f4e1e6ca7144918cde316a1b8d3690bbd050e0a1857d01722e5a136cf5b0e91073632c92a4839717f42f8872e818715bc7d740b9839a050c05c802d0dba24ec695837d2626212413b850904da0dc46c881cb244a34ac989837d1092142405c8277005a1b74458857d15a20b5c4768a9b018626921b8c0b9005a34ac989837d1092142413b86dd028609b444b8935119e15f46bb82d7076a0144476834905f226942cd945c84db15f40e68c03127635dc1be884105ae0b941b081550c9605748b58be706da0cec43c81c307663ce20a1cd771a560df41728849028645ac1b88128828709b402d40c3817234ac989827706fa212428486dd005a22d4487889711be24ec16b88930186050c041818f256d09b6172837102520b5c36e80b9005a34ac1be88492626142447689a504ee22d448786bb127635dc17c859b246a09b4309800711250dc605c8d2b262609dc1be88490a1200b40e686dd1aee52741a1916b190909b605c8d2b262609dc1be88490a1200b436e8a9b15cd036e095812f0c0e2b5a05ccd7705ae0df417e802b039a1b746959313109214240b380b90e0a32146bb82d706fa0bf4695884902ce4c4c79a857d127609b492c8371031e02d406d863b02862374499890b076a1242485cd7706fa3cd4465c2e51215036e6bb837d1e6a0b9448580da919321e49ab40db9aee0b5c1be82fd127634ac989826d06e202d492c884902ce3cd42be83b501b6232c498849180a20d2205ccd7705ae0df417e8d2b1092059c01584910b3602e406d8d2b06fa212498985090dba24ec16b88c9119e236444b826d24b20dc41dc86130285124616b8d7706fa0bf479a857d05ca12445f8890b868604a2248cd2b06fa21240b393130a1200ac36e893b05ae0a441158897116a237c467890f1882224c31d8e96863707341be8d771e6a15f4601833f16ce2e5416b82fd1a56212431780cf06360df469581cd256a0734772431b8b6e18042f585fd05334f5c18d41cd8dba24ec6bb8d2b06fa0b5c98988491f0214244858597092219040e682fd0056225c45a88cf121e31020e6c491127634ac1be87d51f02212498985090dba190401688b5121e0a6430988ef05ae269406881cc92174a84248cd2b0faa4c4c3bb8f8106fa212449d849101a24c1c0ae94310532072c90b890aa60f00b469593130eee0df442485091f021b7449d82d7112e22d447688df11de243c4d281f10532030c0e594d09d2f34ac11e837d10924c4c49d82d70b3603544d28143031e3a5a248cd2b06fa212498985091f021b7449d8d7705ae0bf40158167112e22d446f88cf121e31042cd80d5134a3a5c1db83b90922552a74bcd9127f63a5c24852a19a560df43ea8849262614247c086dd127635dc16b926d0c8229a45588897116a22c4467890f01a22a6c62082fc953734ac1be88490c824c4c28486dd12760b5c54d92a0a56f487c6c852b597b249b45dd429986fa0b5c1b694310532487a950c8ed134949ce37c8bc4a49717c457f4c1795a22a2460b4a9b8c26394c0e5943091db09dc47681cc948b5404522457da38615f402d924b153646e45c74a9b80b615f492588730bf635dc58f8a9b067a42145aa524b80b615f44399072a37317ec63a50b7a16e3f8a74bc0830285263e7728bd88aff46e45ea457d931e34ac2bf837d108215f2637c7571ba115fe637898f01e634ac2bf93bd06ba21dc414875701f515fe6378877131e03cc1ae92f305ca37443ab857e98df00244c7cd2b108231bc4c78e9698df34ac94588412afa3a5a36ecae918de2bc436e8b110756470a36ecd7700ae014c03c807b00aa01dc36e93f5293a2b62906c777198945d641c84688dbb45d46378af10dba10a42298817143637fc445517586862b62637cd2b1d2e165c6bb86450c762bf457c8c6f162203cc8ba80cf0c1248345808c75238548363048d7715b22a6c19d833d15d22b848db93fd139145d62cb80f300f601e403b805700a601541be82d705f20bf419d86091a024fd40f58ad898df31bc56c41cd8e120732637cd2b0c764c4c409807900ee014c49d8d7706fa0b5c1a1805105f236449fd80d50b36050c4d288df18de1242208c41122e948263208d30a3e70b2443c81c320f2101c00283dea3af01cc0378680a3a730c427e85071ede169a01bce33006e43528e2c5b10b56164a8e0c75100d93c861768f20a357081c1914aaf8c022aba264c5f50982132423f806ca32f4d6ca3e5171881e134a662c815198a1f8a8aec75500d9412e42b904b01e21e8a8aac4710a5a14cc30b51318dfa422e17088e0905f30ac417833282f70a1c0bd8074899b1bec09f907d2326133460a505b81024dd27c6d59f29593e1e41c8080960b) (ReplayFast.packedGroup 6 0x39443080a5014209141078ae122fa132e0ef92de85a70e7ca0841cf814a028417284cb142a286c5098a1d1a7e37fc6b289c5048a45f492882d303be2b842be886d00b6073a2bec57d15fa20d457c8689297915f603b807900aa01ec029805701ca218441a883715f22b9433e8af50f2e03942f881090afa459c445467d8b163ed439890548afb1e5c2bb875f1bf243943d894c48997086c8fc431b95ae180c25b819b10d6361210dc21b162a20cc33e421b80ee01e402a807b00a6015c07288611082086c586831b15ba132c58281c9138e2c02265c4cb15ea086c586807700f2015403d805300ae03944308aed0afa3b9c57e457d80ee01e402a807b00a6015c430846b014a028405387ad00b21f4c4fe8af912de03cc3f484290941132e18d8add0996436c57444cb899623fc2be896f04362c3403b807900aa01ec029805701ca218405080a715fa1eb40e48059160227e45018e7b199e2714576885b1d9a12943428af908c23274079457d86362b7403b807900aa01ec029805701ca218405280a106760d3c122820f15c1132e10d8b0d00ee01e402a807b00a6015c0728861014a029c265431b84362c3403b807900aa01ec029805701ca218405280a70636132e4fe86b286370c6c56b8aed043601dc03c805500f6014c02b80e510c223fc4b782d315c215f426580f327a643c40498e99181a152486f44cb80ee01e402a807b00a6015c0728861063625bc57693d311fe0b4c570831b0afa2b5c265457d92de03942fb94968637182c10d8b0d0afa2c043b0831b03be1d0c4fe88ff05a62b84514835315d11d0e58680a5014e3aa43f1431b84362c342be8b010ec20294053874311fa23fc18d89fd15ca1f8441d80808e8740f48be457d80ee01e402a807b00a6015c0728861014a029c0f587771aa235143f1421b95d221d407294e504364414a4b421b80ee01e402a807b00a6015c574821b15ba25b44ba814311462b941698ae106a61ca41e0833127ea08142be42d380ee01e402a807b00a6015c0728861014a028419e954e84372ba4a728f1900ee01e402a807b00a6015c072886127ea1be410d8ae1041e2ba443a8aed0e860b4c6bc421b95d221d4420807700f2015403d805300ae03944308cb30e5251dc3b193f515da1be43a583c105a62bd49e9874308d625ac1028d6518f23ed407a8af90b9e1a1410d42d386b2210486d82d31c8e2bf457880f3247e2be43b8c58519351d2e03b807900aa01ec029805701ca218439493f50df221d4659876315da32c410286eb0e872bd49e9846b18e225aa072c07b00f201dc02b805300aa0394a2f467d80aa01ec02b807900a601dca2f420186760c2408dc39f15d103964198b150236080457480e51622028405388151436284c4ff8dff1aca19f423084a515da11fc57a8fb51ac119f688f87471b222c32292c35703863ada072c0a5014e0d644b1939f105a2c3429289c1138625bc4ff87e30eea1ddc58080e51ce210a4445452595fa52f491f868b1c8e2bd2100c2010cfa2b72100c2010a4a44e458046dd90760e8a292cadd10662c5429282050afa23f436e89028afb07ac05280a10481149608d8c2c84032b7408d807b00f201dc02b805300aa077c511874327ea080410181d700e60a242928b0d0f7a571c3a5452590662c5408d80a5014e1ddc2928b110e921eac3ef89fb0afa240a09cc78902723d223a1cadd14461d0c0ef811b0a4a2c4473890e70ee21d223a1c71f023604e433ec83b23862b92292c3430a4904e63de88390ee6143c09c911e8a4b205c65c917c823720cc02a805700ee01e403d80530e864fd40528b1502362bf42928b110eae1d6c5868aed0eee38d44fd8d2b003a3582292cb1509672bf440a8a1d138a48fc31a8d6082372c5408d833b00aa015c03b807900f6014c3a193f50142029c4828b1106820d0c5748ae115ba4ae425986070bfa20545768af1143610e495344b39ea6070c29287750eee2c343ac88790cfa4e5c56b8faf003212cc54d93ce8a4b3d4c05280a712e628ac516896f13fe1f8c58687590a4a3bd456b8a9b096525ce423884506ee13bc578863b1ac1241602a805700ee01e403d80530e864fd408d833b014a029c3ab875b161a1ddc3f189fd12de2414569882a920b2bb42fd941c920720ec572411b98822c443ab8b0d00aa015c03b807900f6014c3a193f50236494447f89fd194624120e7c83715c9046e6208b110eae2c3402a805700ee01e403d80530e864fd405280a1014e046c102824511fe27f441981cf1629046e6208b110eb62bb43ab8b0d0142029c08d890311fe25cc4fe84a508c22a2a6c8c7ab00b1046e6208b1100aa015c03b807900f6014c3a193f5023645f2651c0a5014e073a08dc75b03be046c186835915d1046e57681df0236328c445843903362bc2651c0cf12da33640778af10872364208dce39069e31e41868ae902360fbc6514c4180aa015c03b807900f6014c3a193f5014a028440b8a1b1a7e37fc928824522fa08140ef8525161a3a5c6204ee582224db2292c0a1014e1ef43ac85250e9d3a5e05280a715d20e7c9068b149b2316942c28d6190722be2620c30906ae2ba2482c83316291d0e3a18751161a1d4c58880a50142241456e83431036286c4ff8d3f048a0814545ca8b00b124163a9875515da1d446208b0d1622))))) (q (q (q (ReplayFast.packedGroup 6 0x2a8454e82d515320cf40f589228553222c3a5800f158a2aa48a18aad15aa023456087770faa208c55e8f03157241944b789fd1f0e38da046c08d06ba2aa2046c00f158a1d4c1a3400f801e2ad444f87250e5600fc02085290df22b24560808d13861cec3d587ad159a1d7467c882705523c6468a8d1b0e421c8c9db8a230ee514a629489c3801e2ad444f872513863a2c54e49c393ce24b44e18aa114220cf454c49c3913e1c94007914d1569227e44f8ad09307124c40a8cbb20c925ce50d8814913f227c550896312e525d65508a1b102e258e1a08a98913f003c55a896313062af44ba83b321aa2a6419d889e93071aa493b4975902a284c5648ccf1a1a20e455c4973913e2a624b1ca99001e2ad444f833b21aa502c55448a38d56528a44fc725007e00ec020881b143634fc6ff89e3048a228c6d2873b05722b345648ac10f561e2440088050ebe2ab42a884a48fd30d0493b8aa08e4b1c944b18a1b13c6228a392c7e915a200fc020872519962b02392c7e915a22b3444f8a9d007e00ec54c897313862ab439281df03f625d44c1844708a201d4704833b1a0525d644f8a9d13862ab45548e9126891c964e18aad1552227c54e89750e4925ce02987050fd22b445548acd10de2b5443c8abd14821d7c8e08aad15721a2431a8815142a28746af8d2b138a3c74422884921ba09e46424725913e2a7455489c3155a1c94228941306122a8419d897293871fa4568803b0082205450d8dff094610a44c1cf49159125d69a287991f9525ce3f48ad1007e00f440b8a1b1426278c611930b0a51179e2f38d5c92c71fa4482c81515a1227e3f48ad1113e240e1a18a98914700fc0208fb0913f2aa44818acd10de2b5444f8a150172228c55249038fd22b4401f80410f5a3b5440b48ff90762a9244fd2270fd31d2c3f48ac10392227a3f4c7e9007e0104554887510ee40e45668abd010a1eb439d89e31476216c344883d1571228e41d8ac88fd31fa444fcad5111721ac55447e98fd2227c317800f156a1cac31a864515722ac4892888a8fd31fa444fcabd104721dc55447e9801e2ad439587e9157203cc2f4888b224a208ca8d931d2a4e0542445c00f156a222c68f47e98d121fa4445c35915511fa60078ab51cf62ab484c874b959a21d455445d182b64932007c7d31572162c007872b007e00ec01e8a4100821d2c568910115aa1a542e8899b133e34ac4d08dff13c6369439d8ac10f562b24046872108521eb456687df157a21cc3ff85510aee128455647df80a618d47c888490c2e186413c84fd02b632123a5c74b0fa720e456447a18c06393c554400f8e5600fc01e80410f422b443ef8ac10df236944ef89e513a6260c3d88ab10fa62ae400787e9157a21b634585ce8fa7010401f87df158236944f28983007a1f4a3efc7a115a200fc020875d0ec22b343ef8abd20ca25ac6358d650e72202c8c047df8f422b443ae8acd007e00f402087ad0e7627944c187b11562568455c87d38b161a542e847b18b7e4aea3d0c72b102601b43a5cab90b1626648c047438eaa11fc6cb84bf0a8256ba30ec0530d321a6c40b8a151a563c2493682790c7616144d08cd9182a25e43a1805f02ca056c2d391710c391d0e02988db0b0a268466c91d28e671864398c36510bd0c660298d65229203dc6678db310be283c18c929c8d9b301c5e78bbf0436433a359cb71170649b45ba467dac022d122becc3d01ee322a259cbd902162f6a19bcb992a762e3a10dd0c5179d08064bf84d2839f39545ab411ba9fa2112072c72508423162061c01d1745029eabe8bcf1f1e2efc1ca8ec68147014c7da899b19b234ac9368f09237e46148b240a18c9a404a014c053005200ec619405380a62b6203dc66b10a501e62fe86cc80ef1eac60f4059828633ca02bc62f0a3e3b6c98740558f425812029c0a115ea086c58880a3014e014c57e868b1cfe1b12029c07700f2015403d805300ae0164a2f40a587423fca02cc21b1622016407280a115d220cc58a8815143637fca4b8607038627fc0528b0d1fe618bc43c8a151a560cec06183b31c9a100a052c07700f2015403d805300ae039443080a5014e1aca061c07700f2015403d805300ae039443080c3113e2c32061c0a104362c4457480e510f2205450d8a131bfe333ca4b885f0d0a4b1a050c21b16220164574834115c20d0c56e833b00ee01e402a807b00a6015c07288611c661baca0280370766075c1008b15102a284c667885f10ba2c2434287ad09662c342f880c280b301dc03c805500f6014c02b80e510c20294050821b1622016408d8b15102e286c69f8245041e2b841028ae906a2073c57a8e33150e2b744998ae4839f086c588805901ca205c5098ccf039e217c3428ae9143637fc2df868b0cfa2bf20e7c07700f2015403d805300ae039443080a50142086c5888817143634fc122857d0e66083c5708205142635941d98859039e2ba457a83511d5e0cda2bec0e504362c4402c8817143637fc6b986850afa16fc7e78afd15d219f643c92c7292d15f603b807900aa01ec029805701ca218410d8b11102e284c667885d076602940508a1b1a7e09141078ae1040a2bd40e7d38115d1016603b807900aa01ec029805701ca218410d8b11161a1eb46a680588237086c5888c9f039e2b7408d807700f2015403d805300ae) (ReplayFast.packedGroup 6 0x162c33585cd157a00fe694899a8077003c03e882715a1003e063803b000e1e845608ab522022b54554807d15a2003c562825f0eee444c566403b80a602e40078ac5000e031c55a8f1f0d0a1e8403e8ad122022b540468abd036a284c6678a1b1a7e28546958d5f155200fc01d8a41108a211c42f8f1d0c920ddc54c92931a063c3c54e81df235e50449bf40c7811a2af40da85ab1425023600380b9001e2b142fc9387153206d450d8d3f007e00ec12282b9011a2b04003910115aa2aa403e8ad1001e2b1412f8777159a1d643de8f76811b06d450d8d3f15324a4c54e8a151a56001c8808ad5271e02e203fd1410de9001e003807d1209001e0638aa90172039c54e808d159a001c19d90011dea2b22003c0531426308c50d8d3f142a34ac4e98aad018e039c54c808d0eea440456a807f007e00ec003803d1482090c12281df04de0b0c48988eb03e607345508323101a38bc618884502d2211a0e6c0b901ce378454e40e781ce2a620dac07d244d039e03e8ad10686206c03e8ad10686023456680c722022b5455480b9001e2b1401f803b142a286c50981431a7e308c55282452526284415c850b0f4e0f041a89331037a0ffa046caad011a2a7454c807d15a2440456a8aa9068624cc40b8aa51426308c5088725269d0236556808d157a2aa405c8ad70bfa1492063c07d15a200f402080c7156a20545098d650b9a162c3e98ab8818f01f45688aad01ce023455e80b90bca031c0e68dff12e5031e55680e7036a0cec05c807d15a2440456a808d157a031c54e862f23f6095c77c8ac084af07ec8e28726836b02e403e8ad122022b540468abd0bca031c54e8817143637fc0e6862f1d9606d456041cd817200ec0208d7f0b6506d605c95bd15524d8c086c39b2061031e0da8ac1011a2af40078ac50faa02e40e686a30d56031c08691c311fd07360468abd017217940078ac50bba176c2428107018f02e40da8ac1001e2b140468abd093e1f5455480191532470c3a58aa503be095c1e180c6836b06d454c40e781ce2b320dac1eb0e95039e5548aad01ce06d455e887900fa2b4405c803d00820fe455a8815142635942e685cf0b161a140e68ab887f32ab407381b5157a02e42f283f90d562bfa1fccaad01ce06d455e849f07f2006224fc0b9001e2b140afc6a902bd0fe60078ac5155a039c0da8abd1552415c54c87c50172179403e8ad100760104a4c85510aea0fe436485b308524a7c250906f1bfe25d21fcc0b90bca01f45688ac122022b5401f803b0082176c3f4929f102e16cc50a8a1b0c5e34ac69f8dff108a090c38684a0836b2b0403e8ad10172440456a8815142635942948ab50076010450d8dff094610a450a8d2b153206d431788450e1a1d2c9208a9c836b3b8405c40e7955a003c562803b00821d4489a87210852039c55e81b50f8a1ec41fc855121c6127c643896b156a16ae6b2852887f302e40078ac50ea21c8422691350a162aa42d887ff1006208c1fc80751c1207f20dac0e70b5602e40078ac50ea21c842269135155216c43d8886d153a06d4adf486d83be1d2c54c41b5836a05122d8c00f158a02e42858aa9268a4cc41348aa481cf003c56287510b5602e4390844d226a142c55490570b6201d43d880e726b91ec60ef81f915321d2c54e414581ce05140c0474b80fa1ec456845b1955221e405c82cb050e450495245ab8172003c56287510e4216c42d5886d226a077c3a5486d817201f4568833b0b26209e4818a9c8e971d2c54c482380fa2b440ef800f158a1d447328a9d15321ec61a1874a8f4302e455a800f158a1d549c1474b80fa2b4401f803b1a051c9605c807d15a200ec01e804102122ad440a8a1b142637fc6b284a3094a14a42e78fb50852154455e8685157217f432c86ef022a16f205cc0b9153118ce1658f068b1f3d4c27fc7c5015d0aa6732887c81732ac403e8ad12a8a01f4568800f158a02e41a0834315422a7455481091e96501471986eb1572026c243821f076622dc99b8abc817301f45688817007e00ec50a8a1b1a7e090c0ef82a9154213fc54e9293155243fc552800f158a02e48e18cd515a913fe1548aa1007600fc50d8d3f0486077c50a8d2b001e2b14554834b05a62b5427f8f4b157113fe5588ddf24d90aa601d803f143634fc1218a13184600f477d8eb9153a077c5528c5f1551023603e898315a101f61548abd00fa3594046852915690aa60078ac505522ab43ad84ff1a462aa227fc08d00fa359495d8ab080fb003c56282a9155a1d6c5548dd1157a2aa40078ac505522ab43ad807d153a0d6468b8a470e4a2ac203ec08d156a2af43458aa9001e2b141548aad0eb601043198ab1217a268c496807d258232d419d8a1080fb014c558898d011a2ad42c194610d1626f4512807d1482010456a8645258a3bdc52f88490d8213fc2c74725811a2ad43458041217a32bc51c8aa9137a21d44358acd15aa191477b8e3b0fae297a319c00f158a0aa46268aac8a5300f4020886c8553023455a8529092600f402082a9157a1a2c31942a9855230dc55445298552003c5628acd0eae1e82154c08d156a00ec0208ab105522b0421c8f7d0f610aa60078ac50ea62aa41ae945b1ba22b3455e855f001e2b143a98ab1011a2ad49608ad50c8a3c92046c00f158a0aa40468ac1007e00ec01e8a951d16)) (q (ReplayFast.packedGroup 6 0xfc0da8d3106ee40c45ac8817142a34ac4228cd91636296417292ff16ce10943be8b5b0462097e8c293288463014c0038d3107022d6440b8a151a56211413c8377142635946678a1b1a7e29645ad943f19ee36cc1fe829f019e4274618831110ba30540ef917683e72d740f9805300fa2dac01f81b51a620ddc8188b590b0a205c5098ccf142a26846958a5905ca1a1430b86190e6256520f9c00700a62d74045860700fa2dac1ab803f036a34c41bb903116b2205c50a8d2b108a070c66c8a5905ca07cc8eb82311f5e2d9c3be893f2652059493142318aee1b84af541f3800e014c0da808b0c0e070c03e8b6b007e0d5c40b8a591fe631445b385711d962d8449f8e5116a506d6045807d16d606d45ae863b04862d620dac08b0c0e070c3178ff3007e01f45b58817143627fc58d8c7d16b2193c32681b50d4610920dac00700a6181c0e18ff316ce29642498b5b03e61a7434f868518a215448488c15014b48ac618408b80fa022c317945927e5022e03e8b6b007e34c41bb8b5f06ae01f45b58b1b007e204c8188b5927e6206450a8a1d19b227140458b6704622d945ae81b5035e4c5c360877725562d848ae80a481172d7c003805316b2206450a8a590faa1b3c5ae8a13199e28744e291631a56212498b8775102654c450d89e319b2357c18580cf04be39a203ec39f007e0d5c41a8b5d11e240c40678b5926862d7c020c60700f900fe020834101162d7c01f86010bea2d645ad92ab102a149c555425f8b5250fc21485070e42014c00382790faa29642498b6116ca444c5b190250836062cac941b586ae204c830887b1b1d00fe1ab8041068206d45b588f1019e022c5af803f20622d6440a8a1519b2097c8638b5c84bf01041a081b5106a2daa0dac041068200fc8188b5906ae205450a8cd9046206d45ae42319496498a0dac04106824782052d2f704dd00fe020834101162d7c1bb9345073e0e6c5b580a5136603bc2278c8f007e4aac2de8b5d035e18bc9108cc0814b01041a0839f16d6022c1bb93f3150500fe0208341073e2dac1cd837701162d7c4d98aaf191e2d6c07a8b5d007e4af2045c1c30c0e097c04590311f124d12045c00700a6097c0208341036a21e45b3860700fa2dac1ab81c314b22d64045823116ba0fe49a2842516b6205434e869f142a286c69589ff014a31442a8909111723b1441e8c62814b18bc3108ef9014a2d82212c1c30c0e0fe49a2807d10a207344f043f98ae2196c3774231811601041a08b5904be06d443c860700fa2dac31d86990d2a1a6c5ad8231249e2782118c00700a6097c0208341036a21e45b3860700fa2dac35d8a59092607341bb93450716212427a845118c628ac5168a250e8639bc4ff8ccf12722d8cae687ad1132022460a91c9156e26244878c310ac204ec3f082311d86224a0e6c60703860d5c184830b03f607e4070887d088611dc2b884270a221bba045c04106822d640da887916ce181c03e8b6b092607cc04581cd16b9022e12f8041068206d443c8b670c0e01f45b58357102621445b189e100da1eb497b83f90c5e31442b8808a87f33ad41bb8b6504df0c2c27580e0839b2d9c52c81cc84bf01041a081b510f22d9c303807d16d62964249868504862d640f986a316ba073631d825716c207341bb93451d6a11443d6874316c507361ab8309061607ec0fc887d01c2114423b81cd084d095e02980070c7616143bb8c1283e7014c0038b5916b650fc40a8eab1426333c6b28db3141e0a7c23941b580a6001c02083410c0e01f45b58357038629640f9868504862d640da8b671fe6095c204840305960ecc310885f16ba1b3c51b42578c5e3a7a121c0ef20620e6c9ae41b5800e014c02087d503e60d041ab860700fa2dac0e18a59036a4d141c5857118c61bdc32d931916b906d60da82a72bd6100c15681ab201214fc35291d70ded07ce30381c306ae1bd49638571268a363a0e6c4e116c906d620482852bd5049e30381c310f23fcc7d78403011a507c0d586b881cf475caf5408ba68a022a063c1c306ae1bc445196070d5215c400c9345140902960fd8308811b15dc7d791f30e8901f60e1835710e202946ce4041a0f601f401d8e0d00822cac5918b1b1a5602340638ef9108a2cc42349113107a4a8c8d88b1c818f001c0298b2b011a34ac4208b2316362944249862f0c9e19343228b290386181c3978ff3164a4a8c598952f102a211c50d8a1313fe333c6b28db3053e3f4444c8c151312194c618404196562c8c5968815142a02340e48b31008202e66959175108902360298007164629445938aa31df21b3a03ec07d00762c8c1ab881306120c2c0fc81fb019e03ac070887d102a28545098cd9199e023463180c7017201b459392632c2102e622380b90e41031e223875508f2344425f8127098502367488b31088e2c6c60f87ad165e2cb43c9956e80fb00ec03e9345073e2cd41bb8813114a023205cced7165d02362288b23108e21243ba862f0c8a2a8cab78b2922ba070c2b88607143e1bbc25f86a3084901f61cf8b3506ee2c8c5958815142a34ac42388492a5e01063178645165200f60e18e8c807718040779031268a003e22785b8800f01f4568800f000e258c5504007807602e4003910115aa2aa401e8041136618040778de109de2ad41bb8287268a323c2278ab90b7a) (q (ReplayFast.packedGroup 6 0x308c05d82dd183e3f8c1da808f23b614dc005904881772dec5bc90711639023e029800712760b7460f8fe3076a42bc89691db0a6e412404480bb121e023a03bc813001a01f401f8357037a06dc0869531107a08c423b847b00320b24121812101c2205c5098ccf048a15cc264851d1072200c03b8b7c848b4d1403a81f50611090e1ab8765036e003423d80190592204ca98883d037a17d401f83570ae6090c34285dd023a1324287851b2239090e18583f5147e3eb2118d5310bea08c42b984c7023a177a118c357268a0c2c2fa81d3822a177a09bc5f50bc20454185410d801a022c03e803f06ae043409385f5107a20e42ee830d0bb654fca3e81f908fe40646b74127811600344d9807d007e1a1441e812308fe17d4091827f0bbe4a3407a90b6824733bca54410d902617d41ab8121022a3854036917b0d0a1314230847701c24bdc40b8a1b247a278c41e958c811720d41cf800d0bea26cc1ab808b10de58ac185887d0f3a15cc42b851b021a282c1ef8a7303562bfa086c5f5036e048408a84c10bba11ec35a408b821a0e7c00685f506ae204c478830902420454091809b08f61f6c6e390050a7e1534260871d0115048e086835711e204540db800d0bea1ad42ee410d801a0e7c2fa807d007e0d5c41b883306160c240868123012e2bfc9af81ab07fd048e2fa86b52a7e176c070846108fe07e440b90191d09043604d941f2b4d022e3a7876680970384185404980a621248df91ae801b0034024810d191d0126006804b00fa00fc1ab8493009220e4a468819143a27145098a151a56357c045812305ba049c1bb838b10922e0a093c819142a3364a478123800e014c40c8a131846333c50a8d2b19b2476c896812317862fa453a8db307fa21244229355274d048e02980071032284c6678c23225a476c50e89c5142a458c45c88bd182a256c46a812314da2c945e79317024e16248c680fd2355049e66c85a1221e1044283843e8247014c00388191426333c611912d23b628744e291631172256c50a8cd9181e297c2c18d431c8a1a2c2099199063210fa045cccf175e2ecc5df932b0d16003a024c835001b012c03e803f001a00ec3ea900f009221bc40c923d1426287466789c510be0ecc41b8a0b16ea2dc478a8b768093001c79f900f2afa206450a8a13143a357c4d08ccf138a217c50783bd00922f745e78bbf17d2250465493431b1a056444e404980a6001c0078bb317a229d4367400f800e283c78e8048801b012c03e803f001e0e6c8188357001a022c1408ddc801f012c807807d007e003c79f8819001a022c50a838b059e26841e182a306ea20dc09b957d107618645eb408ba01e0d5c40c8a15142634ac667808b106e003640c900f000e014c50e89c51426333c91e885f10b6283cae48b7f16ea2dcc5b883bd0f662264220897f0019022e409887b247a217c1d9840106ee0e2c359400f8c0203bc007887c809701f401f81c30c0e012c020823100e615c4091887901163144342900d059e090c1ab88191426074c667838b1be60ffa045c12310f20104118857109ea012c30381c30d7601f401f835705ca204c317866b0a36206450a8a1303a634ac4d08ccf06c2049c25f846101161b320b8c0531a86097a093c3611032284c6678a15134234ac249808b04362f3c42d81710eaa44a2045c0531e7e34c4422808b14d23f345d8932902b61862045c053000e34c40458a6d17822f2c9948fd102b618744a04123808208c42b880730096181c0e1807d007e0d5cb03866b024657ac40c838b03a5048e02082310ae2581c288851f0cd618bc30381c30dea012c01f83570246049c1bb883f1d220ae41228773064a0c340678d3104dd0ae63428a3f07e509be5e78cf7177d09163e087eb0356101a091c357008208c42b896070cd618bc01f838b0616033c41d81228463181c9a290310096070c35d807d007e124c1188ff323ae21f2118c3571032285469581d31ca205c45d78bc117962f3c9708bc482e3001c02988191426333c50d89ff142a34ac66c8f3f1ec205c46a18db304622c9c5ee8bd917a60ff49aa8fd10eee22e44c288ad0ac2486a118c0071a86333c7b08d650d2a392c18c80f517e620840974171977e2eec5da8ecb107605c20e9ca13199e28546958cd9250a029407a812f019e074ca4292c91761074e6118ccf1a8636cc0e98b7524c62e0a0e9c00700a63d8416e8fe3225a1a5410d88b91d8a2f62052cd65184642bc7258b748097181c0e1804b07f220d497f8c7d0d7601f401f84931032284c6678c23107a02947b08fd323b5029600380531032284c6678a1b13fe28546958cd903a62e0c5b98a5d163a2dc45bf8fd11b660ff444c8c15131215849aa80a483a7014c0038c23199e24ec307835705ba42bc89683b515be03d46ab9203025e22cc0448e9b01d6237c48788e100ea074c133824d03e70dac1b9815b248506d61d9885913ae0ffa025c3570d4e181c0e18f0100961a1463e807d007e20645098ccf1fc6217c0da838b10723fc20dac3b31032286c69f883d07fe2dcc58e8b71057205ac18e82448117014c40c8a1519b238441fe825e80fb014c003803f06ae2c6c03e8b6b102e284c6678d65011606d46988377206207cc13786850d4635cc42f8a0f16b650fc1189151053e2542137c05303e6022c03e8b6b06ae) (ReplayFast.packedGroup 6 0x1ace00380531ea1197602995948ca7014c4a3462180a652da30ec0531d89176602994fe8b9f014c61745b180a61e1a2d5c007271912560298007092915ce02991ae8aa7014c00388c28a7f014c0038cd28a53014c0038e2a8a4b014c00389f486df014c003836e8a1f001c029907c8a1b001c85344eb80a6001c49f44c980a634ba263c0532651131602993268987001c0298d928983014c0038c20897f001c0299026896b001c72944ad800e154a251c00700a6295a250c0071099127e00387cc8887014c32e442580a6468a20dc0531399104e0298c9687f3001c8c643f5800e44221f9c05322350fa600391928727001c029925686d7014c003909c85bf014c91a42cf800e014c90742c7800e227215cc00720050ab600390ca854b001c02990488023001c00842a3800e224213ec007111109be003888c84bf001c4424245800e014c60a4243800e014c45e422780a6001c45c41d9800e014c44c41d3800e014c4594089800e014c04441cd80a6225a0dbc0531169018e0298062836b014c458413780a630c2093c0531159048e9358b8c82431eaca4f411786b209a2086c7a72b7d039e14f8e5720d5010e0218ea0818f1dcc28895c681771d6480e408ba3f617e476e407da3f63bba03bca9f170101065c08bf917e22da437c8326807f2d645b894a11fc5003600680770bea022c02089b300fa00fc05d83770716214423f8817142a284c6958ccf18462b6c35940bb801a01dc045926501761a1435480190116003423f8357007e01dc0e18d730f561d3c7fd9389054902ee23f92048117003403b81c30bea022c35182430bb5022e1ab800d00ee0234020803f01160e2c06380bb0c5e1b2c0e6883b026d02ee03b800d06ae023404581c30bea00fc07385710dde205c5098ccf0175039e03b8041001a0d5c046808b07160d840e189b3007e39444128817142a286c5098d2b13fe278c66780bb18a21544aea80e710ba44a40868d691cd62faa086c007150a2cc45ec8bf717de409430e40e7836a21647ef8bee81771a14aea408d838617d40468ff28117003403b80410bea16fc03e803f01164d1408688171426308c08b81cd294e02ec7cf90ae818f01040e185f513660d5c07380c6822f17d436486d5018d043601f800d136601dc020808b268a0d5c40b94d30d0a31448eb827e811701dc00681c30bea00fc2b8808b0dde1a14091408b807e01f400689b300ee01040e18571011601cc40985f50b7e0d5c317851b1a620ddcaf5931f039a1d9c61f80ba811730145c191f517f501de00685f5136601f401f8493011601dc0868377268a0e2c27a81210e0a11443a180072afa205c6988a1517ba2a345df8be917062fec9a1858505ba43b44d28eeb022e1c04059901082430ddc2df8817142a34ac35983772afa205c6988a1514262f745df8bf3199e308c2c29131011d045e40b8a15142634ac611884906462cd41078bfa821b0d5c184812700e600342fa8357022e07fc228804b08ee109c28684c1021a0c2a08bc00d1366022c03b85bf00fa00fc1ab802303f207640eb81b72562074c08b846108f602ec35a83c5034a0dd208bc6850bea205c5098ccf0bbe045408b812115e5074e2fa847f0bbe4f3c08386b4836f07640fc812700e201dc00685f50b7e01f401f85dd15fe176c0d0846108fe11ec05d801907860dd209bcc01287a3a82093c137001a17d42ef81b7001a01dc09385f5020e1ad48028117256106de09b9205001904de0068077024e022c2fa807d007e0d5c409846108fe11dc23d8137036e06f403a85dd022a51f40fa8310836f204c2df835704624bdc05d85dd020e00641e1840307fe0b2443d413786ae1ad42ec81b7035604bc20183ff01d64ee443d4127824e06f403a81b700ee022c00685f5007e0d5c40988171426333c113887b026e1a1435a885f08f60ecc0e98281080104de09b847f095a471c3b34227836e01dc00685bf00fa00fc1ab87590ebe0b2c1138401048a1ad400c81370786118405d42458bea11ec09b81d305124fe2113c2cb007e003440b8a13199e01dc0db81bd0bea01f41ab87f107d21f9c11381370d0a1ad42a281d304fa1dcc7f1824516f9074e0e98310848b0dd40d085de844f1f9c3af87590b7e118423d80bb00320e4c1278227056d049e045800d0bea0d5c409812708ee11ec25a8231026604d408380eb003201d416381f507fe102415687f110f5049e045800d0bea00fc40b8a13199e176c1ab8685024304846f984030ff60ffa090c81310f63f6442f407786ae01dc0909345001a17d4121825f04de006441e85bf00fa00fc2ed812705920ffc1d988390bbe091407a881705be38a213fd34d00e909be2fa86ad0bb5097e08386af0bc1091640b8a131846333c50a808f16f9090e00685f50b7e01f401f83571026118423f847700da08c497b883d0175048603b808b102600342fa85bf00fa00fc1ab8073024221ec09395eb0716176c230847f08ee02ec118806d25ed08c6070947d025d048641e800d1a9215cc4099531001a17d42df807d007e0d5c090812f046212fc2308477232e02ea118c573102654c401f83570852147422888391e7a0c2c40b830d07e6285450981df0f56274c6678713295d04862b988132a6217d42df8e9101761184263810d822e177a05dc053000e205c50a8a13199e)))) (q (q (ReplayFast.packedGroup 6 0x172a41ac8d50485172e0f58cea8b3b4bc45ba44b382123cfc5e080f504922f6c40a8a131aca172c34292ff17150d8e5c581c306ae2f74593801517b62ec40e28a151426274c66c836316ba00345cf8ad708724f3405285f1026a033c2d485a50c9e202c2c3858909464b6a052cbb1002a2f6c5cf8439164e0d040e28a13199e285466c81c306ae29c45e08f3f27263d8400b862f000e033c34280db1fb603d42b78575014a4d149e8845d25850d8e6b28cd9002a2f6c5c581c317620c4c9cb8363173e2b5c21c80bf27262f0479f862f002e033c06d80f5020a172c00c86850ade3f6a1b1cd65199e34ac5c581c31762023448c86071fe62f0479f86850c5e36cc14f910f10be283c42483630f0d071600a881517b506ce00a8bdb17ba55f477c40159716204c49f84b317b200540e28bd103662f4c4a58bb10b3a2d0c86d83591e5e20d479f8bd5173e1be46dd459d927e2f640e28bd10b3a31bc5ea459da5e20214409893f09662f741be8b2703662f4c0e28bd111d616745ae494b902612cc5ee8bd925e202140e28bd1164e06cc5e98c7713b632045ea8b4316ba0df44754947aa12054a49fc7d525e207145e88a4d1a0e2e2a00ac1c517a22e2c43b92af002924763da8e2c802b07145e88b8b164e06cc5e98b4303d624fc5ec8015123a31240d98bd3186e3744a728bb10eae2e7c8cd8bd4802b40bc5ee893f17b24bc404282d7164e06cc5e981eb17160ddc0e28bd118da0bf419d80cf002a37ba49fd2f1010a1f548e148eb83d60b5419e82f71e8235dc3c182f0874f50e42b78575209a00620e2c6bb25e2021413481c517b2006c5d886bb0c060d6c47541c597161f544a581b317a640bc5ee81c917aa006c5d88359148e2f5c41d81b317a640bc5ee81c917aa006c5d88153838a066a023c7b30489006e5eb883300362d740d98bd30b2e1aec5938bdd2afa0e9c5e08f3f201e251c5ec893f0eee2d0c77b8ea71d6614d40238152928f0e9c5e086bb0b2e3cfc5ee957d00362d740d98bd31716011ca728f4d25890e9e1d38b8a927f2f742cb86bb2afa06cc5e98bd9160a39545cf43a797ba165c35d957d03662f4ca3c8bd9039239541d3442f907611a21d3cb9f22862f5200dc6bb0b2e10bc00d83a717b9135e7128848874f06cc5e985f7152a0d54842834717aa07245ec876310ea0e9a00dc42f0d76135c41b944f0035135e085893e885f0c4c35d8bc1201e10bc5cf902f03662f4c21c85970d7629c45ee957d18861d949b58bd5216a2d0a217c1b317a6290c5ea842f17ba07245ec87632a0a2e2a217cd95171506ce9788947171621dc5e889730d221a3c4b18bb112d60d640d98e7b173e21d45ec855f010a21acabe8bdd14e22c9c56b89750e4a089c1228a2b145a28945178979132227fc49c89c50d8e10bc7b481af024e0e040ab8f6b1d322d72217c55f0efa10bc21a84d692eb424475f928292e7258c4a38b8b10ee2f444b58359036639ec5cf886b2afa21d45ec85f71a0242645ea41b3928e2e2c4b18875117e251c5c58877201e2f0443589632afa2ec45e8887517b22f745cf81b31cee1d4c8c7496b928e2e2c43a8a4c92c7251c5c5887517ae20ec04288f123862d0a4adc2050f5641024a8c8731c1d252e9788a4c928f2e2c4a38bd90eba540a4a3c8130faa44dc839894b128e2f524a5cb9f17b60d74882882b10523cfc5e086090eba403c7568bd8928f579c5ed493f906e2932374d5830e4504e63a881388dcf1b9c37482a68e830e8c3b987411d1d24b6678960292471a14316900e920b0ed40424903821e48da47fcc3911e3180c1ad90b091d73c8ca748ad7096d22ce45984d290ab17fc085885521a1230e0c78618917b02442db48b98136025ca8948b58a1e1862459c979048915e624290a285a343e416891f70af122c6037955b0502316a2c9c0ef069a17ac2c948adab0a504a452c0f1298601d2451c0ed0301227e5e785e517d122763d68a1b142627fc6678cab0fb922660f3838314dd225e0b482de912711a4422458d866a0ccc102858c912301dc470488da02a2ccca638b688a5b51f42ee449f901a284c61183410576127c7de8242801f27040074201934234acabe88451092186430b877f0efa056c20a852d00c60802445c26f048522268448bd4910b0a8c46f486d9f422eda428d273178d16361d991e48afb0cf45ea8bb7178e41d40e1835d0c124eb453e8f3f0afa16344c689971aca255c4908e4b1f6a185c07a949b0266033c56b82fb09260784427458d9ba20d7483a8bfb176e4eb45ea8a7d10ee3cfc93185a1019e10a48db957b15ae34ec2c680fb109b095c5f5465d935228ac51c86190c2e3f8c32e483586b20054582482784be049a411c43918d21c3c13b86208ff7089c0934319965a07245954007800e0c62029c053182d1fc60298c848fd3014c82244cd800e014c26647e7800e014c94043f1800e0fc23e9c05327511b3e00380530d9d1f3602993028f63001c029920288cf001c23347a1800e014c7ce443180a6001c21842f1800e0bc23c3c00700a625423b3c053000e473a023c007008d1d96029894a8a57001c029852a8e97001c02989ec8e87014c72e429780a60a5a398c0071f311c96003805324610756003805303a90aee003805305751b36003805320c5172602980070b9111ce003805308e5) (ReplayFast.packedGroup 6 0x1265c68201009228ac5d0852f01461d4c5948be121de1f3a297c63b0b0a2e847958bde840309a49008084814718ec2c28ba114ea3c4c5e186150f9e13dc5f092e515f64b2450787ab213611847e180a3133609144d088c280930d6431d88450eee2f7c3ba884906ee165c02485f70f9e2f843a98e7111ae557c025844b10f901265d0882d1a0228842cb80f3002a16145f08b070faa3e9453a82010d3214bc4c98a2d1476498c97d85a1108a212442e877f02ca21a4024857305b21c04463452f8b2e03cc00a8b070b0a14bc4b785a28a5f2f8459487d51f4a278c8e489ff156e165c0798015160e1614100869914ea14bc51b885d009216844b7c99112dd01265948a75085610d44138b4521de28ac424816510d20122297c58519b234ac4d092fb0b4221242158165036a049c13789770a5d0806594801514ea165c420885b147228dc51d89911cde43bc10089ff24c64bec2d081d1168a2adc4c1496f97c21f547d28a75145628e4784926d237e2a3c42e877f17c640fc434c38106d520c63448ed91fc51cbe41b8024896312c4012468d8ea6348c10e44b190d21824415835d02164abc41b8c24868f20cc1a38837292602121a3c10b1b7a1814434882b0676417c4dc883317ea02045978b6529ea2d2a032d1131801009601289e500c9086eadc942680cb00940328bbf068e2fcc602821b0d1a2fa43668bfb01e6372425880152afa28e458293731e4e25ec65e46cda28622048ac468d80ca2efc10d80250e5e00542c2834717e62cd45828b510d1a2dac16a86cd17f644a437c8d0e8d9b00948ac887717311a36012821b0be623045cc421b80ca086c41e8025160a41da18ec83d160a1fba117c99b195e336451c8e450b4610cc366421b84362e646028347002a2f3c5f9822f1b022fea117d1430049086e5cc835d00ca00945828015179e30145df834717e6081410d887720ee2fa49978e1d16d62fec3ad874d0e9211843d58fe9063a00e210dc205004a2e641ae8065160a2d4459a821b07b20d1c5f9903717f644a437c820f16d60cc499783b328920212053ca37134228e44c8863d0b46056430c402580ca0d1c5f98bad2266005411780a7004a341c5cc40a7814e08bc56b9133175a01945df834717e642d45fd93e710ea21cc5f4957d2a0e566c6218bce845f2d440538355068e2fcc56b93730d1a08bc2fb810921aa303487883352962373a117cc0122660d1c0328bbf072a2eb45f98bcf043608bcabe8c431d8e2fec23095c0845f2eb40328bbf014e0d548998015068e0e543048873045e20c43ab91888d1b0d1c5f98bad166a2b5c053835500ca2efc89980150b0a0e545468c05004a18243468a95179e08bc644871325aa4a4437e88270b4a26345cc8d65038651c4725422f8b0a274411789d88d1b0d1c5f98065175a44cc00a80252902029a117cd6519ce392c85285a4814f0d1c0328bbf072a2eb45f98b6b045e2cd430485f7179e0f6405380f3107a02144b790b5180a13dc346496f814e20f4042822f0c1209a2053c22f0c1217dc9ee8065179e0d1c5f98bad177e0054abe80a7188611845fd80250eae50ea012c025180908be5cc822f06ba25bc43a8757106125be4b7883d180a00545d68065068e2fcc9448025804a2efa4b7c96f045e2e641ae808505ca40e4506883092df27b4937468d979e30145f48f5927ba36fc4ba8a39147a3c9c4c8896f195e2714948901f094e1a340b1802893db2d441178065216a30145d68bbf068e2fcc30789ed004b55f40128a0293db27f45a8422f966a01945df80f3002a16141a38bf317f61be45b58395041e27b45a88d7b067a08ba4f6c34706b633a4416876910ea2e62105c7b5041639d22b1cd7d0ac5275e28687128ac7089c2b145d78ac2018c4c4406580ca2e622c6c549066a06ac05440658bae0d54408860328ee16343ad8a95179e275c3f78d9f01ea20f441d801500ca00e24ebc5af02a516362eb8c8117d2180ca3b908706aa0d1c5f98bfb2252275ca1a92bf01de387cacd8a4f07de374c2c649d797f6180ca3b8c0506aa0d1c5f9932f21fe08145e78d8124dd175e59a8603068e2fcc5b589d717f6083c5cc8c3720e62fa443a8c051b42277c4f18a3b1b924afc2eb8b5093af43244fa875702610d1e5cc834713ae28145fd8a0113da32344fc4a01940230dc5df4a01940a37443ae912913ae2eb45fd8b3510ee0d1c500913304362f3ca00899f13c61cec107924716d528163a98dd121ee0d1c5e789d7175a1d4c8998015180a1fcc3e88a028fe727044de8caf199e3ed43f98afa93f33a9460249ed868e275c3ae87531f2630121a3c3470eba17dc7278b98868f275c5d68c0513da27e41a38be917f603ccabe959b21310d1e4fc87530bee0d1c64c835d1101280e5f4957d2b3639da4fed0c3173127e64eb809293db275c04989d717322b5c4f695b9220a56741ae9587266927d63e88b9893db2e644f3c7530fa11cbe39780f293cb53945cc49d79dda2e624e6c7a71dd1271e6aa913693870aacaa849a390762e0a267c4cf0805260e215882692e71e648dd496b80ea4d140be830a92c710e4670915a929712f42de482781aa035c41346158c2a1a2c8608bc8927f0aec40d448186ae547201acba1006a2f8221ec4811efd004640682d905b61c4c008843c8cef19dc6b545cb8686)) (q (ReplayFast.packedGroup 6 0x2e945e380f5006639da058c6451082578c06180b118863bf205cc09f0b2e02e407fc34f10822c142fb8ad71b0a561c44040b9813e21048a6888121fe440a04fc5970092040400d883d010a03cc0c2859701720124080801b107220f404280f30ea619144208081013e5434a4988a0813f0124080801b107a02141348049013e1854342859701fe02e4080801b1072020407987531082144c41e808511ae2aec8ff845712e2121c27a862d288e006414780ad0d221a3c3228a371a56211442491fd04f2517a04fc59701720124080801b107202040798753107a021442086451fe23ad451c8a3706ee0df44c88d2b169621145c9950d06b20c2c214809e820301243228101146e34ac42286890b0a268430b84fd109209e430c815b147a271405c870502b200bc207806312c2060421f4159820228e44c880490b0a4f8a080c0490d12161405c8645020205642d084290402320c5c9835d0641080631193de82b3012407f80b90202161432281590eea3efa0acc689141e216c42f85850c8a3e44ae58a25145e14c44ab89c50c32063c12288db04023f8c2d18141816a05640a042018e561a242c28b571cee130a080c6890b0a19144c6899112ae28ac42281011091060673b87de820309e430c815b0c2e13f442f885b141e1ccc0c78531010a20eca2f40b981fe012432280b9002a16143448181020229645ab8b6116c60c7437c8a6b131a264478e85570f021e0c6678957026e217c5078619031e0912080c0490d1216143228101147228dc51e89911a5626844e288451092185c30c84fd02b609e40ab8f4714ca2e940db86f91292256419382d5070d040602486890c8a3f8c0428101132228ac10a410180921a247f180850c8a20ec0808ba68303012405c80150d1216140c080ff0c8a1cac10087d504b628ac5128991199e0fdc18ecb571e8e2d8212dc8750eae211444987750f7a30b43ff96151e16088c0ed87728403080439586890b0a1914061885b141e096c18e867b16ce26341fbcfbb09850c763228849108a09e43d9801d237e2d845a38fbb1f824fd212dc6890c8a28ac5178991138a19ec73b8a6504ae2e8a100c6890b2e19141728359216a073c061885f04b6080451789c51cee2d5c41d890484030074100425b8d121614322867b150a2d9c4c8865c840319144208849108a09e45d18a7916c21dc439840c38c8a28e451b8a3d132234ac4e2867b1cee030a0e7c0811d62224a05cc0ff0092165c32280f3107a02148f680b9227e42d441c80811ef6307c0e740b98092191405c8a36830303fc5c28b8f0092191472a80490b2e03fc0c0801b107a02140798b95030b42d41344181830219142c28689171e2e147a3898d19b226444ab89bf1456186436088451092061413c8a0f14c212b20c0c645146e34ac1008181002908062cb884901e620f450490b5295906063228a371a5621244228279147a27144d08a391322161434486170c3213f40ad81571e8e2e120abcba314f239dc3f840ff8092165c07f80f3002a1a2418e818104b6055c7f38b89172229842648b8e82af096c0c0804901fe08043ea859701e6005434485850926191404283f7145628945178ccf12ae271442d885f141e2e3c30b8619172214c40c786f9048a256446d80c10282017c0ab85630d850fde0c080490c8a085212dc0ff009253941004181809203fc10087630faa165c0798015108219e412d89c710ea0c840c08a39146e264463f86ce83031a242c2864510b61eac78882cb07ee0fac748807509561dd47c892e3144a033c4ab8e95030112ae35b87fe84b7012407f859701e60054344864504b612aa18ec04901fe08043b1859701e6005434486450be60c744e39047095737b4ab2431d809203fc10087630faa165c079801529ca411c5c88b8f0df2161459d82f124da28ac4ac82d516a90bc637c838316aa2c7c16a833d03d6269417842b99a56085641d88928403165c07980150d1221043229137160a278476882d501f60c6419e820103921eb41078eb314f23ad442d8e750efe1df41c28a3d07760ef43f482b922d1080653e884c81ff210407f82011ace1b32100c2151082165c18e8201160a436218ed4e501fd085607f875b0092165c3229137138e42d46b3861504d2021441e8f3f25ca216c3d587470e9212ac87340ff8eb601242cb864501fe44dc85a831d0c2a2e24ab28583042a20f4972899b002a216c7cb8fc2863b1d6c68a847f205247fc3a687e51b8103fe474875b0e56124c02488410b2e191430a80ff1f1a2c1441e8b89171e2e5400a8f3f003a1ddc51595cb16763bdc97189dd0056035442740ff8e56165c3228813216a2e245c795650b0620f400a822f1f864af423080ff223e11a444995cb16764b8c51580d513ba213a100c5971082416a051d10f146d012602480a3226e028c4208aa7040200540518be517be29d418e861504ad0c76051804910821b32100c0a30092210436680a31082165c41e8be517be1ddc0248615063a572451b8d2b2a123812051c04929ca2e32024c597171a0d74051804928b603ca024cb8d014621d42cb8b07220a028c2cb804918362f7c5f18ba11786185410087570a723b1a024cbe3171a0d741908be5009220e400a42018b2e03cc5f08b07040114be8e1808484032f0c30a8c4281472f9402491b50029) (q (ReplayFast.packedGroup 6 0x5d403683552c360d5c4b590312c550d5680c810b17fe0cdc1a787ab02ea01b431786751772205450a8cd92c360d5c18580cf2c62168a1a7c39f19e20e445a5867126e22df219bcbf52032042c5ff8337040258245dc8b2f16960d0c1944337965e40640858bff10de0cdc3ce8857073e0e44a0c4337a76a21bc678807510ae1dd43cb8bed1e7a243495c8b4a865340640858bff0f56070c12d831d174e206c50a8a1313a6308c1948853125a1dd43cb8bed1e7a221a194c1c3203221bc3388f07074233c4165835706a210145a58b650766255218ec5771fe6513478342f1950228545098c23063a2edc5ea82f120b90c766228b6485e333644058bb90b42168c2088435104e1c045fa425ba0321eac12d8f070db6513212dc5f10c0e406410081c302162ffc437825b0f3a15d4b0286f316961a14151cb2f0686509212dd01902162ffc49687750f2e2fb479e9609169608764868b2e8403070c33685fd00f64ed49a085b6830b284c6118ccf142a2b7c103808e82eb40640858bff0f2e35ac33b8bed0cd219cc5f18bf5177213045eb406d90de01b4a9a86668203009c02d8200804f009c10e409392a2324a013c027003617ec4399084804f2e4400d85fb16aa2c7c19e821d0faa46e45c788eb0706119a00dcb870013040400d8d0702ea009c00d80930011060681192c8801306140c080271082165c00480151e7e18ec19b8f84830b05d45ca4181804e04042cb8175003657c407d809301e6060400a41758202006c43992ae82af06e40828132823700642b786a909750406013801b0236491c43980930c12230408081570fdd046e00d928b0036046c3ea8b3b0202009c2cb917301e62e445c780150df2161431d82f110922e1451584392bc1046e080802700362e540498c25107a046c00a4101804e040400d85ef18ea024a080c01b0202182463a41018546061408080270b2e05d412d42a380364a2c5c4425b81f6009c56b80150036096c15187ad2b4600e45c280f5095d0a8e00d859710822d8c59682d50afa2e4212dcb3d2b462d220c2c01b030a1d4c12d875d0202005401380fb0c1223040c0425b830a1d740138093003508768e182019bda02120c2ce21003506065c28b892b462e42080c597003603cc3a98e210036009c2cb80f3020220f4042875302ea33e47d341758ea60872080c7531a4a1a3443b8cb2804f006c302802718ea44da013c01b049221042cb8b05004e2cec080852e804f21042cb801b160a040443b852f004e3b42080c01b020221dc30290528203006c080824902af20f400a863b17121a5441d81ce823718ec2c2811b1456264404f8b89171e048634a82568203006c96c88410b2e006c080883d002a18ec2c28605107611a44748ed11e7a0f8446086d313c1040696c8b04818704ec06c80b98546233a04fc02f0056169a033c9571281012672f85a0806719140ba8e76803700cc04f83130092165c322801b2a0a1ca43ab80f3002a161434480b904d202140338a25042902e602485970066027c00d95050eae03cc00a86890b0a1d8c43a872906a6210432287710d8206bc9cb80b929e232c41d9885f147228dc05389911a562684a1685a1108a212430b84f90e0e09e40ab40b98092165c019809f2a0a1d5c07980150d121d8c43a8353108238e41868e8b06ee033c93695d31455006e01980490b2e02e48bf801a8173298401987d5009219142c2868901720d840618ccf12ae217c42d8a0f1f72185c30c8531027e0da412288e1083a130c380827c8187027c0248645131a28944248a1706ee030a05cc0490d12161404f83130c8a019c4c68a2510920ddc05c8b3b01870d3ca2a40b9809219145128845109209e44de898d0d12161453080330faa027c7e0835529d22e1497d874b0d8228dc0c587e880cf333c4ab885f00ce216a058c689199e255c42f8a0f262a18640c7878680cf283c30b8619031e14c43c34033813e012432280b90c2a00cc06180b10e0a048407d806702010486024809f0172185401980c3016219149ef885b2342060451789c501f639dc3d68067174902c62cb80f31e7e005418988410c8a3b4449580b1039e124c0908a0f030228ac5128caf195203ec14f95dd08e50606929903e8243165c07988410c8a28dc69580fb1cd60fc2080ca3d138a39dc5ce83f11679030e01980b9013e21040618101226e1d4c7498329065e20a44408d9f2205040606183b30092191404f80b900661fbc1e08b95023628946678d9b1711030e04f80b9006604043f7883d002a030c1a98d9f01ea0484040815980722f22090c09f006620ec3f740c380921d6c3a980b90c2a165c04f88410c8a00cc3f7883d002a030c79f872b06262e5408d8f85141e28ac5128a2f195232bc4e2829f1cee11ca080c09f108204044408d3c8203027c02480b90066191430a83530662087c4168269010a4d3c41786bd023e120c13d81210e8d00ce05c809f009221043228033147228dc4c88d2b10920ddc4d680cf0b463cb441c940c806702e42cb8841160a00cc04f834f0c2a012442f885b07661eac0408d41196220bc10f88390d7a005435884e70906153c84d85510ee23b32019c09f0172185402488410b2e19145828101006603ea080c59701e6185404f80491082191451c8a372ba634ac26b4033a86e216c1d987ad1a82) (ReplayFast.packedGroup 6 0x2f6443c8a7105922c9c1a7854f09fa2f040e380a51e7e2f4c2a88bd511124cb429545518ea2235c11190408a9f07145ec834f15ae0b2416588790ade15d400c80750376419a27ec1c517b20b243a284ba876f1e0409b434f802a2f6c189800c838b16740e28b5d002a2f6c81a81b3102e284c6118ccf142a34ac53883b505ba42bc6ab91db01ea0d5c0e18e0b09662ec2154c0cf01b507160e2834f16e9071600a8bdb206a06cc1db8bd5102e284c66782a910ba217c3d58bd7038a1a7c5e086eb078e502c9b78fdd1c7e4e1445b41c5a06a00545ed83b717aa0aa40d988171426333c27e8a151a5629c40e244fd8366355c51c8d5f095d0aa61a5801517b606cc53883b3077230ac68482a9102e2ec450a8a131a56333c2598523111e00640888bc0876f40d400a8bdb03661aec53888171ad21eb450a8a131ae634ac66781970a9e2d741a5834f16ea0edc27e81c5896607145d844fd836600545ed88171426333c50d89e30d3a13f22a7c01517b640d40d98d690f5a35cc0cb88171426333c50d89e30d7629c47e88b27127e083c32a855280ab01d4783805489fb06cc00a8bdb1ad21eb41d983b910b60cc41f7c553040a19521a7c83b0e5902de00a8bdb03660aa440c8a13199e286c4f180b710163cfc71981090dd608147a983b310be1a142f1936708c21ce45ea40b7802a2f6c0d982a91762206450a8cd9016e13f405b83ef15ae00545ed81b305522ec440c8a131aca333c50a8d2b06962104538862f2afa070c1a780bf16ea2f046d9829f09662f6443c8175253633f420140b7802a2f6c0d982a91762206450a8cd907de2e7c97d8b2715ae284c6b28ccf143634fc69582e514e20ddc1c5855716ea21245e8862f0c9e02fc5e08db3053e12cc5ec80b702ea4a6c149868503b2216ca00921287df00545ed81b30552206450a8d2b0aa20fbc726854e8aa33cfca0285f508f630322a7c01517b606cc1548bb11032285466c83ef09fb55342d143ef802a2f6c0d982a9176220645098d65199e2854695884114e218bcabe834f269600f45ba8bc117b20d8e6d9829f09650aa61a581b3002a2f6c80081c50aa209de81888ad06ee1154a928d30838b0d2c13b41b3802a2f6c19d84fd036607145d88b8b164e0d045ae8277838603bc2fe90b11bc23adc930828721f62b5c9a291fb07de15c4b0341c7838617f403d94a4838b00545ed81c516ba0d0459341c5971606cc1b190cd0b2e3cfc5e08363173e2e2c0d981c309fa09dc5e981c716ea29c40e28a15142633646958ccf1aca36cc97d9355053e12cc5ec887902ea0aa411381d9024e27dc1bf88490c5e1bcc34294010f76216a154d5cd141e2f543428751253625cc154436389fa06cc5c581c716ea165c19d8a7126962f0479f81c5142a284c66c8d2b199e35946d9829f06c62f64259d283044e18721b1c1c30b2e00f4259862f2882036a13bcb8b1082071c5ba8597036613f400a8bdb14e2205450a8a1313a634ac6678d6506c62f643bb92830c3a1664423827722b62e7c9a58bc11b660a7c113436390f20d8a0e3c1b3038e13f229cc1372785071e00a8bdb164e0d045c5834f16b906ce27e833b002a2f6c5e88b2706822e2c5ae85390aa22ec440a81b3150e403c2938bc0836714e45e984fd002a2f6c593834116ba15445d8833b108255f45e88815142a274c66c85570a9e10e45cf88bb0e0e10cc695878108d21e0c50981b317b229c45ba91fd024e16ac0e391311e7e444c01b455786ee155a2a8c01517b62f4c5c58bd114e216bc07790311bc241a45ba934503ae13d4719900f102a28545098a1d1abe34ac66789c51e3a48b47dc8a0f059d14e600a8bdb17162f4427e855106ee4d142ab8bb1038a03bc22a8a151a5614e22abc6451505154627e801517b62c9c1a08b5d17162f4419d884106160c24afb84ef019e07e44568bb10096112c2a88f2d1b1207122a8c03702125014375936f1fea178a2a7c5a10b52033c4be910c8a7347ac2dd45318df248543b344fd802a2f6c5a18343164d135e9a5800c862305942b9427783be0ddc1888481176102de00a8bdb1f9209dc53881cd119e206450a8cd90b0613f426b87090b4a428405b80d889fb09dc3f844d7802a2f6c5388fc904ee1c343f844cb8e0209ba257c01510322f6a188c01517b6205450a8311173e12bc0068b8a895f0ddc26543118eee274c6958cd903be211c82c8377019e0bd45a1831106ae2e2a06cc5a5296a0362256c819142632a41fe87fa89571d54300916088cf1f14820432f865e2bba21fc75508fe044408784472a1e109a21aca1d138a096c8b18786883b357c12d800e84d718fc13543f7883a2cdc5aa843f10ea470c1fb441d883a10d447890c903361d8c42a89e0883b10d4301841d105910fe21a907316a910d65ac8009155510761ae8b5487ef548404243f1938228ac51c8f1d0d7e211442482ad0a06131a1c8c5070fe109ae4d48a2b04d50d5659f86eb175d0d3e0e1834d07160f04201887904f50cde84f8bfa86530b2c8c1431d85aa2aca178cabf0f45096e50e89c51426333c8ab4175869615d42b7940b27a101b680c87ab021621bc5ff83370c5e05d4036834f06aa070c100825b1e0e0e845dc831d165e099c165833b06ae0d445d3840506522d2c5b1881b07660b541784355a032042c19b834f0f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2142c586351169045e345801b019202141fb86df004a0ed442f8a371a56050c08b819b1679045e00d907310ea1b7c01286bb0192450c776943320624afc1bb8cc1002904060428117148d009e37e84cc8037009c0498b93003623c441981008037051c419802502a2006a0a3c35b028e0094004814b29d2066c5c3414b82b2009c44090d0828f03247af83f702b2051c042802706b6052c085815301f650dc0798a39147a005479f900f13222714193816f10a218c473b8c911c861b045c280f5019e06bc305812e828f009c1ad8e8b028e4c220b7ce7d176d05b6318958e82b3056482f810082b303244a34147804e042c0a385f32151054e18d88f12a1221520a8c8110c06009c06484b701de378456b89ad25a2252a0a3c10b004a00245c3810b15ae009cace81468297009c5c64147804e024e0649102804f12c40048b870bf6024c439882b06b6024c2588c77004d024e04980c9010a23c47d34093812612c4064808507c2054c7d34093812612c44208147148e12320a3c35b184d044e41c8014819320dc012800910762ee46f683ab0cf620ec6f88be3106e0094064863509e5032633d8837004a20ec06481130c2a4f7c33a8a3d138a073c73b8fd7174d032641d8b9328f220dc064883b004a044c6f8942917e9040600d8024819320dc33b85e90192008c22691d9157e23c4874875d1876051c41b8100828f01cc19088fe820323c4089883b004a19fc08081508193056481d819b028e052c0fb93c704a620f481d80c90bd2044c0ac82290ffa026c04b837509160a2c2ed87230d6a1d7461d414b829620f400a811302b217a441d83f700ea4d8c22a81db06421c9c067872103be1d745a582d5165e2f8c19e868905f634849ef414b906e009481d85e901da2b5c2db8179026a04061ae81130201051ea3e8146804f009c59d41478bd2044c62e85df0a9240ec24540c98bd2044c0a380c90196179c125414782de20f40d0801f034a3172089c1590cf2051c089877502da05ec25587531ce21c8c22a844d144605fc2f4819f06ea052ca8f87cb2bae16da0a5c16d028e044c3ba817b0cf21d4c3918a2302b212ac738844d02fe067c1ba88371a3620f40a58198833f56cc1e88c56833317a40d080c918ba569436585b682ff1ba474988b9044505ee089883b02f505b6089883b02da05ee234872e82db044c3ba81470cf212ac3a98e710e461154226817b050e07f499883970dd205fc7a14113907619ec41b8025107a044c04085410029044e08586790d1a12ac56b87530cf6051c35881130bd256ccad78e310206291435a819f034a372c0cc8c5a822719e43468753028e05643588d87074a11342558ad71d2622e44e182231b8e1ba462d87e52136122404c83d50226372c0b6817706e91ac634689e70cf11a36279883b0cf62f8c346810b004a1ac44228a2f138a289466787d50e5605641fb8689081a3eec50786c3a2c615c2358c60f0cf61a34085802510763fb2346c837107a1a3433d80250c2a20ec7f681ce8d1b13cc41d80810cf620dc01286cd0d8519ee33c8c371bd9051e41d8679028e276c5c94147906e009433c883b1bda4c6c1ac945b010220f400a81470a8310345f141478eea051c3a995be8a3f1afc2af8b8489e720f400a448f90d621dc0128a0717650ec62a685410ddd0c8628f89b6844b147c288877283b717a4adb4159907a05620bfc17f0761056639780150cf605646f68353265e1a34190883b044a076c247416f82de05cc7a1448f878243fc30a93df179228dc2c584f32c2508966f683530cf21a3451a81590cf6367c9978841044a026c30190ff0d7a123c22691d9084e1444561468d8cf20c4c346883b0e690406080894e82b30054358883b172619e441d835328b6367c0408d1901ea0562361cbe31f663e42358c6b10d191ade7c88b8c8d631d5c40886788d1b19ec00a883b17c618d434481ce8cf719e46408dec8333288c0cc83748cf320dc33bc0250ceb00247bc4673810a2e02152c13724bd023e97a8fa28017355c16e808f00160a9200ac0151715005e405870b002d19c616d826e8cd31a447a7885a8ccf07ac14943c38e6e1cec37f847084e709cc1604015a06a00541e18b428c47192416386c68c3b283c21a455d8aba34d2304c1651cd106ce1dd92e6816f09e44a1898513d20e1c02f816502c218243c240a586fe0e4200acbd710762dd40528bd5205e2f7400a8bdb036602dc40c8a1318462d743318b268c1316a421c890a814b2f5c395902f17ba02dc0528b5c816f40bc05b8bdc8bef02cc13e40a5ab520b741da81b3002a2f6c0528bd114e248f469b88190d221a3c5098ccf184644b43928524814b02945c542ab8f121ef48208139055620ec2f7c295226916762358227259614fa2bec5fd069a42c22b8c1d92425155e40086d5100515462bb875f100d153e1a8882e8a8721e47e2892c89fb0b5489643c387862f5a257c5770ebe1ffa052cbd7014a2d0c9338bdd07870f0c50a81432b510f0e0d984ae869f0f0c96140a5a06a029405b8b5c838b4d5425640a5a06a06cc00a8bdb19de02943d58c1f16ea0e2c0e28bd910ba0ecc43c834f0376150a1a7c7c117ad02960e28bd9206a06cc00a8bdb102e285469580a511da0ddc9a288470aea1dd4a1c40a5802a2f6c81a81b3102e284c6b28313038a) (ReplayFast.packedGroup 6 0x17ea372c44b0dc91c1e1098efa86bf1f141af93688dd3113439046df88a255ba36dc68907e1019e033898c8dab1a9433c80188da703d4084919103351b360b782ad855a0922365c13d02761fea35cc46d08663b1a35acbcf0342433c5df45f38be62732359cf0d10291ac607b827c88cf02a4233458d821230342c690f08d5f1d6471346ad8fba140c3f042b19c660ac4375459f8e8a49da0eac80d03a908be34a822e858b24d41624027827a009a001c2d90005149e34585268a5720342cf43cb88d614aa13dc3c104f50cbe2c283ca86570cac197414f869a053a307c60f0d7119fe307867e8d4f183c41f46818c1e1a0200fc60f003d0086307802089db183c2764015a88e0052272c4e50029198633080148ccb199400a41498292005226fc4df00291a9635780148d471a9c00a468d8d4a005233dc6a30029197e32f80148cb7196c00a46598cb2005233cc6ad0029136e26d80148a2f008c242919c80af145c02b422f8b1608ba14bcdfd0341000e001829689fb0cfc27e420b8776082a33bc0230dd119d61a0893e88633f54218427b86a209ea053c585014d163e1bf88688b030d8475145698eb2163a1eec3dd0ad114f629e85808c5b17ac58741038bd6040a310d55902f1185694686728c1b1ea40d0460b8bf22372302c02b104d00de1a68036874321c41d04603805e1aca2ffc02d0c41153ea05854e8bf70d2c8f345f38c0234122f4c755194d179e2fe8ac68bbf48e411145b98f2a557a2a4c6ab2495150670882228a5f368c11144cf98c619ca266cde3044512de6648222884310849d544b194ce07f2094c1290491123e41d8b6c891b20547408d8b142a284c50e864b0c9234ac66789c51f02283c0c582ce891318b400a43f7830e0b1a1f0ceab16990f5640a846b142635948b792190f6e1ee441a43d189e62ce21d5cee908a6180455f87a6874b073c114925b033d0e5e602903303410d7e40187ff05920692198c331069609a2004c00911190d7600493c486b700244484077801201da029c00900a5072e00481ca808300240204359801241421a9c0092ac50d1e0049540867b00248a3431b8012328218cc00928410c3e0049332855b0024938405180120142129c0092125092e004860c84930024599422980122f9a111c009151107f60048b9683ef00241af41db80122da20e7c009180506be004887a834b002443f41a18012301a0cfc0091755066e0048bcc82f300245de416f80122d3a0acc0090ed905460048bf8822f00245f8410b80121dba080c0090ed503fe1d48b5281f71a2408940f3941e1762066c83b0ce503265a88635168902f6810858b017a477c4c0898b0c3102160488084812716eca2c8458810b22f494385b881030024abb401b97fe002600480930192251c00d403fa37a1dca012c39f061e412a00dc0250012024c080849300361f444788768804b006c1d580098036024c1ac8101092603240428151007e042c43a80cd004a3a2c07980090c2a0054abe8f3f14d22ecca5f899b195e34ac4d089c1147247a4156403f8036024c0b78025001200fc5d78151020203ec07f8bb50eee2ecc7d5808110720544080849301f6009407f8009176a1ddc5d98ae31d3a573a01fc0fb004a03fc0048bb50eee0404249815112022ecc0648085022e2a541fb8f1b010220e4571873d007d03fe07d81510126040400d80c9033600940048a691766067c0bc90470ea62c8c0798bb701fe0054a5087ad007e123c51c8a370efa39bc8e4815882f303ec0cd802500120544080849312022ecc5d78ee7176e05e40cc419f82a200940048bb30036024c1ac81011d164bcc30a8baf01e62edc00a957d1b55066e00d816f012506668e8801482f7133c20341798fe63b32049c09302a34a2c00d4101819202140a8817b02022e6c004817882f7006c080815117360024012810b02df21ac1ac8d79073e3674092830a82a3006c064808502a21d843cf91371e3209a20a8c10102a2066c064808502f605bc134417b8332066c06480850ec605ec08b419b80363dc445f419980360d4c99e8199019a2c120ccc75b012605be00d860513910546080816f07ee05440cc8117068e588c079900f1e7e0324042832707ed06660a880f31e7e0324042810b04920094807800910da0c9a0a8c01b019202142f981511e4609241344151803605448a185f30192021408b89b9068e09a20a8c5f300360d4ca2988e922a6045e01280091049040600d811702a204044d9801b1baa05bc2ff81990036271c76880c90a5d0666064808502f721040bcc4b104d105be8a1801a8203006c06481010bfe006c6ea908d0036271c49541598c6a268469580c9010a44448fe81b5198212d430c836721da143a0a3c68f0e49045e00d8117028e30dc5d04147803603240a381019a9604020a3c01b1baa17fc1ae801b145220ac6728877154d045e00d86bb022e0d4c0a88dd50bfe28a45239453004a056400a80fb028e0c620acc0c9010a4afc1344147804a1a2c06480850b1618d40a387ad0f6629f45f58777003a4d845128a3712ae366c0a9c619072604fc1b483e918a5051e71d840d147228dc3bb877f0efa39bc4d08a7917d637ac8e4814682a342ac0a8801b0192021483989472071054600d80c9010a41cc43a91c32bc623c459e414b94ee00520a3c68b0192)) (q (ReplayFast.packedGroup 6 0x17dc933408b9066022c40a4563a2c61afc360856300be0b1a0b0ca1d138a284c6678a1b13fe28546bb90910d8e10d416382d501ae058417c4631906617de5f1875717711756a0587528b8736cc2c6c5f7072514f615894f11c6514d6a05882e888b20cc41b802517c6380c22244b98c6222cc40c40078b06333c7dd8006888b49a47f842d38b7e0a9e5098ccf183e0ed445b408b9426333c41b84451fe101561a8858d21ad009601288371066015404588330b7e20dc5be8b2f16ca0d040c288148117009441b8833011601563ec905f10e20e7c169834b03f60a9c0e08054804b20cc01242898b4a1f3406a850c804b2fb425c8289004a3bfc82f926721a6033c5dc85852a86135c5d344b9897220545098ccf106e522452444b9906e0a2440a8a13199e308ca488ff10d0a2df45b283b5215e307c16e80f50f56358c420428990660a2480c883d24cd05ae5e58695177621ec96b90cf02d60a8429a81930ae10a2641982891dfd12a659f858316810fa62c28fc681ef20645098ccf2506308c8ed83b5247a307c85787b1008e03dc2e183e887db03dc7254289a0be21c41cf828905a60d2c0e182a685130a24006905e8513417c419839f10e2022c169834b24ce0a24b028f07050210041d9886a8513417c1a582d3021655d4a95408b906620dc93388151426333c8058ff0804b417c0458871004a33b2045c4a920be21c4336808b05121754a0590d6851317942d9882b07d9022e67684a924ce417c419866d2c0a0b4c3ba81df0512022c25c8f3d17fa381c5e28ba32b462faa25cd05f06960b4c0859596895319b444285e50b66417c438883710662374004876f0bca070c37b93990a7a12a425c87e891bb19b49c588848edf2df4178ce63103d01e682f876f0bfa0bc403c4025804a417a442d267106e20cc46380091109231e82f839f206122165be8b6510fe2f220a0ccd9028230f4442431d91a6091407e831c899743b426589a4802f181400b82fa917b18c4459c6890b0a28545098a1d04b633644d08ccf0986271445e85a10c2e283c547840f1165230e3de904091831be440c8a13199e285498a910721420fe41224881999e308c44048bfa3b61ec245ec643135505062c28cd9028122ee45c82b10da905064d085a302822502262cccf141e35942c1829f232226943c382e30bb111162229266862f131418b48b99c66042410294510bc522de50a8a13199e308c005402f805e00ac01692b314a9177e2ef8a54916b350c53648919c2e172242bc81b27ee28543178d772532215a446cbc90d2a500a445c7ab095e2e9a444d1db110344b4292487f8d2a48f2427c5ed0eaa213a2ebd1990bad21ee6688bca90eb19ec2ed47c990ea21ec3e4874490f721d47728d6290eb11fc8378874909f11fcae1474396fe2a145b3950b05ba476c26289a48d5b1ab4427443b848a089c09b874308762c2a060c41b048a03044bc8c0a90ef141c2848e4490eb1d1492748738d0a493a437c433111521b637d860490d72f2434a93c090d3274c66c89a5279231a242ac55b0a121f8a338c67105ed17de6b2858321ea4524aa191310bed21463518018909f175c3f0484d8b0a448207cc69f01f205aa420c10b1ae10fa61f490a0907f2f247788ba68ce30b64338471991c62f0a178c71905e120f67018518907320e49648d69178d07a60f48f6c90734b245e54835998e1c5a416cafb10b61a245e1482b8a2a14f2414cd0d25922f0a413c1c30bfa01ea409c03d21d64d5a408c197260920263448d7286d3203c1b486188ffb076c33980771cc11fce0e689b08fdf1d5423f919c8fd356b42ed46e38cb61cc49a282cb0f1e1b8c20447e5a8ca1e9a3efc11300351f463c181ed0e210e9eab683a68f9f050c78247cb8be21e523ddcfd110b6128442e452d8be21d142d6852c8f6b19cc160c83b0035020e48989b50582020c3d4c0870d411e8e2798672808f1ed4023479f9fa23eec42d87b3058d1e7619f84f28f2b1d14ab347718d1213ca3b7c66d0bfa16cc22a892c84e7157c139925a8e1f333c6d98f61048917fe38787170dfa09d42ff476d8c761cb23b5c58502251da607c80f700a51d8e2aa87b31d82223a3b0c7b505811d760d0922901991d6e0d0819f039e08a41ae958a8eaf161440a86311bad173e41d8b3883df09c42e782c51c5e10dc48986fd03de1c5a31ec1db102a284c6678db9143a271450a8d2b0abe29641c78fc11f02217434887b50c460b3a1c7c1db14b2123203ed36301da01f21c6c38d071e4d8a2d6c5f12b891106a2286f2867f284c66786890c6a10720c3c4f316a5036685e91490b0611cc121833f01ee23344b38dfb01b104ee220868b102a157c0b18d8b1436284c2a089ff1aca16d48a481870fd216b416340678c7a04ec03385a08dcb008cb0286e512591d4e61590ad06651d2e3a793851c7e41bc45b414d8be617948ec862a802b00540a686a68e7b1f1473380190ade57e4401473980321f1483747358d2a50022d5d08b0b551cce039806f0d011b8637088008e63196c32f80748c6721e42bb875f1d222024319892c8a9b15bc2a687fe85670b2415988048e5f1d4482b42af85920abc402472d8ade1a3437947298aee31920a4c14909111c967488e65272118ae6fb862b21e51c2e1a692f7006d1c263a88a630e4104468ce854b0222) (q (ReplayFast.packedGroup 6 0xbcc09b87131152244c4988603009e0d2481282090586090225fc31d011612fc0bc405f85b2203c02f823d0c9e035c2b28528897f05440b78117097e1894318470d8b120fd430181270b52337c9a94631804a05bc0d0870d004a06840b7876b0c6207f23cbc64d13a91dae1c2864f01ae2a5a318c6310b0a19ec97f4631804a1be40d08223134a238449289df146e274490a841926a604dc12291db0c62076a2b2c3850c9e15942d1470d8f060e0c0f68ede8c4b05bc2fbc2d70f6914a66d685288b9b0e1432780d7192915964cb8991124228ac17f870d109512fe012819b0b06054437c81a1044611bc24e899b13be28dc14f8419044e12fc19e88e114562744148823d26a6049a25fc58304460b5416c82db083617642e6449d93a633646959107134a0a4411e82db0c064bb42d2446580c6049c4c4825f0aca10b4232849c87f31a7c9e081931ec50c7618e83f9167d105611584191a560a44381814313421a5419c92c9024e1d9c25f825f082a370a1fcc0250bed0e7e1c28d1d1a610c76012839f063a2fcc53c87d51196206450a81430d9e0f7e2798b78863b1f5435d808b073e0c741fc83df102a1be450a89d31bce1894465910687bf29f45d28439102a0f7c50a880b0dfa1bec4e98cd91a56550c9e682910c090fe601286bb0faa2a345d6839517f61be41efc81525b6285450d81eb03ca274c4348dff0fce0fd402f88a7130a4a3a18ec08b073e1dac18e88cb0116205c50a8a1b1426274c695910713c6333c6118de7052208f41ef8b2d0df21c0c90a81270ece0fd47db89a52c2e2c7c87f8b1a863b00945fd80250df22a342df88cb102e285450d8a13220e278c6678c23242a1e5c4d285850b120fe433d91dd16d63edc18e4797804a0b5c16a8b8316d643fc5cc476b873e232c04587970ed51f3650a91070c491e5e40b8a1513a6441c6f383df165a1be4312476b873e232c012808b17f61be45e783d9073e206c50a8a1b1426274c4d289e3199e35949ce829f004a1be45468b3526e6224236cc5ed0aee48ec37b86d90e89189640a8a151a560a444e9918726a6049c1fa90a105b6180ca039296873f00943ea8b5114aa20541cf8b4a85fb150c40a42a38d7e1f02045c2a302f205bc0458d49068e0bf400481db05aa09240128d49033e05bc08b81a10ba3006c3b585d103d6294c3cb86fd0df618923cbd27918d10bf656b80bf03f9022e1518179033605bc08b87970f9a0d1c045800903b60b541248025068e067c0bc8583022e068452982fd0dfa1bec2e886258c0a1e047b380a08ba307ac3c183831e750bf6012819f022e05e42c181a11ffe39b44218624811700940cf819b0b060684111824903d607f404580cf0b4a258c4c68993132e1e0c3c08d6512ae31244908113241631a496a863b0d2a203437e86190c2e0bf48ef85d081172b5c2c1887903860d449cb812b01ea041400c876d0b42022c4c6476d8c5e1db23e6c0250f2e0a8c0cd8179022e068408986330c7608ba3cbc2a300351e2e0a18b7c8547009415186e5967e17de5df88cb02fd0f7e0f59097142a274c6958d77220e0a4411e91d52296049c30189d6854717dc46583df0546352440d8a150e12050c1d085f711960a8c6a483df1036285438481431aee274c3728d4915ae20ec05f8b6f27962824ac44709804a35dc66c89d317e62eb41ca9107004a2cd49b9878b225631a48bc92d519ba142413c86048cdb20645098d65199e0a7c256466789fa199c58d42a38bee19b446583df1036285466c88b50faa0a8a372c7d50a9a044a336c025179e0f641ef85f7119600945f98a8d0faa2cd49b9881b142a284c4e98cd91aee35943198bad14a631a48ad80d71eba21dc13c85b08c671ef40898f291fed17de0128b5114aa0f7c3ea839f10290f7e5a588cb07bd153640c85df0a871b3c50a44978cf617721efcbed00da2d2c1ef8469103628544e990bb29f230d21efc819142a34ac449862f007a2e4a0bfc17f10310e8641d8b78873f2854151c6cf0225080633d924e82ff28540a193e081173594725811280db3004012c5f720be01b41cf808b004a1e5cb028f0700f30b2c476406d8116009403c88330cda20cc00d8201001220cc0bf8b4b165e009482f808b0f2e18cc1298871106e070c24b8f0705961014a0f83b3106601b42f887cb07be1b242ee80f52aae206a129c70912e23b8a0bfc08b20be070c01282010f2e18cc41986e5125a214c2f8817f165e01b682f883316ca2a045e48bf500da19d20bfc75102fd0806012808b20be1e5c3198ad710e220cc0e18351017e3d4c9cb83a10032150c2a686850ea20a8c83f40259066006c82f808b04025824012420184a61f3482f808b040200923e6c8330cda20cc00d9267165e2fb441b87cd0626002466d8bb916962df40f58585102e285466c8d77220e4154426911910da0bea3e6cb2f17da20dc045905f038621c45dc8b4b16ca2df446581eb06a20e8401e8ad7174e02fc21c881f1792215c50a877513a630d2318c3510119022e419801b0116094c82f961d24ce231c86980cf0c611dbe37e8710827b04fc09e80528eaf1a2c867881908c2388a312c11702f20d1c31246c7917a205235fc1bb0792101a336c025003517de0128252843b3cf410e444586ae06f40758134804b009482f8ced118e111486980cf1066) (ReplayFast.packedGroup 6 0x1aec24980e7102e035c50a8a1b142629e45f98bef17d634ac4ff89e3199e050c11e8f81237e068c6b4813710b6065c4a682d9077e110c25093f50e1e1cec3f08a8f041e020a16cc08719561ab2073c8cb009d035e00b8025102e28544e98de71426333c50d89e31aee44a46028bfb195a21747f7885b0df2512c20c81970a6610ec18b91450f0d022e02788cb004a001c06b8bf30116013c5d1918717de20545098ccf142a34ac7c08a79237e04dc0a18b791846039c87f8b611fa23edc9fa80470aaa31cc6a781cb822611a2073c02517e6001c8c38bef102a28546958f8114f246fc09b814316f2284c6b28ccf178a160c14f804715f613ca06bc04f1196022c0278817142a005c384408b804a013c00388cb01162fcc5f780d716c22bac3b58819004a2fcc53c8a15142634ac6678c231f0246fc7e88fb7026e1c3c9fa8047178a216c34c820081af00945f78bf314f2124c35d8819142a34ac11e8f811656035c5e282010f9250f478440d79032286c4ff8a1519b2284c2c18db30bae4244336408b809e016e00b8025000e04c2027c025000e3b445a88a55168e2d343bb804f167a205421c8ef9142a284c326864f13a63364695893b1aca221c82c915b108e1bf437d82750bfe04dc09385730946241c48e88e7016a02cc1268b4122924694221836e809f001c5a68b4700b600240128b511df2205431d8a151426080469584a9009d016e0128493168e2d440038b4d0eee295435d8ecb102e18ec326864f142a274c695859900b62cdc1008b41102e284c6678fd1142a34ac4238a1b13fe03e46d9866d044e09c44c28e8880b700945a88b47000e2d343bb8817142a34ac4e985991426013e0128d65199e29545a88b4b0f922d046d9829f0966173a003c2d900b6001c0a8808b009e0024189817902de045c02f80250df20684114864504460d740cd8583099211bc62a885f141e039c3c3405b809e002400381790116016c1a381ca80b7009402780090116001c19d81a102f208a4322816f022e035c02d88930ce628ac6cf8caf0da5013e003804f03f90b6600381fc809f022c0038179009e0d1c0b781cb03b600940bc81a105aa067c1a381170ba209220e5c0250452067c0d0816f04460c4c3b2805f0335013e003808b009e05e202fd0ff00b619ca027c0250396054424981a1045205bc08b82230faa092437c864511f207ac97e805f0ed6445c0da813711fa22ac489804f2315017e40782d905b6017c3018f328413444c00d41cb804a06841148645022e006c06bd1130226066c1178632800f009437280d70396022c06b800711960822137d0ff16ed08260128b5114aa2d1459e86450872205453d8a15101633646958e870f2e16a4424878302ca09a42b940d7804a022c06b8bf327662f7c1048b4681af022c00380d704de005e40c8a1519b235dc6958291002e274c01782e6802f203400b426f8116001c40c8a150e12035e0128b51168a2cf43228819262e10e453d8a150f0234c440585890b0e336496d85a902ca128c58c4007800e035c4658b3e8397232c5a340d78116001c465802516a22d143228815142a035c44d417f8a4e2052003c007004a2efc0bf8b3e800f009404581cb000e2fcc9d98bdf0413488c40c8b7905722852003c08b000e206450a8d771a5633640e5826f2489001e04581cb000e206450a8cd91a5635dc104826f852209bca66801705cf1f3440c426f90322854406880f093908260128819143a27145098ccf1436278c50a8d7713a62a345fd8be90df2441c20c82091182269499286910316096c1fa92550c8e049a104c02505ae0b541048b8321fe2daa120c06d00cb1e2c6794007804a022c0e58819142a33646958d770482001c148801700ca444ca468892802f202c37e801680cb00946958c0f134a13a42c281131125001e01282410116206450a8d77299a1cac2498065004a2fa440c8a131aca333c9ee83d9179e283c0038db3053e11ca00bc6fb0142005a120c08b039608248898025101e203440c8a15093a3002104c0251032285416a880f101a284c24e93dd17d22f3c9e08db30989072e0128b51168a4c5c40c80d7804a2d443228a1d138a284c6679163142a34ac4248a1b13c633645a3878308d2096c52a87d50a4e2d048898b4908321d9c11391fd016d035643c81c3272e167a045c31d022e022c0a886f902f205bc104819f068e090406a960b0b0a1f7a06ac02502a21be40d082230d761f5406a85890b0e035c0e581e504de0b9c0f6870d0c9a06d2173c3850c9e26520e5ccd718d1035e01287d50d76088c0d080d50b0a160c0cd867b0b0e16242cd81cb21e2076c53580d70f061e0409b860511a6441c10989251d720c7c0c980fc81ab1be443494090b9a238461492a912da277c32689d10f06035465f8c6903ca1192120c6f902f2090440782e705d2338a120c6f902f2203c43489df197e25b43ea824114a60922120c02505b60b6440786f902f2068411186bb01ae0bbc1768df5205a1934515829108c90826045831d02a205e40b78117097e0cec00485f70412160c2c2819b0bda15b443a849708ee11ec087801924f60f1c0fe4209804a1be40b781a111c227443e88025034205e437c88e1131a02844e889a513be23f40048313092605bc3ea82090b4618bc01e81fc84131be411180d701aa)))) (q (q (ReplayFast.packedGroup 6 0x2dca0f9cd65199e162c34a8afb19520a7c507857082d30284003816903e62e3c0128b2b17de2fcc395881712663a8450a8a1316f218bc31a8d2b17be211c01e83771746022c5e2815f10f2070c22e87ca83e700945f98469165624cc1d041698142001c0b481f30e56165c40b8a1502860a0c10ccea10c82205c50a89d31faa18fc6958291036e245447b8127026e284c6118ccf143634fc4d08d7703d624340018293101614347db88fb048a02d434c91e31ae507ce01281690142301459a93730c1a205c41a880b101a300437e86fb142a172c4d08cf50432009440b8a13199e285449d8b3503e603a210cc0250a0a13e421b8617175a1a548898bce83e700941bc89a281d300940b28a8d036e049c487894904be0e2405a80e906e6217414d824c82d30284003859702d207cc3958817142a274c6bb802f0f061e0440b8a151a560ce40db891511ee284c6118ccf143634fc6bb8b1f000613f410341f3804a05a45cc4167804a56e2064c025151a059c064416981421cac0038597102e05a450a8a1b1426274c6bb8d3f199e308c01781f308d2050c3338f75040f1e0c40b8a151a560ce43c081b7122a0b0c0da88f7026e284c6118ccf143634fc6bb81eb000608fc5378fb7040e210c12284b50d32130a0f9c02516d6205c5098ccf18463edc27e872b1802149441d948a82d30c4c050872b000e165c40b8a151436284c4e98d2b1aee34fc667802f02d20ce423487830f02050c0db88f7122a3dd4001c1eb05260b0c11f8003043105a601288171426333c189816903e609a45f486890407187468641f3804a301440b8a130eea1cac0ee8bad15ae022c46241dd90f21d6401e8577240e47ea0b4c02526e6301440b8a1513a635dc017821b004a059c284862f0b2e1aec01e8bad25aa195c06489af04f219c20b3c16702d20bfa064c7f30cad02860508b37168e001c2cb80c9004a2d447658b19102e28546958777108e05a452a82471426333c7e88c23143627fc49d89d303ba1aec324916d1f7609a4121857312be09d47b48f6c83bb05a43bb8289101a1bf48ed80e711b624244a289a70ca201841268387076a07cc85740c98192487206ec3b51111032659d8025169a2d1c58c8817143634fc50a8d2b13a6284c0508b3714aa2d44395800701ba3a84423862f019218fc320803d167a022c5a085e50572099c13a922d1e1e080c38b8b39169608140ee84290f7a4ddc07185bc857306142b940dd804a2d1c58c88171abe028459b8a5516a2001c23487830f02037469882b904d22d1426382bf8d123c7215cc025169a1ef43ba8a1314aa2d443958879002e2cf404582b90702173a15cc185098d03760128b4d14262c6459b8a5516a21cac2cb862f10860324320803d036a2cf4466808b01ba061441d9210814302840038b4716322d2c012859716a2295408982479d961ddc40b8a151a56211c0b48c7309d6007431f8573102e286c69f89ff142a274c13a82bf0e2e1f8c123849b14fd035e4a78ef281432cec0128817142a34ac5a880a1168a3bcc06b8f9109e5035e012842f16a10286012881714262d345a8872b000e035c750862f007a2b5c05082a190f20d440e185fd272e1cb40ab8018851305a43888e8304ea0b7a050cb3d102e284c04580a083db0b2400c40d7804a2d3443c8b510e561dd423487bd002e2cf456b80a10116044a050c0bf1681022e6b28ccf0b164b2457d829f24160a842b840178aee1d643ff40078142009400b81a1022e05bc00381cf0eee022c0bc82290c8a211451581ed0512092448d8f2703d61dbc06b408b8116028605080170d99028600b8007014213cc18c40a1802e045c0bc8007004a002419d81cf0342088c18c82571b3e1a54084819a8117005c0fe8017022e05e400381cf011624944fd8a3701410a2601281a102de0e14ac0824881af07ac895914b0c05028601281a10eee05bc11180d703b60b548ed8fd10ed6039c1448a2b1e4e26440f681370862162405041ed870607b46894289852246fc09b40e7848a011c6be8a9081af00940d0816f0eee035c11180e71456264448d84f30ce60d4c63680cf051212545658e4503350a26327864d12362644793877718da47c424a859b05121c52073c02503424ef43d140d78b0a18ec78492e314563c9c4c880a10b4210cc24a8d130e220e0c37e86048117009400b81170342001c0e7817902de088c69591bf0eee211411e89d30b3235dc66c849d0a560a22043c5850995016e92d83c2802f016c59f801706862c8a00bc02500b62efc5da8b3f000e2eec00b8bb31d96205c31a8a15028613cc30a405b800e005c02d8b47119600945f993b317be20649118a150572185202dc007002e021c4658007002e016c043c02516a22d14a368b4c802f009400b86e48107172c269804f816a1a6c30f4017809e2e3c0278083010e406c00b4087804a013c5cc4083809e406c0128b51000e2d343bb804f1d96205c31d8a151a56376c1e8404f804a1aec003804f0116020c06b8a7917e62e8c5f78beb102a068c7559187142a286c5098cd91a56050c4ff8dff13c6333c7c091bf10ba06d403181b7026e065c45589bb12a6021c1df844309424fd425287af0099021e42e8197010e32ac14e87e10e6e1cec2358a930c761a8206bc08b009e001c46580d681070094003808b009e) (ReplayFast.packedGroup 6 0x19f45a08f1d0a620776031818b07f218a2014c095168a000c0088817142a274c6f38d2b005e00a48fe864b042a2ce2014cb450df2205c50a89d31a5604c45098ccf1436278c2988fb91461000e0178cf3000e165c008809516922f840ee8a7d1a561b5c1488fc1026e27c448988f31aee1f545968817143a27145098ccf143634fc40581eb0006462c4868a6f052619a4014884322c50776008809516922f8453e87d5102e28545098d2b02861b5c7e0829116f604dc4f884f3199e1a2431a8669098505560f98a1282631e0c42382750e21032640b8a13199e286c4f18a1501420e0490440a19a5648b437c92150e061d9c1b5806a812b0094008802f014204c440b8a15012a050c41d94a6812b004440b8a15000e02540a1848e812b205c50a8d2b0522274c6f38a13199e286c4f186bb0b2e21e40ee82070df24854381821b0f82025408082190eea3bd47508c67108e055416f81e505d603240da421b8bca34ac148818303761aac3b386f10672196210cc8790f821ffc400856f03d9081e40b8a15028620ec5bd41dd902e285450d8d3f1426333c4e98de703ba1be44f192150286086c50a89d31bce284c6b28ccf1436278c08986f90b16269416d841483bb1f542cb8b2d03d60a4c0898207043104c605085cf004a00445a4881714262c646118ed10142198c59b81311676001c2f2856d0f8202548664165aa6a01d204ac879012904c6012801116923b440038b4116762c6440b8a131846198c59b8d6502622b5c59e88e3047d04c658c8c230cc62cdc667887925fe33f440940d1901e0b8c14f841b03b209147da897f04fa135420f40a1805e00445a584690439025636c933b0aee0f3436c4083a5fe00f440991fb28161e3c16593f8805f00940088bfb0df22cd45a888170c1a285450d8a1313a635dc4f18ccf08324854036802f180a03448948d691a8e35cc0cb8786805f00945fd8b3526e632f42838b510faa268c0128a8d005e44642d8407f8bf21d642bb803d03ba47ec1458285100e1f140dd807e805f0dec5134011802200bc3ea80a123860f7c04a8083014200bc0988817142a34ac7c089d30faa470c00880070b2e1ddc76582831faa211c44b8385036a04dc4af81650512380402386910919059640b8a1513a634ac14180070b2e124c7b6883b189502560128083014200bc0988817142a34ac7c089d30faa001c2cb943d17c6224ca398fc10c9206d44af8bed102e284c667916d142a34ac7e08f81143a271450d8d3f13a62cbc0f582931eda517c2af86910845020e0988011005e028435d8113004a205c50a8d2b1f02274c3ea80070b2e50f4a2b889328e6225c28293a2809f00948488a8d21fe2dac16a91db14de23ec1228165026e194c90d4011805e02840038597002204c440b8c7301d228544e98d2b06723e0404a87771faa0074027812701062ca204ac817143a27145098ccf142a03a453c8bdf026e18d4344880926c2011c3eb93ba809f007404a4011826200bc3ea80110142001c085804f005e1f54008810b026203a40508817142a34ac7c083391426308c6678c73000e29e45958bed024e097c5e2815f0bca56bc1158b6115d6082c8ed822684bf333c2c58695141e097a074c77d0c7e3a82027c817142a34ac7c083390286284c6b28c23199e286c4ff89d318e61aec2cb87771d9602547ea863f026e049c489804f01d2020c1628b250fba057c2f295af008e08ac7db8b1a810725dc40b8a1513a63f545098ccf143634fc4d081eb121a0a4c96a880b101a1434041822681d31a5487a80e8809f205c50a8d2b0672274c7ea812712ee284c6678a1b1a7e26845978c3503d6243421682931016203428684d328be013c2e5426d9846333c1da8d0b10bd04c6012802f0faa04c2115c56d25a609b2074c58b0d2a2bec964822b1022283c72580470d621e1a064c4b51349004624986bb005e1f5405080070b2e470c00880951ab22de204ac817142a34ac7c08339143627fc4e98c730eee3b2c7ea863f036e04dc0da8915130e257c2b08f6d15221f8c0f58760802300945f9802f102e28544e980a1166a30049b98a13199e268449d8d770faa470c00385f90b2e0044306912b19ea202c40686fd0df610a42e580cf02ca16f431791fb04ce0e24074894309f223647b74011804a2a3424986bb0ef21dec32980c9101a203c16a80110e262dac20787c9012a185a0b4c14316d900be0178b8f005e001c0b480a10e56165c15081cb102e0a6c7508a151436284c50e8fc90c92192c4e98d3f199e27141c18fd5163e049c0f5829313de19a416742a1804a00bc0b482a104d20c02150c6bb0142001c2cb924503960a6e40b8ea1142a274c6958fd50522211c58f91d5112d01a62798b7e805f05a4050802f00d1097e6b28ccf053e32a49fa4069804a2cac5f9893307bd00be017826902d2028412f80071032285469581cb108a18bc6bb829b106a381c214880d00d10a6e2798c4a85132c847b642838dae4754594425f82d2052e012926e805f05a4050802f02d23062017c0070cb2165c01e8817142a34ac12f81cb108a205c50a8d2b0522274c6bb802f0d76052c7e48897086e044c61a425f804a205c5098ccf0cb200f456b9373004a21e432c81c305424a943968b6b0d0a1a8c5378fe300320ddc22e8b82847f1964150421b9076)) (q (ReplayFast.packedGroup 6 0x80c3ea83e51412080c0de80131dde033c0a68cdb1ebe0be454b8917199e24e47f5861127f62db21bec169040606f400987050faa21e41be8a5521062ce459e8817142a34ac1fd8b3f0c723c24936840f86fe0e043f843fb8bca3bbc2d991d9123e356c22a84ed04822d2a1bec169037a0df41fac337252a206c5098c2315ae41ec33180bf15550df60de816904061f541be83e580b20f7e52e8b710a86206a1bec8790026179477785b323b2247c0678d5b08aa13b41208b7d05ae0df466142418f121f043b993391e6d05a61208169248909060de80130ebe077c12043d98bda15dc43c8ff30dda07043a287a705921ca21e6c5f12b8638c424b43b78ea204e43c494e70bdd0ebe0a18a37124a0b5c1da87cf23b63ef43d84169903228540b48b3a872f21e43af85770f12077c39481bb0d460b2c39886f284071f7c101814a870f044c1c341df8f1208620dec35f037a077c1d78012837b06f41cb9244837b077c00981bd075f0bd45f141bd8faa0e5c1d781bd0972413a0dec397075e1a2400981df0ea220645098ccf1aca216c3d581bd211e3e544e741bd89562b5c2858751190e555487188b100ea17ac0de80ed1c6204b21d7c39702950eb62799294872f077c39587d5072e0e8440c439789e60e5a149c29317710e8631a8a1d138a284c667868910b6283c12d86c2872f004c0ef82f510320e1c77942f58272288c89c4203822613cc40c83871695077e13487b504d24b3c10181df04d24f8440c8a1519b2357c00987050faa191498b8d3905ea0e5c3b883f0872f28546958645109209e466c8d390e0a3f041cb42f590322854695864510924c5c13c8a13199e28744e2916304b6336469c8a1b13c634fc1348b1d22162ce47e087f10a0e4bd42d085a910160bd452d82c6872f1f543f885070b42161427942938a4e2f22141cb71252a149c5b9424184822d2a0efc35f03be20641348013049a059c009826903be20641268a131aca0a0c1498be117421c64279429380262064126883b169620645098ccf1436278c5fa9315165e0a4c2668fbb2996127c5e44293974e2f241fc868b07a90a0e00984530ebe3d245f1801304d2077c40c879d049b284c66794e114ba2dec5b98b1d10be283c6e28b7d0f123ba45b783f907961e1a0efc269146209a40ef820382ce0a0a0efc01303be20ec5f188190026077c101883b0e0a1f5450a8a13143a34ac66789c517ea4c545b28fbb0366089c4f484f31f220f9476685030f09080e189881909e6284c66786890c6a080a0efca5d16f62ddc58e8817142a284c50e8d2b199e27147e0931516fa1e247748b6f03be2d4c7dd81b31132091409b85590c45077e5be87891dd2077c6b6862a83bf0c4c40b8a13199e286c69f81df0526044c5098ccf0c6a10d499b4213842609321cad33702950e26332866100e90e1e3c58a14870b1fb437741eb8eea537a066d1fb0386209c99880750bce4e9445140518782070c413835107f5004e001801b0026000c0b78117019a06841be8edf03d60922009c00302de045c0d082230226092406681eb0286004c02888fd146e190442f885d1aae00bc34d917704890c66160831886bf09a43da4025804a0d7a1c1c0250e650dee012875c86f300943ad4015804a00521b7c0250d4d0d66012867e86a700943404349804a1ad21a1c025072d0cbe01289f8863f009444f405d804a017218ec02525a10c6e0129128852f009414b4317804a3d62180c0250c590bfe012835885e70094af142ef804a36d2176c025065d0bae012839485d300941ec42e7804a24aa16fc02527e50b6e0128620858b00946d342c3804a185215cc02523110a96012851285430094412429b804a2a9a148c02529190a2e0128eba851300949ee4285804a46a2141c025284d0206012808084eb009418d4273804a3d12131c02529dd097e012948a847f0094a60422b804a510a10ec02520ed086e0128a8c835f00940d741a5804a06920d0c0250341085e0128bac842b009434141d9804a0eba058c0250759025601287a4805f1e0c1db4003804a000c5f98b47103228545f68143074100a60898bec8007009404a801100062a9c7688817142a34ac0148bfb17ee050c00e84f3294d00a601280950006004440b8a13199e286c4f184190df248544ff8a151da22a9c0148263180a35cc42e8fef0d22089c0ec891112d200bc1b0878705aa351c4d282730b8100be01280950022000c76894270053009440b8a13199e286c4f18a1513a6379c6958aa702860a447e094a70a62205c5098ccf0d225752001c003167600945cc8817142a050c7984003805e000c0588028840f1e040c7c6491d4102c640b8a1502861be44e98d2b026200446f38a1d138a284c6678a1b13c6268404a80070b2e1c0c90a8419040e3f0429881b500c60734348818b1f76233447a896712fe217c0c9818f042a16fc058821b163a08742ca883b042e11a47aa8b0b082e457c238421d8b2218d4269861a8437203ca2e85ca8163025440b8011142a274c6f386f91a5604c40a187031426333c50d89e3242a10641038fc10a621a440c58fbb10be064c10a89a50162217c1d984f3043502c631a80b08437435c66d42159426333c42f8a1d138a1f5421a86c50c6a0a947b189ea840f205c50a8143259d079637c92150e062d144e98d2b0262) (q (ReplayFast.packedGroup 6 0x1764921823506fe0b8c9ed836c83af03345a481ad00be576c1cb8b4a837f004c43c8009062617cc59e81bf01c506f60d6887900be03345a08007037a06fe34286950cb24a920dec0cd000e2d2400981ad00be2d04004831301c62cf45a5808390f2020a0d6c35f00be03345a48b41168a58040098009062606b40718b3c835b1f540d68b47168a0eac5a0908302fe2cfa0d6d08314aa205450a8a1b142628746af89e3199e27140f24183942a050c0bec28316ed05ce144908f066e038c10b41658e322e820a0cb7329c22dbc071c3f907a9017e009805f01c605bc156801300120cec06a40e380be004c004833b01aa406a04ec3810139017e071816f0026002402f81fc81c7004c80d800921fe3bcc066c8cb002502e669591fd1f7214c202cc635176501465fa8a8117922d945d38b2f0796206a009c0b90406014402c801305ea006c03687d50a9a2ee205cc0e300b2014405c820303fa1cac00987d5249228545098ccf1aca03348478afb09a23ed2066c1f3019903fe96b908e81c7004c0de8059013321e40e18351272e038c04c854e81c71d443e280190e9255542b7821f09061ffc35e87a701be036a028c0b9002601640de805101c607dc2558ad7028206e407f41418a161d443e285fd1e0206fc3d38c5b00ea547c14088b10dc215ea071c051002602e402c81bd0ea212ac2fe86130dd244d433b86bd0e7a038c0dc937c80a3016400980b9040601440de412d8f4e0592081c9cb15f6307c5b9405180a20edc1b740ff812e12ac3a88ad72be617f43a88c5b01fe06a42f340e583be0dba05cc013037a016405c81030d56025c3a88d490be206e4083852d0bc2039456b81d7025a4104767817d070a1bc2081c0130ea2321c3e280190a9632dc814886729f6004c3a881030f32115c874410380261d4440184211dc502e63a88c870172025c3e540ff8ea244d424887f481731d44643801929f61f14309855702050196811885a80a317cc0b98ad700a1016602c8065058101ee5c88b89082a2e12032c0651bda0162032c059040606f4009806521062d2403d8b41082a02e459e407b837a01ec07f9082819b29b43678bae80a306ec43c8051104e0ca40664065840601940a080591032284c6b2883b17ea2f2434a883e82e721e42fe80510386209c56b9331019a11743cd82cb074e00620a0c059040606f40a0807b878a01ec35581bb10f217c408384bb0de206b42ba817306a501ee35581bb10f2179403d86f121d6460a0a0c05902ce016407fc1bd10f217c40e1811b05921174a158377056a214a032c1bd10f201641b0820300261d7c2f980ff04360cdc8278065211e1a54036878903be12bc0c1907b0f56206c50a8a1b13c647246f5814103b318bc01e40ff837a004c02c8203017302e40de814d002621e407f8819142a34ac7848775095e20ecb0c40ff8be621e45d78bb90d2a1e2451f84ae817301943af81df0be6124c43c8bb9103228545098d2b199e3c243ba888b0a3101963af887907b20234032933107d64bba032c87925fe070c22e874480b301640fe80590ce606840b78143133605440328203037a02e40cf81e10342050c49282d70482054205cc1bb10f219cc0d0816f0286249416b8151002617cc01e92ff070606a40d582492172076c1a880db080605f40ec40598172491405c8b3b00b22db405cc065040606f400987050faa02e452a908316922ce407f8b3f0c7605a45a0814d167a18e4128cea1081e34c20a6c1bb10f215dc0a641698b0a18ec1fe881925ae11bc50a858f1a4d03fe5a480130be62cf420a88171682284c2f2856d18462cdc3318b18817301940de8203002603fc02c83370172085c20a8549211d02e605c8059209e0cdc10d81bb10f215dc0a6908f007a18bc0368789095e41ec3d5867519ee2aac067810506a2036a05cc1bb10f21aec2cb85f300b20cdc10b8415211e0c7c35586f123f60b2c05c8377103a177205cc217082a423c56b80b920f503fe3ea929501fe0f7a0a6c6ab0bda1bd207fd29516f606ec43c80130be60f9440b86ab0bca28543788d2b0c5e47ec07f884880cb019433981fd002606f4101816f029a067c0d081431336249416b815102d205e439a819b0483092456b90b9017e076a0b4c013037a080c0b7814d033e06840a1899b02a205a40f0c8e3033505a60de88790026080c0a68169003619bc3d391fb0bca21e43e087f70ade1b2400c8251018e176a0b4c5e51dde16cc8ec891f08aa122c2768241003505363af81fd03be006a032c203037a01940a6816881730b5c10d80bf1556198c4928d77127643b479a82f91ed6078409f80b9255905a69228337042e205c5098d6511c60fd4847414d80ca05343178203037a004c38287d502d229545a48b39167a3a8440b8d310eea284c59d837f07022d2c3f88c231aca21e43e0863911c62cfc5a08b1923f6198c3fb8b370d9243ca0b4c14d0c5e080c0de8f6500b218bc3ea8b7b07be47ec69880ff85960ddc43c81c320f2101458e83510766336c07f4065837a004c03292450ebe077c0364065837a053431780651eca004c3af81df1695019602c801316da1d7c0ef8064829b080c0b4814d07f62d2459e837d16810fee1fd8417866e423c10b84159b06238a1fdc05907cb2dec5b98b6f06fb2664471414d86fa2cec1be924506fa) (ReplayFast.packedGroup 6 0x3b4c44781d3048a233c0b7813717661df42558845174214142808855094e08e411982fb20da3ae2041c819142a35dc0158a1d138a284c6118ccf143627fc6958011010612ac0c780cd0325020e5098c23199e28546958083019a047e5ad852716b104760768819142a050c5098d6506a204745bb8bc31b3e03d472584f2823b001400181af01da004440c811d142a050c08f817b14ba06b20bdc79d1031047e0028299010504761a884ab0eaa060c1e08d9f0a9e30acaba86bd02f6111c08f811d0ace31ea0d6d4e1091a2dba076c26901da002446592dc81db09a40768b39163200145a68817143a27145098ccf143627fc50a8d2b168a2954001801121fe0f3c59b8b3d1fa23eec2af8f69005a192c8cf8d30819b3f447db80cc832f11fc3aa8e3d087e178a076c2691032000c0088a151436284c50e8d2b1aee27fc6678c23138a03b401583cf031e3e040c98fd11f6e3b4c0668b77002613ca0c9cb5f16362d5c2af838f0c7a42440cb80cc831f00145f28b6716623f0416a88991f7644b41678649011e458c16340ed9426333c50d89ff142a34ac002800321fe09bc1968b1d14ba448c5b7855f091a424434880cd9f023f04016d16d048a48bc09b401398e603a43fd40038006059c00180050439000e0018b4b1076000c59c80030026295401684eb102900b6001921c800f19ec93b40039196000c4a780cc8007063c0c98003178e1a546b98005203220ec0664003832603341b080030e0a004c00386bb01da063a015c02b005a23ec52c40ed902e2854695833901d23e045098ccf1436278c69f89ff134235dc3d68d692bba31cc42d819714da04dc09381b7036a253412288d912ee23bc7e8889d04220a7407684b50e6e07c440686ff05ee0bec26988431edd055e3d6885b032e25340ab83bf053a533c16c41938026064c0c781ad16c60b5440b80e918e60e7c50a8a131a56333c6118f811fa23edc43041ad800e03340c7819306c2004c35d8817142a34ac19c8f811426333c6bb80e90f5a31cc42d869b035a0b540d98ca50ff506b640b8a13199e286c4f18d3f13fe296458d8137129a03b20c9d0ff0199063e27980cc82df3e048df823d026d055e0cb894d136a1ea41df40cd819a004c5a5881714aa2ce4080c4eb022503360098007102e285450d8a131a5635dc0a189ff1a7e278c6678c231f02174c5bd8b1d019a0ce407481370202336c5a9820f07523ae40c98a8f04160912080c0e9026e253435d831301db1eb46b48d730d360efc60e820d05b21cfc24c873a819b0e1c40b40b38bfa070c03fc38d04f5004e0028b4d1be2004a02dc69f0772217a003c00700b62aac84188cb000641ec0028337102e286c4f1927f00da1e4416a8a131846083c19180f50752064c6678a151aee410c10d831b262a3f446b98f8b1cf21cec122868505121bfc230827d0bc202cc2fa88fb02b2438202dc005000e420c465831b043a35cc87f8288800f001c004800500b62d1453a8fa517c22f945af8b2925f235cc40b8d6905aa226415d81971436284c1dd839f13c6333c39d8655082603a42a9405b8012001402d8a5523422d2459b8b4d16323f3c6b990171ad2083c348868f142a286c50e83bb0486091469589ff13c627144b38ab70aba0f0c09b855f0c96469a02dc00900fe03343d68fcf00b503365b18b2d05aa205c105839f142622646678fbb22da21843be818e80b7002440b87ad1ad2285450d8a13143a35cc69589ff13c6333c4e286910d1e3f047c0855d0bbe0b3c0318cab053a25a402d409992ce0f0a03fc009000a2fdc5428b671662205c16a820f0752285450d8a13143a22641cf83bd077634ac4f18ccf138a19541638245011e04da009cb7f12662cc2003c00504d2004c4658b49169a2ce487f800680270014134831300262d1453a8fa517c22f941378b291ae6205c6b48bc30d3e285450d8a130d3a1e1c69589ff1a7e278c6679091041a1cfc7c08deb0e7612642e4839f05b1004e002807f21fe004c33e83e11691020e5098ccf000a0a149eb841c8027001487f8819142a34ac7e08a13199e004c7c0808327b25752041c8191426333c8b68a1d138a286c4f189ff0f5a3aac7e7855d0d2229b459282cf00c6424410689690abe0f0a009c0051032284c667801280ff0014196910b0f5a35a47e783b321ae354a02fcf210b423dbc20884d280274f5caea40078cfa3aaa002c013000a1b34009901b000b004c004805f010621e419d80990386001c9cb807f0bfa209c56b813502ae03b43e2801900ea15bc16587f70dee001483c408386be004c4658b45210609a459c879d1029017e066816f00260ab402f80cd0336004c19d8009035a020c0808ad7037a05440cf801b02f205bc0df899b0e6a044a0dfc22303421f540a186cf0f4506f643c81c3272e17f44138157026a0064076856f2ada1e9c13241018026002419d81ad0106033400d875f0c0e00f42f981c303be0e5c0828383025e3a449df4083835a070c066801300120cec00385fd01062b5c080801b02ae04d410c80ed1de9020e041801a819b004c80d80cd2106017c5a08b4914aa06b435d801300120c4c3ea8129037a06fc2548b3f102a0bf42378a151436284c66c8d2b127637fc4f18ccf1aca4d54279829f1672573412288db03ae1a1497f8b3d08d64bec368853f026e))))) (q (q (q (ReplayFast.packedGroup 6 0x28744e28a13199e286c4f18a151a56336422d8b7b16e22ddc1318b790faa106498693151a6202dc12d822680d301a403f8337252a425483d80831556097c6cc40838bca205c0558083248902ae5098ccf1436278c19b831b1b5213c442d408390f2000c2f295bd0ada020ca0583c70d52247ca378acf0cd607d4a094083800605d41a585e52b7a4cfc9e8807306422b3c159874480ff205c50a89d300d202ac041807e8157009c40b8a1513a6379c5098c23199e01a42df80ab019613ac009800b16c62bdc16e8c1f0d32039e89685708197000c059c1c708b502ae50a89d300fd020e5b68a61172203245c7400b802603245b094af076a002a03fc5e50cb216cc214811308d23cf49d740698b7e009c0318069102e28544e98de71426308c6678a1b13c601fc5f58b2b0cc62d8203fcd2b245a01ac5f08b6315ee081c8fe8fb905ba44b434787fa80d734ac91680b91652198c5af40698006205c50a89d31bce284c6678a1b13c62dec5a98b1d16ee2de450c8fbb262a1d9c3258d3106ee40c45b64063a52a410c555825f102e28545098ccf184621747dc800a80c305747b5405f96f629745a98b7716f21be440b8a151436284c6af89d31a56278c6678131242a3eec3b3864b11260afc089404f87660cc2026c6350db500860108db6804f000c29e8de08043274c6f381131e7a2fb469589d317ea2f8c09880b880230b94001c0110042009c001901b102e28540a18b6d1076000c5c9402780064912010c0031675007e24186bc800b1df42ad8f728007001400183188023001418c40098c6a57f2001c0050006059c10e40038022007c002802114aa2d345a08003167e205450a8cd91a5646fc02f8f0924da13ac0b84003800a2d3452a8009009a000c0598b39102a13ac0274003809a17f40e1833b00062b5c099881501ea284c6b28e4b2439000e5a3804d038604a40028b4d14aa000c004833b004e2ce46cf932f0a9e09ec10f93310d7a113c26c9528804f000c026833b001201a434a858b09261ddc2cb891d00c627ec51b888f00b64b24073895d00d628ac5128f2712ae01840138641224d018603081e8804f04dc31f84fb06d2314c013861680d700142c088470c7e163a031c003009a0cec004806909261ddc2cb86bb000a274c695922d0b02190431f813700c614d44c389610a4615847b6836b046e4b2475f87e280d3196429a80478d1a15ac628402191960042009c3b900d50046002805f002229540108b4c8023017c00f80830022004c52c80468023020c002805f009a070c00f8011103228546958f8100d209ec1bb926d1ef101a60028819142a34ac19c8a13199e470c6a98a5d0d2a283c034401186a201340e180030022001425585fd15ae04cc40b80f51426359403f80051c96354a041c05f0006007c002872b1796055440b4069800a354ca0a940f0cd9017e279804f800a044c3ec4047902e004c0748a1514262d6c6958ccf1aca162c7c0833913960a7c09b804680574d54336401f809a000c00f893d00110086027881880270b5440b839f142a284c6958d77199e308c7c0802b0025007e010800300220134034805f14aa205c0748a1509d634ac59c801f167e161431d8f0924da1824263405f80d2008404180050156470c40b80e918e628545098d2b1aee333c6118f81067200ac02f80139fa23edc009405f9a560ce46bb802b1f02073446f806312fe268466c8b590b0a18ec936805f1cd102ae02685f100060044002815f00fa1e54133828f003e470c5a98cdb14ba205c1cf8a130026333c61191da80d3020c2df881700d22c6459b818507a101a60418005009a000c10085f110ea125c2438795102e28546bb802b1426308c6678a1b1bfe27fc69581c300d20a3c07a80212386061c2798fb71d722dbc58e941502de011c122885b0f76396411987e080d319ec2f886591dc220ac3774021800a020c5b3806900060044026832d01da007e2f881c30956057c03e838d15ae0d3c3ca806f049e025c1ba801f0042032c05540ed8a9a2eea034c005169a16fc02686bb075e01a2041c003127a0132027c4eb1461013600180ed001200440418aab000a49fc8219083009a423c144881914262874667932b138a45b47e8824312ce013c10b8dd902c61e7a027d08f0e56124c255904f069237a4aa3404d8b7e001400180ed0012020c555927f2086420c395817b042e205418b8a1b142628746ff8ccf138a45b47e88fbb048622ac4b38475009a013c3448e811bb218dc3cf404fa086284c6678fbb22da3f4412188d5048a308c50d89ff142a35dc66c85bf0306413c169804f187a058407e81e2809f4a548b6821b07e6190c0f3804e830717ac13683ac82f70f3c008411da052065c3d58d7481db020c821800524fe03b410b8815143a27145098ccf143627fc18b916d183a0474847828902c6366c6ec8189058d047600290ff043903b604190831196000c04190430022448c2558755211e1d5c82740d79f22211431d8bb2819b34e4534408381ae232c07680050006004440c8a151436284c50e8d5f1a5627fc66789c5010629545a28b4d0cfa2d0478e8a0f0a4e2cfc2558b3d1bb2062c016877f108e09c471a408381da001440c8a131846333c50d8dff13fe28546bb8d2b0006004408e802b01062f945af8b2917863e0416a8fd11f6e) (ReplayFast.packedGroup 6 0x57346118a151a562f8c8fe806081f3000c9a295ec81d30c2400140ab97c22bdc5b18fb9015501867dc9315048a236c48480610cc62d92065c0cb01a2039e3cc800300e20ac4a02853d006e3d4c36a84db0e4e008c46889710911034600193452bee22b2065c0030ebe1c2a026c01100990326001834b200222b43d3807308aa386c48186e906de138421e874128164cfa060c07f001502ae34782dd01ce307a030ca131846285449d8d2b292a2c6c92182dd076a2b7c1b99259042500a6008800b102e00a450a8b7319b234ac0558b7107fa0184359817124d901865b988171426333c055940f1aca2dc414f8a151a5633649aa83fd0506286c4f189ff14ba2dec02f8b7f1ad2018425681371fa2055a02fc00316e228546958b7319b24d541418b771426359452e8b7b00be2c74133873116fa0e5c5b7948307961a145a98175253502ae5b98b7b1426333c06080ab2bba0f942f98b7e815702ac00140c196f65384755824d16fd00a652e8817142a3364695802916e236dc31d926d1e12161413c81430a0e3baa05cc0030167208493040298006002c0598b770bca56f49b1802901722df40ac90be8173000c039839b03f61e9c1658b7d1ada095405bc091282d00a601480028167004440b8d5f14ba01346db407f80060d5c2f590b080c31eb4975405f802228546958a5d0ae6211c38287d50fe100a6229952716f9002e014924500522e3c0148b910052002c37c8817142a286c50989d31a56278c6678de70262017c5b68b8900b614c48e58b8680bf000c01488171426333c37c8a1b13c628544e98d2b0262379c005805f01722e2402d8531070234c431782611719017e0148b6c805744c437c89e3273a0b8c14f93012b9a21bc06840298052425419b86f90016423c94a8817142a286c50989a113c6333c90a802b00be105c2c5869525922bec4d2831b03b20da202fc029029500ae8479295199e016c19b95cd1aca425437c821b051201b4089858b1f6a4284898846d018100a6014802b17d62de45b082dd076a0ea4595402b8052002c01580b70056017c014800b0df2205c50a8a1b1426274c66c8d2b13c6333c6f381310832032403f402b80be00a4005802b14fa2dec5b18bc7176e03e416e83b51032149c07b8881142500ae02f802900161be440b8a151436284c4e98cd91a5624ec4f18ccf1bce04c420c921500561aec03f806300b61d9c1c091cb109201845ac407f96e62d4ca078b7101f20712015c8171426333c50d89e3083228544e986f91a5604c46f38cd9001601fc05c802a80bf00a4005805f016602de5bd8b6310fe2f1a059c003001600a402f80b7102e28544e98de7019202ca05bc0111032284c6af8ccf105a20a442c8af72b9212dc31a83f080bf000c02f80ab8cb20982031c0ed16b5017e014800b00be20645098ccf0c4e20645098ccf142a34ac9168a1b13c612dc08980b917c500a6005806317d62de45e28a7901562ed40b480288157002c03180ab00062fac5e28415174602dc34a834b200235cc3d58bed03463bd443c81750fee47ec01e40b780222f1434a8a7917be18d440c8d5f07e102ae01480638016018c055857f178e29f440b8a1309d607ca055c817142a274c6f38063102e285469589d30df204c450d89e31426333c05c870301d100ae5e18bb3246600aa031c3130016116c5bd8a5d16e61f5437c8817142a286c5098a1d1abe274c66c8d2b0e06278c66789c5026210649ce806300d2503c0158b7080d3071c001406396e629745bb94e11b363c740ee87868017018c0558b8f00c602ac5c880b700c602ac5b685bf102e285450d8a1313a634ac4f18ccf1846379c916800b017203b45aa4063816e01a42df8337252a4254031904f15561be435d82dd102e285450989a50b0a03b2055c0b70b7e02ac35d80cb17d62de453c8b61103228545098ccf1846002c076c3b505ba333c61180ed1fc5032e05586bb016e01a42df80cb14fa2dec5db8819142a284c09484eb0d9d04a65bd8b63076a0b746678c2315ee03b68968d5701d9032e05586bb016e01a42df86f90392205c50a8a1b1426274c38189e3199e308c6f38419242a0554064815d01961d0c1da89f281971aec40b8a1513a6379c38180c90252032a0aecb59290a0b7445f41558022274c37c8d2b0262379c66c80ab00d2116c5b8814302523a84423864f0ae5050e008926d0622498a094c469000619ec43c81c306ae17c437186f081db476c2a940b781da02dc9228003212a0cdc40b8a13199e03f418d8895195903b60768b8f01da2e4405b86bb102e28544e987031bce03a45b680ed800602dc35d85bf01da2fac5bc8a79102e286c50989e3199e573407e8bef034613ac6b4885b07660ee41f7933e81db02dc0768b7b14fa205c07e8bf709d6001a07ec0030696035207dc00302ea21e41a586bf0eea11a43e0880481db205c50a89d31bce02dc35d870301d2000c1a580d508b503a606481cb0197205c50a89d30df234ac0988a131d42211c5858381112e10cc09385990b5502de03480ab066e4254821904f0982052a055c011102e28544e98de71a56357c03480ab17be4ecc1f880fb112502ae40b8a1513a6379c5098a1b13c634ac034807f01560a2c5f08bb70faa4c5c45e81ca815734ac9168ccf0172032478b4083a8160cc203fc011102e)) (q (ReplayFast.packedGroup 6 0x2543ba88171d42285431d89d328e6063c0da40958006011c0c180070226003400180950eaa1dd41a59575054a42cc40c8a151a56211c1bb804a836b06d45b841bda7da224a0d9cb71162e3c220bdcd5f009a2ddc2758be48003055c2758001215d011e0018183000e00341ab8f530a6a063c0bd81b308d2011c40b8ea10c762df453481b589d62eea0d9c0030eaa55bc7c18722808f000c006800706ae14d40c1818f08d23a84317804727d906b633c91dc82f7026c003818322464b4c40c8399142a3364081811302f6065c750863b09d62dc20cbc4eb162d063e00183570a6a11f47a984ab206237841bb839b21f62b9c0b441838306063a0c9ce650005062640c8a1519b206220c7cb930306001c3ea872b222620645098113031707cc5c441898b422e1a0a4c7310d460522030c0611031061e214823e823f047c5af418580061d641a59575223e112427f8479008a17ea0c1c003000e15a4006417b99b2040c3678bba82e318bc449416f84c2000a0b4c8171a5a515a0b3ce19000501262c2804882c729745bf8b71237e050a09fc00301de374c8344131a95a18d45c640e380060d346f084ef01de07e418e9237010f16ec22686bc80f7000c0ae800c80df000c0778de109de0a1c9ae4061942a34ac06b400b80060d5c18040078016001c922400b801601840038b6d14c22e5427588168017001c5c8800700163d7c5b68a3316a9002e0038b91000e2e4c3ea8061000e002c382806f16da29845c382ef0b0a34c4750881706fe0e0450a8a131abe1fc4667826b151e004cae6813f06ce021c121406f80161e24774800300c2001c005859300f501860898b93000f001c19b80e300c20c6c93f8d69101235cc12f90430d2a05348474061800e4a5419b907b00de001c07187d50016018409880fd02ba105a098d04f0d8e410a030c003038e001c83d80e3252a0cdc821868900c22aac3318e731fc5018600380e320861a2400580c9211e01842c5881f1c9209ca072d0d70511038e003814a80df2aac67d866280a3000c1a5900101ca22b2014c00303860d5c2f88132800f00a4003805100de038c40c8a1302ae333c1da883881c701bc0718051000e00a400581311032285466c810309d62fdc5e58169177504c6001834b200222b40729019102e35cc5fe869514da13aa072c0730f26182c072406f822600a402882f101c6014409881c11032284c6678113000601bc1a58a4907662c0c9a8933e8263000c0058029000e01440718131115a13d440b8a15142633646958103022605166678bfd1772292488891cb06d636cc5e441318afa000a072c00302b256fa071c051000e00a440c8a13199e50dc1da80e302c620b419f8fa481c74aaca5440a5a7be4f649eb87a117c50146003802900161c143ea805102ce03941f480e3103228545098cd91a56308c08181310c76472c784926d014a1682071c0e3025b4ae400140e38006004440b8a13199e285466c816702ba05d41a5831310f21e9c456812d0a364a6c342885b10be1eac1d987ff0e3a0c34067926306aa2edc0718b9a825b000c45687a7102e285466c8103142635940b3815d0e0a386c44684f50faa025c3178250820722d45344097800605d41a5929b0a4213842a2940b0c1e025c022935881cb000c00588191426333c0b781030f5604b40e0839d01e219bc97485bb089a04340a280e4825b000c43c87a702e211549a2812d00ea0434165825506dd05c600187a71c361c9c0fd91fb00ea16ec2ba80910a4213841b7416f800621e41a5817520021e9c45684550cd6386c2dd852101221364393940b060a100c20081bb03d9059e40c8a151426357c66c8ccf1aca20a441683b510b205bc0b3815d07d254dca5f8d39009905be5af8a590099059e001834b200209da030c003069640044e64051800e059c0308050821b000c22a844d0e3a02da056c10d000501860b38029102e284c03088791846333c00584930be60e5c2bb8131015a1eac44585510eea1e9c1648ea10382197ca3f876d10a10146089805080c3001c40b8a13199e059c31380610051059e00188171426333c005816310f205d40b387a7115a196c94d86850d1a1a8c42d940b00321eac16482b3055e0ada0b3c00310f20d2c03881c10cbe4f44396940a82c7001c00580c1102e044c1498be282c3000c1a592f7088a1e9c456872108961a1a0aec00306961d7c39240c180060d2c80088ad08aa02ae3308ff8800f16fc01488171426333c003801301560304153815794b213ac5b340c18052205c5098ccf000e02ac0a680c082ab0dfc3f8414d80064d2c86640c181820ecc86b83b529521a245af40c190ba34347d240ab800e030440b8a13184628546958cd90052002c38287d5015603f409891cb0c7649b4784858506fe027c1c88eea82632edca42934681971d7c0a681de81671f5440b8a13199e004c2df82a714b20bf45ac40ab942a34ac66c85bf0156284c6678013067e0a9c5af40ab800602ac5dc926d06ee02ca055c0d70eea000c1a586eb280a14f43df83dd0611001e40b8a13005216fc05586bb01da001caae40ab902e284c66780290156032c0898e628253000c1a5806f073a5194af540cb80061bac1d98113149102ae06088171426308c667802900161f5406580ab0182002c01480cb00c3044c40b8a13199e) (q (ReplayFast.packedGroup 6 0x472c0a68bc9281a016c25640b9942a34ac66c80c724da0ddc05c400f801e009405988190222284c667811317c62df45b28dbf1f720a9a007c0250002001c05988190222284c6678a151a56357c089800f0305044650a8cd9018e31fc0bd400f80060d2c29a809b1ea606bc09488ad00e6044c5f18b7d28d23ee41bb8843001e498418495eb0d1607e408a812506e22f22059c00102be02ca048c0031c361c84393952723f616ec2d98091114a0c0c18284e10221057e00183570bfa42c2098c0030b7616dc38e8c6082231b9c11d40b38166009440b80b782f60cfc53a40b3800602cc0128001000e205c50981111d422854695884706ee18bc0988003021a1474226871f016d04367fc80028167000c0128001000e205c50981111d422854695884706ee18bc059810d026307e4240410d800604347fc41118006333c3ba8113016604440fc8e1b08aa505c630942f17c63fc45b2868b179209b45be411180061dd4086872703f602ac5f18ff10d162f2408883890b7504460018091114a137c2bc40ab800606bc09480ab115902ce00187230e4207ec030c45510f9009600380470002044401f802506de000c05987a7073a1d440c9873115ae062a012c00700021d4408887d50e56206450a8cd9004a0164030813100931dd402440258222206450a8d2b02be0094422415f808e044400380010ea2206450a8cd9007e1dd43908015030d04460038063000102ce3a88721276e02ca012c001008e001c5098c23199e098c07b82df15be256c60f4015800603dc3a88721276e235c64381110a2e094c8718025002a1a942444149835217ea07bc00306962b5c3a881610a6a321c12540b38ea21c840c988790e5e1a8c0dd81492b6a01d2045c03f06dd018e001850b268a1d440c9807501e24ac201fc751032604e41d188c2800300045c9800108d200fc75088170116018c31d80c680c700fc000808b008e205c50a8d2b142606f435d816913a62df423494731d4218bc1bb80070e5602cc0858063017f000c1a585351ea6151c346848927fe0c2a059c6bb0b7e03b40a68b64811705bc01f800102d2205c50a89d316fa11a4a39837701161aec04a815f17da03dc5b2408b811600fc40b8a13199e00040b4837717922f8c34580951fe1022e2cb803f0002011c0b48817142a274c5be837f08d251cc750862f000e022c35d85e5112e042cae285b309ea1162045c00108d200fc40b8a1513a634ac5be94731426308c667816906ee02540458fe517c6010e9418146807f00fc0008b92807f05ac3ea8001008e001c3958043102e284c059803f0c76062201fc16b0002205c5be8a131846333c00380430c5e1f543958291017e00fa0c5c00310f20d5c47681c305920b2c39684030032069c351812b253603ac8d940bf80060d2c0ba929b0d461a3472d40b38002011c5be800702d6010c56b84690316018405f80b2831718bc14883cd0cf60a320c1c2911d4105be000836e82d71f540afc00108d2206c5098c23199e3f245be8377012a022e000808a821f40c4001409589de000a045c0070e5600fe04a8b648003011c000803f0226001c40b8a151a5652b4317863b018e02144e98a130e56022c0c784eb03062c72045cba901162f2a063ca69036902169c58002807f0004089803f102e284c3ea80070e56062a01fc1130002205c50a803f0faa29843678b86807f00042588047000e043c00187bd0bca057cade856d1dea1ce424280852672031c01f410f8002205c3ea8113000e1cac1d08b8c800300040b5816f000e205c50a8d2b02261cac08781b282d705bc40b8a131846333c089816b023a000c40b8a151a56274c0c78197108e0ddc818418f999a51ca0c1c01114ba091c5bc416b800605bc023810b000e0d2caba80ef20d1043e50a8cd9020613ac0b54001800e05bc023810b021e205c50a8d2b022600040c181b2821f000c1a59575182234243a9818f021d0006003816f008e042c40b8a131846333c0898597037e04740088817000229745bc8247163906fe001834b2aea304483487530122063e3e388668307205c5098c23199e044c08e80019426308c000411d800e1cac08e8b7e82df05bc00387d50226011c395818307d2206c50981f303122e741f38bc483132e6c0458bae830701a40b78047000e1f54089872b102e284c1d08bc301162e820b7c1130faa001c005804702de205c50a8a1319b2333c61181830b0a18ec0c4863b0b0a205c5098c23199e285466c87d50e5602545ab8c4716c106265b78c4716f1060e003872b16e202545ac416f8006002c3ea811306960354003872b102e285466c80590262161404f82fc82630e845d940598c760162031cc23199e018c02d811d111e12cc5da8b5901ef0b7407b411d812a2d9a06ec00306ae17c40e1939b005102a600186eb1c66087c05480e12399025616e80dc808f011c5c98007012a12ac0238113023a0fa440c8a151a560bbc42287752ade10a40c4411d8226001c04a8755095611fc814874d25a604743f78dc10eea4994030411d800e047404ac0950262060c0238817142a34ac17794ac826302540c18047102e285469594ad0c5e05bc0984095933a011e003818f095602540238775030620640308a15109e33646958103037e21120c7c003031e00320dfc63b0369063e0038183008e) (ReplayFast.packedGroup 6 0x342410f808f0d79024e367804d1765023e2418d2b0a461394213845f022613d45be858f2971003e001803500020cec800800f0a1622b2007c035010e00040478289001e4f02047c0030676400429a8f5301de13bc6f0906906ee0c9440a821f2846285419a8d2b07c601744234087806a000419d807b800643547a98e3302120ecc9e0868526cd00d60008035181200d49228035007a01645c487d50a822e4c08982fd170d0166071805880bf021c0954059800600042778de1063a08ac077833b149e008c049403d800600dc15886eb00460f4c7ab8306805700ac8504035806a000401e804f95560d0483d403d800600d419b800106764a5401e8217009e21e40e381c3029a01e48279397211e0ba4471899b133e01b44e98cd913c641ec02c8791025a22b4039807b1e92386c02f825d044a1fac151407b800610a422585a5019e036c9ad86bc80bf000c70d809680b3085c19b82b9045a0b12027c003062600d4000833b252a00f482181730dd60ecc1ca403d80060cdc10d800d02ba0c4c83d90950df2013c0e381c309ae4bfc01e8079209e423c17486850c5e1ae402c899b13be1a4c05e8e4b204a03d42ec80db031a033c8154059802233644d089a51c86250417182e10185013e0018337212a1be400683132086013c82780810982285450d8a1313c6333c45d9315211e0a242628d9a809f000c006802720623784144839b21f6013c9e0403580061f5401a805f011e016400681c700f501660018035011e017c3ea81c700b201ee40a8a15142633646b2810305fa2edc5d788e31735016604780350006071c01e807b038621e448c868500020cec05080590006071c1c1862f10f20cec0e1877500ba02b428880b308060f243e087f90ee502ce001837707b63ad43d5877307464cfa056c003038e0e0c4b540a1919241e407d8de4811f000c01a887900020cec050800d03862b5c02bc08f20f2101c1bb93450766015c2ba8440811f000c16482cb011e1cc40c594c925350286000833b006a01e6001817510f2070c9cb808f0de6196c398934500f1023e346885080bf000c01a887900020cec02f800d0be2070c56b806b8266041c08d82c90812101c1bb93450766015c429405f829a00d202cc815142a286c50989d31a56278c6678de7108a3c243208b71176a02845db40358006016402f800d01821f5402c805f006a1c140008815142a34ac0648a1d138a133c5098ccf1f7247f431395cd262a0b1c047833b00d6044c062406b800603bc18681fb0712000c098830b073a02b201ac001102a284c66786271846286c4f18a1513a6133c01a8de7068201ac5b040358006003440a8a13199e286c4f18dff01662f845ef8b5f2b922f0c5d0803508323d8429b859c8167000c0088a13199e189c98a8a1d138a285449d8d2b13a600040068de7016647f4ae68fb9044e0b1c497808f068a0b3c16e83b524b102ce00094e116e605045b793c1062a3d8a02fc05900be02cc0ae80c1902a284c6b2833f02ca2f82059c815142a286c5098d5f13a6278c6678de7009a34ac5ef8b77013a02ca02fc00300b2039c060815d102a092c56b87050faa111408988ad09ea017c5f180c5942a33640818d2b23fa03fc34594bb018903fe5098ccf28ce1072076d22d0a61039e40a8021942a286c4f18a13199e008206ec00328163f842fd927b0d79031e0898a151a5606f202cc00100b22054064833f018d0326594834116bd031e02c800102265242062c84502aa212205fca13199e10747f182de80b31f5405f80c5019201640018001067614f474f8308818b000c40a8a1513a6379c01386eb0d9e0ecc99b8bb2817f000c01394050a7a06b440a8a151a56044c0de80e7282502ce0508be08117044c0de40078006071c0e1904f0256033c176400180024a5405980071556097c0a580ff19de205c6868a13184642bc56b924501ea00a482140078002001c0459245000602fc8478695103e284c6678d65259a217a05fc0bf26de33bc1d9885d1a1a1eac3a59042817f1bac00140b380024a5400388171426333c611808b01662aac12f8c1f15be4b243d58205232a423a059c003000e022c0008817142635946679123211e491496692c8813f0ecc062408b8002052a025d043199e425410d908f0512170c6cd400f80060ecc12f933f027e3422000c0010116206450a804b018e18ec0078b9519b2161404f80b2808f0694afa82d08003000c025800f0002011c40b8ea1142a18bc69586b7108e0ddc07792e90af5011e045804b001e205c5098ccf1846011c08e80bf14c213aa05fc00f16d9011e00180010afa011a059c4eb16d9011e023808b102e28744e2804b001e02cc4218b95171a1a2428f40b3942a34ac6608b8c8117012c000808b000d012e089800f172500960e1867b0be20374377853b0911003e0598025102e285466c8d2b0096003c063863b24da3a8413c8163102e285431d8cd90b0a027c5098c23199e13ac08e400f8096001c40b8a131846333c50a8d2b001e1aec059872b02262df45b28ff1183e0b740768f610d3a2ee47de852f096615c2025c0250002001c40b8a151a56003c05980b902260454423884506ee18bc001834b061207e40fd8535017e21f4025871d09b653da08ac0250166003c5be8bfd102e284c6678a151a561dfc9418a811772)))) (q (q (ReplayFast.packedGroup 6 0x28545098cd9199e040c0be8101014900b65dd8be502fe2f2a015c00321aa38cc0849405006e14f438583b3061e0c2422887db06ee1c9c34281ea803300ec0cc40158006005435d80070042000401684cf009e003400c806b068220545ac8a5916ce2d6c50a8a130b6a34ac667801f80b612ca00cc003000e00b4006810b15ae000402784cf067600ac00a81c30be216b40148135046203d4083801f0006006462b94fb1ffa0c141ff401f8216121c2718747040a4b4c1d8862f003d00b60158001067614d42918015029a1cac0038021005a086c94a9095209e49fc040908f142a284c66c8ccf1aca01b4941805b02261a5404b80d8805b00ac000833b0a6a148c00a814d000e008440a8a15142633646958ccf020600d40d981b5005a0bf201ac021002a053440a8a1519b2040c5098ccf1a5600ac000833b0a6a148c0cc80351b6e00ee259805b13d500d6003898e805b02749418013096609145da802f00c500ae00180150d760084003800108b60a8401582e7029a135c02789f305e60d0401a402b8542150440a8a131aca333c50d89e3142a274c2c1802b1a56472c01f40158042001c1618001067600b440a8a1300ba333c6b2831300761cac29a8523002a410c827927f0512012c8478fb9250611ca00ac021000e005440a403b85360b9c150868b0a4e0d0a016c0210002205450a8d2b005a013c064833f011500b60038021005a20545098ccf1436278c50a8d2b0216000419d90d507664f0442e86850f5600ec9b787468077000c0038001067643541d9885d051622e40d1402d8006000419d800d21aa0424a0283b3288a1f6a010c003000e000419d80ef00762b5c023802100fe0c349ad81fb005a013c197833710fa018429a845506de3af4037c09b0f8e1372016c00300020cec003803b15ae011c01080ef061a07ec03f8815142a286c50980b71a5637fc6678061099e03247dc807923fa4a0c888802d1b9a2992030c00300c202aa023c0030386171a010c003000e000419d803b021603bc0238021009e0cbc03783368043000c0038001067600ec02388151426333c50a8d2b13a6042c077802100de133c06491fd1f7201e40c79283222200b203cc92929b501be001957520d100860038815016e008201dc03b000501ae0088815142a33640818a13199e286c6ff893b1a56274c0359111250613ac03791bf239606dc09b8937068a0ed47f1870f0f622e745e2819108721ddc2ff8f6a80df004440a84eb1426333c9418a151a5644444e982db17362ed43bb913b070207bc3e98cc480d72ea45f78bbb08724f3491691cb0a71018e9168845013a18fc09b4035902a28544e98de71a56472c01a8011102a285469589d317ee2fac8df84390eee17fc89d40358022205401a8a13199e307c7f183b5142a34ac8e58c2313a657340d187b10df21c0c0ca87071045015e27a8007102a285450980b919b234ac0898103028a2df2015c337212a1be4015403f93a6379c6678d2b1b66016c2598bf701da2fba01ac63b0b0a13ac53d8bee802b044406340078002001c6048003002a001c000800d006a071c0e1887915ae013c19d808f00ad00d60038001009e00d42678015019200fc40a805d8192013c509811f199e0d04840403f80c6000440a8a15067e34ac089805d108e0ddc08740158006001c000833b001a2b5c027801510f2070c2f8806a802b000c003800d006a01bc3a8819300fe00fc43e879906de0052037c001000e03240278093008f000c000833b0601007e4498a2b124e3bec5b24007800600d4000833b000e011c037875103264bdc03c8ad7003e20bc233832b0372053c06d87a700ea03842258ee2803f000c3a892f70f860f4caaa801f066501e6001875125ee15dc30384ff0bd206e408280e1025d01be0008007006a01e4023806f248a021c047899c810f000c19d87590aee181c22484ff2aea20bc0dc810503560ecc09786ef01c218bc23c8747223e1eac02e88a0808f000c01a8001000e0cec03c81a5010e1d440c991ad01422b5c02387a70fca1c7c07581351d7a092a050c00306761d448d68193248a3a44357844909fe09fc110882f020a06741bb8305059a0ecc097812303d655aa043c00300f20004003833b006a49145c4808701de13bc6f08a4f04560c74011821f0d5e11647fc4087971a05fc5c340798006001c01a80010676003e86a82b107a63d5c0848d330151001e0018035001e21e40ba80070ea2064c09680750f4e25cc3ff929b0f8605243e240078006021c01a80010676003c06a817510f215a429a81c300f21f0c047904f211e1a54003899b217a392c23080f50e8e38fc3a780db01d603840368ef509ce1fdc3a040078006413c2b482eb00020cec06a908f00f20fa429a87c301362b5c0ba8cd9000e169472280cf0c5e4a6ca598e3f20d1025e40a93c10b1a284a047c0350e561f5440a8a151426336408186cf0311021e00181c7001f00d4007808702ba03da043c00f006a021c0479295209e20542b48a130096085a049c815142a0cfc695808a811f003c01a80870faa000419d8569102a28546af8cd91a56040c049808f2782000c2b48ad70496111429a87c31ea6025ca1188d11246044c0b84097800611147a9853520d2000c34280e127fe120c2729365042a248a047c00300020cec29a83b3267e) (ReplayFast.packedGroup 6 0x2632017c00100fa025c0078027003606141a3819f022e1e043c1802502f2027431d85850e561f5407e85d5107608a4291867321fa1a244c68cd91322019c2128ccf137e00bc1b589ef10c61b044728f4f0361007e0008209004d0056000807d0b0619140ed867300ee028c6df400f8002006c01382ab000207f4000807d001e076c02b867300d208a4003801f013a18d43448fe3146e34ac00a8848801f00040348229000e007c013809500be012c7a9800f21f600dc9bc808f066a066c2308882804f000400d883b000207f4000801b00020274026819b0d2a009c124804f02f2161433981510f1200f443c805500fe067c39a846b195e00c451c8205041e21940ed83b3011d01fe013875f1d2201b401d405580fa000434a863b0b0a1eac3db87b9095e067c39a846b1336267c76389a113c610ac4a081d1027900f601e8054809b000400d8001004e092404e804f0ce60544026807f01fa032c0ed807715ae083c000807d10f205e431d8585038617c400180830d0a1bc425d857506a501fe000807d012e05e431d87050faa08a4344840d007a216c17f8279033e28f41c087f1138a4372026c001004e092404e804f02f219cc0a8804d01fa032c0ed8ad700fd020e03e8097076a21e400381c3005203d40838efb0236249449382c9134a10241bb81d480ff083c035c07d10f2001c0e1802901ea041c77d811b124a0b2469595ab0811013604b807d000205443dc87b7004e1e24124809d009e05e431d85850ce608a4344804d1322249c93185a1019e10a40458f49012601ac0ed820f1fc63bec41880a707ed01ae0008673004a01ec481803f09c210f43a08082807b000403e8097045205e431d875f1e9210a401e912e809f000400d81fd0002009c3c48ee9013a0544027815f00ab000403e809703361a542c5819f04520154709404f80fe009e00081fd00020b04000807d012e009c04e8151022e1be433980a102f218ec2c28249011a066c34a8c43033e027c027807706b61ff419e89d10f6e1ee44d48a1926a61b2c4a0404f8aee21e4b038383009e3d4c3e0404f804a013c3c68086809f21e401281c3272e02b4112825d052a0e8c01180dd009e03a40358118811b0004124809d014205e42c28673004e054408b86f9029a076c03b83b5041e26946d7892506763bec07a808d15ae00a2050c069004f027c41d802680ab32bc0264041abfe216a013c00100fa025c08b809d045218d434481510df219cc01381790b0a01041938085033e01540cd84c9045e11bc8c880bd1f7203ca02ac5f500a90216000807d012e045c87e803d93220132013c001013a08a434480270082162c0cd803d010a04b428d8358804f000403e867304521a2431a8151022e1be4013809503360ddc2c58cc1145628944ac8ccf12ae0da46cd409f8002006a04ec0010fbd025e000822280fb00040d040498c76012442240798bca01f200ac377002900de02f8079006e087c0ff4003888a000a049ce1b0005023e99f80028023004432e408baa4e000a043c96b00050206456800280f7498400140798b26000a038c231000501b62dc800280d70f7400140638bf6000a030d0bf0005017e6f0800280bb26cc001405b802215ca02cc71b0005015e2d78002809f0c34001404ba0d2000a021d413000500fe9a28002807b4904001403b90fa000a01bce33000500d697b8002805b400400140258696000a010c0f10005007e0778002803303ac00140158616000a007c39b000500360fc8002800f0d5c0014001800e37b40004007800e0034036400780060d5c000838b0616033c2d78007102a285466c92631772003641d8000800f13cc000c0010676001c0068c09248a00545ca8b870032007c010800f000500865c48583102a150450a8a131a56333c6b28362803f00345b64019801a00545c38007172a49145c88019171220547558541142a284c34f869d1a56333c2598b6c80330004006803d181100560018001001a302419d80ef1bc213bc143831d016205dc00a816726b62b5c02f4015800600040068c0901de001c19d8a4f0032042c00a4019800600040068c0909de378414380b102ee0c74077833b0c023adc2de84bd002b55d402c400d80060054010800700020cec00c84cf009e003401680350076205450a8a13006e33646958ccf2222472c8df9283004a040c09b803f06822d6c6d9801e807f2c6c3878b24804b000c56b85f1004a111432d80f880774fa45914037805a013c0ab84eb0682294201ac04f0192205450a8a13017e33646958ccf019a010a016c69716cd00ae00181c30b724bdc2f8844504623b5cafd401980060054010800700020cec068807100324a54827802b0a6a3d4c01b81c3127a00b48478081006a284c34a8d652782027c8a44037867614d4291872b24fe413c821808100f628545098a1d211e0a2466c8ccf1aca271409d8a0f00b60362015c007003200ac0a6908f06861a540a5402b866e0d0c14b83b301c9006600a80d100e200840038001067600ac29a8f530032070c01680350172205201ac65b0d1a136c244402da7fe2c4c06d401980020cec01585350a460084003807b005a001c0108815142a284c05b817d19b234ac6678103003100ae00a80d1005600840a680568057000c00a8021000e000419d81af025222b4015802d102a)) (q (ReplayFast.packedGroup 6 0x55a4270874080332b5c00f8004802f000403e800902f218ec2c280050eaa005c0cd92e52591005e004884f000900560af8004801f01f400880010016076c3398229022618d43448fe3147228dc51e89911a5627140078e77033d003e000800900fa00143aa84ab009205e2005c00103fa000400880090016003c56b819f003605e40a6819b0b0613dc08980150f561f1c01c80f500c5005603e8001001205340cd81130d2a05e431d80250ce6001400b8059002a024c7cd8e3e802b0024012800500b214d4002809b002a0204021803f052a01ec3b984e701bd005e004801100fa025c31d8583000a4b943a3801308c212cc7d48fb4801f000403e8009000a1d5425581130f9205e42c2863b033607f40128035001e1eac803400f80121d1c057847d08f20114031400b801e00040d7800b03fa003c000807d0022067c1148129022618d4344801702f216140b6803313820ddc4c88c4f00f5005e002808100e63b5c030845501260054a05810d011e14443a04015801201cc037400b801e00040d781fd001e0024002812901023b5c36f40059076000404b807d0022045c3bb82490ce6002c0bc8017033e0d1c08985850c763c2400a8a2b144a203437d86fd04ae2474793899112721a6434d929122b6169c113808900a602d40698127121e001490f885906e5005e0008011012e01f40058179022e044c00b81210335005e008800100fa00240058179022e1ddc0898f09144a333c339801903b6005c7f188730451006600480010022025c03e8179022e1f24114868904ad002e00081fd002201f4000811300322b5c0cf8673022e1ddc124800b03361a542c58763123a00740ed8fe3064e28e437d86fd195e1da4810401d8022003c000807d022e1ddc1bc801b804a011a00cc00103fa0044000807d012e044c33981170eee092400c81db00ee0ed448e805d03361a541bd92c90b8a537c320863f146e1bec37e837f024e24ec287890724b900660008009224600940cd802d003208a402f8095050e182a00cc001002201f404b858b0d2a045c3bb801d0c6a10349b08a250f6628dc4ab81532591005e008807d29560072004c001001207f200ac00100fa004408b8179068e33fa004c00100360044000801903b602740a88017033e1eb4124820f00123b240cd4009801e000413a801702a2067c04e801902b201b41248ad7001205e441d8014803f001c0154009800201f40088079001208a200cc0010036003c0008011004a027400b819f04ea05440ac8019003e568c0cd401f801e0004008807d012e05443d6819f02f218ec002858502b200d412489031076102c33992e5151e21740098393096625e45158a2d144a134c73789ff12ae4d248e48ab70a1d0066012802d00c100560078001002201f404b815103b6083c00b819f0f5a09d43398015222a0cec51b8a3b147a34ac4ff89c500560e9411482bd0c8a051c73b40178002006c007800100fa004400f81db013a00640a887ad04ea00840bc863b0492009c0cd869515f601940208eb5146e1dfc3be87011342005a013c011001e000403e8151003e076c13a8249041e027400c802102f218ec24987ad0b7e009c7848065114228ac34c869b077639bc04c8242804f01f4000800f003216fc0a882750492027401081790c76161400f849310760004008807d012e1df43bf81db041e1eb43398077222a36c46878a39146e0e0437f8e6f134204dc39d896522a9008600784530bf202440458ed723f600842de401f8002006c007800100fa004404e801902a21eb413a805102f2092431d814d03361a5457d80651d6a28e451b877f0efa39bc4d091c9002d0066007801100fa00040a887ad04ea08a404e86890c6a103442d877f0efa28e451b8e6f1342092475a91c9002e059c0bc40178022025c3d685851282056c02d83650a1e0d9c37f8e40802b00040ed867300ee453a008c00f0002073a007c001004e003c3a88193003604e436e88c2801f00040fe807d0002007c0178015033600440ed800f02f2027431d8585022e1a5400b819f068e44bc763898d1322118c6b28957145645241f68619109603d41bb815b000e070c83c80db04920b2c067801912c601d427a84a2802f000400d801f10f2009c3de80170f1e1d648f7803a803f000403e8015001e0d74114802f033600440ed8179013a18ec2c281170faa0604042822f26c220441dd89bf146e158a00ac07d0002003c0bc809d0c76009c00a80bb068e44bc00889911456212c1bb801b005e009c05d8ad710f2001c83c81c3005220ec1648403020e0f5a00ac07d0002004404e8117001e05e4114801f0062067a008c001012e01f4007802700361ef43ba801510f2005c1a3802f03b605e404e863b0b0a00dc0cd8695225e264400840378002006c01380150f7a1dd441d867310f2005c56b802f03b602740078179005201ac083820502363f743a7956929324ce42ba95c6802b000403e8097005e006c08b87810f06076c0078179013a18ec2c280270e561f541148689010a00440cf89912226066c00a81f306c228940a1403181ae36b487e402f800207f403e8001005e003c0bc809d0c76211451580011322006c03e8001001e05e404e863b004e06141a3912e805f01f4000800f004e006c0c2834702f2027431d872b0faa00bc0cd8e4503e6) (q (ReplayFast.packedGroup 2 0x4339800b03b6044c0078015076a005c56b80050be2000c76b8008801b004403e8097145628e46ab80130965002600080090016003c089867303b600541da801700322b5c00285f10386001c0148003020e4b4c07c801b0046003404980e912e24edc28a88af0ee609643a2401b801201cc08392d300e2) (ReplayFast.packedGroup 1 0x9f107600040fe800100fa19cc00581db076a003c089801502f200344c88caf0386001c001819b1c96498c07a82a88007))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h44 h52 h53 h58 h59 h63 h64 h76 h84 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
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
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2907,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z895 u84 84),Z3830,(R Z895 u84 84),(R Z895 u84 84)⟩,⟨Z1635,(R Z4160 u53 53),Z1635,Z1635⟩,(R u76 Z2264 76)⟩,⟨⟨(R u7 Z294 7),(R Z3314 u127 127),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1095 70),(R Z3929 u53 53),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,Z2380⟩,⟨⟨(R u76 Z503 76),Z3512,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1307,Z4001,Z1307,Z1307⟩,(R u6 Z1920 6),(R u57 Z2503 57)⟩,⟨⟨Z682,Z3675,Z682,Z682⟩,⟨Z1491,Z4087,Z1491,Z1491⟩,Z2063,Z2770⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3095,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z3866,Z942,Z942⟩,(R u65 Z1670 65),(R u125 Z2305 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3337,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1130 7),Z3949,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1822 u52 52),Z2404⟩,⟨⟨(R u76 Z564 76),Z3570,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R Z1345 u59 59),(R Z4036 u84 84),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1952,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3722,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1522,Z4105,Z1522,Z1522⟩,(R (R Z2138 u44 44) u58 58),Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z974 u52 52),Z3895,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1718,Z2339⟩,⟨⟨(R u1 Z385 1),Z3388,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1184 u32 32),Z3965,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1847,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3596,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1384,Z4053,Z1384,Z1384⟩,(R u71 Z1994 71),Z2627⟩,⟨⟨Z781,Z3760,Z781,Z781⟩,⟨Z1561,Z4123,Z1561,Z1561⟩,Z2181,Z2836⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1054 u69 69),(R Z3913 u32 32),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1746,Z2360⟩,⟨⟨(R u76 Z450 76),Z3456,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1234 57),Z3985,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1884,Z2475⟩,⟨⟨(R u6 Z647 6),Z3641,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1428,Z4070,Z1428,Z1428⟩,Z2033,Z2687⟩,⟨⟨Z847,Z3787,Z847,Z847⟩,⟨Z1619,Z4141,Z1619,Z1619⟩,(R Z2221 u123 123),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2911,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z902,Z3837,Z902,Z902⟩,Z1639,(R u76 Z2268 76)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3319,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1102 70),Z3933,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,(R u63 Z2385 63)⟩,⟨⟨(R u76 Z510 76),Z3519,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4005 u53 53),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2548⟩,⟨⟨(R u7 Z694 7),Z3696,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1505 u32 32),(R Z4092 u32 32),(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R u57 Z2074 57),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3100 u122 122) u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z949 u84 84),Z3875,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1693,(R u125 Z2318 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3352,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),(R Z3953 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1826,Z2413⟩,⟨⟨(R u76 Z570 76),Z3577,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨Z1353,(R Z4040 u84 84),Z1353,Z1353⟩,(R u7 Z1967 7),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3737,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1529,Z4109,Z1529,Z1529⟩,(R (R Z2143 u44 44) u58 58),Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1009,Z3899,Z1009,Z1009⟩,Z1724,Z2343⟩,⟨⟨(R u65 Z399 65),Z3412,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1198,(R Z3969 u53 53),Z1198,Z1198⟩,Z1851,Z2463⟩,⟨⟨Z610,Z3603,Z610,Z610⟩,⟨(R (R Z1400 u12 12) u32 32),Z4057,(R (R Z1400 u12 12) u32 32),(R (R Z1400 u12 12) u32 32)⟩,(R u71 Z2002 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3765,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1566,(R Z4127 u53 53),Z1566,Z1566⟩,(R (R Z2191 u44 44) u59 59),Z2845⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3302,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1063 6),Z3917,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1752,Z2365⟩,⟨⟨Z457,Z3488,Z457,Z457⟩,⟨Z1272,(R Z3989 u32 32),Z1272,Z1272⟩,Z1892,Z2479⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1440,Z4074,Z1440,Z1440⟩,Z2040,(R Z2696 u84 84)⟩,⟨⟨Z858,Z3810,Z858,Z858⟩,⟨Z1623,Z4145,Z1623,Z1623⟩,Z2252,Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,Z3854,Z911,Z911⟩,(R u1 Z1649 1),Z2280⟩,⟨⟨(R u71 Z308 71),Z3323,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1116 7),Z3939,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1798,(R u63 Z2392 63)⟩,⟨⟨Z519,Z3545,Z519,Z519⟩,⟨(R Z1321 u122 122),Z4009,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z701 7),Z3710,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1511,(R Z4096 u32 32),Z1511,Z1511⟩,(R u57 Z2081 57),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z956,Z3879,Z956,Z956⟩,Z1699,Z2330⟩,⟨⟨Z368,Z3375,Z368,Z368⟩,⟨(R u71 Z1153 71),Z3957,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1830,(R Z2429 u127 127)⟩,⟨⟨(R u76 Z577 76),Z3582,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4044 u84 84),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1974 7),Z2610⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3746,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,⟨Z1533,Z4114,Z1533,Z1533⟩,Z2161,Z2813⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u125 Z3193 125),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1034,(R Z3905 u84 84),Z1034,Z1034⟩,Z1731,Z2351⟩,⟨⟨Z427,Z3422,Z427,Z427⟩,⟨(R Z1214 u84 84),Z3973,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1863,Z2467⟩,⟨⟨(R Z627 u69 69),Z3610,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u76 Z1407 76),Z4061,(R u76 Z1407 76),(R u76 Z1407 76)⟩,Z2011,Z2674⟩,⟨⟨(R u1 Z806 1),Z3775,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1583 u127 127),Z4132,(R Z1583 u127 127),(R Z1583 u127 127)⟩,(R Z2196 u59 59),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3306,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1071 6),Z3921,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1768,Z2369⟩,⟨⟨Z466,Z3498,Z466,Z466⟩,⟨Z1280,Z3993,Z1280,Z1280⟩,(R Z1902 u69 69),Z2484⟩,⟨⟨(R u70 Z667 70),Z3656,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1453 u61 61),Z4079,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2048,(R u125 Z2728 125)⟩,⟨⟨Z868,Z3820,Z868,Z868⟩,⟨Z1627,Z4150,Z1627,Z1627⟩,(R u76 Z2256 76),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z3861,Z924,Z924⟩,(R u1 Z1656 1),(R Z2299 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3328,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1124 7),(R Z3945 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1806,(R u63 Z2396 63)⟩,⟨⟨(R u76 Z556 76),Z3564,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1334,(R Z4032 u84 84),Z1334,Z1334⟩,(R u70 Z1947 70),Z2579⟩,⟨⟨(R u71 Z714 71),Z3716,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1517,(R Z4100 u32 32),Z1517,Z1517⟩,Z2122,Z2791⟩⟩,⟨⟨⟨Z88,(R u125 (R u121 Z3148 121) 125),Z88,Z88⟩,⟨Z963,Z3883,Z963,Z963⟩,Z1707,Z2334⟩,⟨⟨(R u1 Z377 1),Z3382,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1163,Z3961,Z1163,Z1163⟩,Z1837,(R Z2434 u127 127)⟩,⟨⟨Z586,Z3589,Z586,Z586⟩,⟨(R (R Z1374 u89 89) u123 123),Z4049,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1979,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u76 Z772 76),Z3756,(R u76 Z772 76),(R u76 Z772 76)⟩,⟨(R u63 Z1550 63),(R Z4118 u53 53),(R u63 Z1550 63),(R u63 Z1550 63)⟩,(R (R Z2167 u105 105) u122 122),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u63 Z3231 63),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1043,Z3909,Z1043,Z1043⟩,Z1742,Z2356⟩,⟨⟨(R Z442 u12 12),Z3441,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u57 Z1225 57),(R Z3981 u84 84),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,Z2471⟩,⟨⟨(R u6 Z638 6),Z3627,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1414,Z4066,Z1414,Z1414⟩,Z2022,Z2679⟩,⟨⟨(R u65 Z824 65),Z3782,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1614,Z4136,Z1614,Z1614⟩,Z2214,Z2863⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3310,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z3925,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1775,Z2376⟩,⟨⟨Z493,Z3506,Z493,Z493⟩,⟨(R Z1292 u58 58),Z3997,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1912 6),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z674 70),Z3663,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1486,Z4083,Z1486,Z1486⟩,Z2059,Z2765⟩,⟨⟨Z880,Z3826,Z880,Z880⟩,⟨Z1631,Z4155,Z1631,Z1631⟩,Z2260,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2908,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z897 u84 84),Z3831,(R Z897 u84 84),(R Z897 u84 84)⟩,⟨Z1636,Z4162,Z1636,Z1636⟩,(R u76 Z2265 76)⟩,⟨⟨(R u7 Z295 7),(R Z3315 u127 127),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1097 70),(R Z3930 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2381⟩,⟨⟨(R u76 Z504 76),Z3514,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1309,Z4002,Z1309,Z1309⟩,(R u6 Z1921 6),(R Z2511 u53 53)⟩,⟨⟨Z686,Z3684,Z686,Z686⟩,⟨Z1499,Z4088,Z1499,Z1499⟩,(R u57 Z2067 57),Z2771⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3096,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z945 u84 84),Z3868,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u65 Z1673 65),(R u125 Z2310 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3339,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),Z3950,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1823 u44 44) u52 52),Z2409⟩,⟨⟨(R u76 Z565 76),Z3572,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1346 u59 59),(R Z4037 u84 84),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1958,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3724,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1523,Z4106,Z1523,Z1523⟩,(R (R Z2140 u44 44) u58 58),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3178,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u52 52),Z3896,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1720,Z2340⟩,⟨⟨(R u1 Z386 1),Z3390,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1187 u32 32),Z3966,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1848,(R Z2459 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3598,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1390,Z4054,Z1390,Z1390⟩,(R u71 Z1997 71),Z2630⟩,⟨⟨(R u76 Z784 76),Z3761,(R u76 Z784 76),(R u76 Z784 76)⟩,⟨Z1562,Z4124,Z1562,Z1562⟩,Z2183,Z2838⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1055 u69 69),(R Z3914 u32 32),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1748,Z2361⟩,⟨⟨(R u76 Z451 76),Z3469,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1235 57),Z3986,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1886,Z2476⟩,⟨⟨(R u6 Z648 6),Z3642,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1429,Z4071,Z1429,Z1429⟩,Z2034,Z2690⟩,⟨⟨Z849,Z3789,Z849,Z849⟩,⟨Z1620,(R Z4142 u53 53),Z1620,Z1620⟩,(R (R Z2222 u105 105) u123 123),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2926 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,Z3839,Z903,Z903⟩,Z1640,(R u76 Z2269 76)⟩,⟨⟨(R u71 Z301 71),Z3320,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1103 70),Z3934,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1795,(R u63 Z2388 63)⟩,⟨⟨Z512,Z3521,Z512,Z512⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4006 u53 53),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1926,Z2551⟩,⟨⟨(R u7 Z695 7),Z3703,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1508,(R Z4093 u32 32),Z1508,Z1508⟩,(R u57 Z2076 57),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3101 u122 122) u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z3876,Z952,Z952⟩,Z1695,(R u125 Z2322 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3353,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),(R Z3954 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1827,Z2415⟩,⟨⟨(R u76 Z574 76),Z3578,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1354,(R Z4041 u84 84),Z1354,Z1354⟩,(R u7 Z1968 7),Z2594⟩,⟨⟨(R u71 Z732 71),Z3739,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1530,Z4110,Z1530,Z1530⟩,Z2154,Z2806⟩⟩,⟨⟨⟨Z141,(R (R Z3183 u58 58) u61 61),Z141,Z141⟩,⟨Z1015,Z3900,Z1015,Z1015⟩,Z1725,Z2345⟩,⟨⟨(R u65 Z405 65),Z3413,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1204,(R Z3970 u53 53),Z1204,Z1204⟩,Z1852,Z2464⟩,⟨⟨Z612,Z3606,Z612,Z612⟩,⟨Z1402,(R Z4058 u53 53),Z1402,Z1402⟩,(R u71 Z2003 71),(R Z2643 u113 113)⟩,⟨⟨(R u1 Z798 1),Z3767,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1571,Z4128,Z1571,Z1571⟩,(R (R Z2193 u44 44) u59 59),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3303,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1065 6),Z3918,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1754,Z2366⟩,⟨⟨(R u76 Z459 76),Z3489,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1274,(R Z3990 u32 32),Z1274,Z1274⟩,Z1895,Z2480⟩,⟨⟨Z656,Z3652,Z656,Z656⟩,⟨(R Z1450 u61 61),Z4075,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2042,(R Z2697 u84 84)⟩,⟨⟨Z860,Z3816,Z860,Z860⟩,⟨Z1624,Z4147,Z1624,Z1624⟩,(R u76 Z2253 76),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z3858,Z913,Z913⟩,(R u1 Z1650 1),Z2283⟩,⟨⟨(R u71 Z309 71),Z3324,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1118 7),Z3940,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1799,Z2393⟩,⟨⟨Z526,Z3546,Z526,Z526⟩,⟨Z1322,Z4010,Z1322,Z1322⟩,(R u70 Z1941 70),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z703 7),Z3712,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1512,(R (R Z4097 u32 32) u53 53),Z1512,Z1512⟩,(R u57 Z2083 57),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 (R u121 Z3136 121) 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z957,Z3880,Z957,Z957⟩,Z1701,Z2331⟩,⟨⟨(R u1 Z370 1),Z3376,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z3958,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1831,(R Z2431 u127 127)⟩,⟨⟨(R u76 Z578 76),Z3583,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4045 u84 84),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1976 7),Z2613⟩,⟨⟨(R u76 Z766 76),Z3749,(R u76 Z766 76),(R u76 Z766 76)⟩,⟨Z1534,Z4115,Z1534,Z1534⟩,(R (R Z2164 u105 105) u122 122),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 Z3194 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,(R Z3906 u84 84),Z1035,Z1035⟩,Z1733,Z2353⟩,⟨⟨Z428,Z3424,Z428,Z428⟩,⟨(R Z1215 u84 84),Z3974,(R Z1215 u84 84),(R Z1215 u84 84)⟩,(R (R Z1875 u5 5) u53 53),Z2468⟩,⟨⟨(R Z628 u69 69),Z3611,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1408,Z4063,Z1408,Z1408⟩,Z2016,Z2675⟩,⟨⟨(R u1 Z808 1),Z3776,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1584 u127 127),Z4133,(R Z1584 u127 127),(R Z1584 u127 127)⟩,Z2201,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3307,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1073 6),Z3922,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1769,Z2371⟩,⟨⟨Z472,Z3500,Z472,Z472⟩,⟨Z1283,Z3994,Z1283,Z1283⟩,(R Z1903 u69 69),Z2485⟩,⟨⟨(R u70 Z668 70),Z3658,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1454 u61 61),Z4080,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2049,(R Z2749 u113 113)⟩,⟨⟨Z870,Z3823,Z870,Z870⟩,⟨Z1628,Z4151,Z1628,Z1628⟩,Z2257,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z3862,Z935,Z935⟩,(R u1 Z1658 1),(R Z2300 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3331,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1126 7),(R Z3946 u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1812,(R u63 Z2398 63)⟩,⟨⟨(R u76 Z557 76),Z3566,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨Z1336,(R Z4033 u84 84),Z1336,Z1336⟩,(R u70 Z1949 70),Z2580⟩,⟨⟨(R u71 Z717 71),Z3718,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1518,Z4102,Z1518,Z1518⟩,Z2124,Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 (R u121 Z3149 121) 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z965,Z3884,Z965,Z965⟩,Z1710,Z2335⟩,⟨⟨(R u1 Z379 1),Z3384,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1167,Z3962,Z1167,Z1167⟩,Z1839,Z2435⟩,⟨⟨Z590,Z3591,Z590,Z590⟩,⟨Z1375,(R Z4050 u32 32),Z1375,Z1375⟩,(R u71 Z1988 71),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z775,Z3757,Z775,Z775⟩,⟨(R u63 Z1552 63),Z4119,(R u63 Z1552 63),(R u63 Z1552 63)⟩,(R (R Z2168 u105 105) u122 122),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1048,Z3910,Z1048,Z1048⟩,Z1743,Z2357⟩,⟨⟨(R Z443 u12 12),Z3443,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1226 57),(R Z3982 u84 84),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,Z2472⟩,⟨⟨(R u6 Z641 6),Z3632,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u76 Z1417 76),Z4067,(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2023,Z2681⟩,⟨⟨(R u65 Z830 65),Z3783,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1615,Z4137,Z1615,Z1615⟩,(R (R Z2217 u105 105) u123 123),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3311 u127 127),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z3926,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1777,Z2377⟩,⟨⟨(R Z495 u12 12),Z3508,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R Z1293 u58 58),Z3998,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1914 6),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z676 70),Z3665,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1487,Z4084,Z1487,Z1487⟩,Z2060,Z2766⟩,⟨⟨Z889,Z3827,Z889,Z889⟩,⟨Z1632,Z4156,Z1632,Z1632⟩,Z2261,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2909,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z3833,Z898,Z898⟩,⟨Z1637,Z4163,Z1637,Z1637⟩,Z2266⟩,⟨⟨(R u7 Z296 7),Z3317,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1099 70),Z3931,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,Z2382⟩,⟨⟨(R u76 Z506 76),Z3515,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1312,Z4003,Z1312,Z1312⟩,(R u6 Z1923 6),Z2541⟩,⟨⟨(R u7 Z688 7),Z3689,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1500,(R Z4090 u32 32),Z1500,Z1500⟩,(R u57 Z2070 57),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3098,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z947 u84 84),Z3873,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u65 Z1679 65),(R u125 Z2312 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3341,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z3951,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1824 u44 44) u52 52),Z2410⟩,⟨⟨(R u76 Z566 76),Z3574,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R Z1347 u59 59),(R Z4038 u84 84),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1962 7),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3733,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1525,Z4107,Z1525,Z1525⟩,(R (R Z2141 u44 44) u58 58),Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u52 52),Z3897,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1721,Z2341⟩,⟨⟨Z391,Z3408,Z391,Z391⟩,⟨(R Z1189 u32 32),Z3967,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1849,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z607,Z3599,Z607,Z607⟩,⟨(R (R Z1396 u12 12) u32 32),Z4055,(R (R Z1396 u12 12) u32 32),(R (R Z1396 u12 12) u32 32)⟩,(R u71 Z1999 71),Z2639⟩,⟨⟨Z789,Z3762,Z789,Z789⟩,⟨Z1563,Z4125,Z1563,Z1563⟩,Z2185,Z2839⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1056 u69 69),Z3915,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1749,Z2362⟩,⟨⟨Z453,Z3470,Z453,Z453⟩,⟨Z1269,Z3987,Z1269,Z1269⟩,Z1889,Z2477⟩,⟨⟨(R u6 Z650 6),Z3644,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1431,(R Z4072 u53 53),Z1431,Z1431⟩,Z2035,Z2694⟩,⟨⟨Z854,Z3791,Z854,Z854⟩,⟨Z1621,Z4143,Z1621,Z1621⟩,Z2250,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2927 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z3840,Z905,Z905⟩,(R u1 Z1644 1),Z2270⟩,⟨⟨(R u71 Z302 71),Z3321,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1105,Z3935,Z1105,Z1105⟩,Z1796,Z2389⟩,⟨⟨Z513,Z3522,Z513,Z513⟩,⟨(R (R Z1319 u89 89) u122 122),Z4007,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2560⟩,⟨⟨(R u7 Z697 7),Z3707,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1509,(R Z4094 u32 32),Z1509,Z1509⟩,(R u57 Z2078 57),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3102 u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z953,Z3877,Z953,Z953⟩,Z1696,(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3372,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),Z3955,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1828,Z2419⟩,⟨⟨(R u76 Z575 76),Z3579,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1356,(R Z4042 u84 84),Z1356,Z1356⟩,(R u7 Z1971 7),Z2606⟩,⟨⟨Z735,Z3743,Z735,Z735⟩,⟨Z1531,Z4111,Z1531,Z1531⟩,Z2156,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3184 u58 58) u64 64),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3901,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1727,Z2346⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3415,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1210 u84 84),Z3971,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1854,Z2465⟩,⟨⟨Z618,Z3608,Z618,Z618⟩,⟨(R u76 Z1404 76),Z4059,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u71 Z2004 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z802 1),Z3769,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1572,Z4129,Z1572,Z1572⟩,(R (R Z2194 u44 44) u59 59),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3304,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1067 6),Z3919,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1760,Z2367⟩,⟨⟨(R u76 Z460 76),Z3491,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1275,Z3991,Z1275,Z1275⟩,(R Z1900 u69 69),Z2482⟩,⟨⟨(R u70 Z661 70),Z3653,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1451 u61 61),(R Z4077 u32 32),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2043,(R Z2698 u84 84)⟩,⟨⟨Z863,Z3817,Z863,Z863⟩,⟨Z1625,(R Z4148 u53 53),Z1625,Z1625⟩,Z2254,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z3859,Z916,Z916⟩,(R u1 Z1653 1),Z2285⟩,⟨⟨(R u71 Z310 71),Z3325,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1120 7),Z3941,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1800,(R u63 Z2394 63)⟩,⟨⟨(R u76 Z554 76),Z3550,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1328,Z4011,Z1328,Z1328⟩,(R u70 Z1944 70),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3713,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1513,(R Z4098 u32 32),Z1513,Z1513⟩,Z2086,Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 (R u121 Z3137 121) 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z959,Z3881,Z959,Z959⟩,Z1704,Z2332⟩,⟨⟨(R u1 Z373 1),Z3378,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),Z3959,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1835,(R Z2432 u127 127)⟩,⟨⟨(R u76 Z579 76),Z3585,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4046 u84 84),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1977 7),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z768,Z3752,Z768,Z768⟩,⟨(R u63 Z1547 63),Z4116,(R u63 Z1547 63),(R u63 Z1547 63)⟩,(R Z2165 u105 105),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3200,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1037,Z3907,Z1037,Z1037⟩,Z1736,Z2354⟩,⟨⟨Z431,Z3425,Z431,Z431⟩,⟨(R u57 Z1220 57),Z3975,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R Z1876 u5 5) u53 53),Z2469⟩,⟨⟨Z633,Z3613,Z633,Z633⟩,⟨(R u76 Z1411 76),(R Z4064 u32 32),(R u76 Z1411 76),(R u76 Z1411 76)⟩,Z2017,Z2676⟩,⟨⟨(R u1 Z811 1),Z3778,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1585 u127 127),Z4134,(R Z1585 u127 127),(R Z1585 u127 127)⟩,Z2203,Z2859⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3308,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),Z3923,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1772,Z2372⟩,⟨⟨Z474,Z3501,Z474,Z474⟩,⟨Z1286,Z3995,Z1286,Z1286⟩,Z1905,Z2486⟩,⟨⟨(R u70 Z670 70),Z3660,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1475 u89 89),Z4081,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2051,Z2753⟩,⟨⟨Z876,Z3824,Z876,Z876⟩,⟨Z1629,(R Z4153 u53 53),Z1629,Z1629⟩,(R u76 Z2258 76),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z3863,Z937,Z937⟩,(R u1 Z1659 1),(R Z2301 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3333,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1127 7),Z3947,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1820 u44 44) u52 52),(R u63 Z2399 63)⟩,⟨⟨(R u76 Z558 76),Z3568,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1339,(R Z4034 u84 84),Z1339,Z1339⟩,(R u70 Z1950 70),Z2583⟩,⟨⟨(R u71 Z720 71),Z3719,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1519,Z4103,Z1519,Z1519⟩,Z2126,Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 (R u121 Z3150 121) 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z3885,Z972,Z972⟩,Z1715,Z2336⟩,⟨⟨(R u1 Z382 1),Z3385,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1170,Z3963,Z1170,Z1170⟩,Z1841,Z2437⟩,⟨⟨Z596,Z3593,Z596,Z596⟩,⟨Z1377,Z4051,Z1377,Z1377⟩,(R u71 Z1991 71),(R Z2620 u59 59)⟩,⟨⟨(R u76 Z777 76),Z3758,(R u76 Z777 76),(R u76 Z777 76)⟩,⟨(R u63 Z1553 63),Z4120,(R u63 Z1553 63),(R u63 Z1553 63)⟩,(R Z2169 u122 122),Z2833⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1051 u69 69),Z3911,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,Z2358⟩,⟨⟨(R Z447 u12 12),Z3445,(R Z447 u12 12),(R Z447 u12 12)⟩,⟨(R u57 Z1229 57),Z3983,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1881,Z2473⟩,⟨⟨(R u6 Z642 6),Z3633,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u76 Z1420 76),Z4068,(R u76 Z1420 76),(R u76 Z1420 76)⟩,Z2025,Z2684⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3784,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1617,Z4138,Z1617,Z1617⟩,(R (R Z2219 u105 105) u123 123),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3312 u127 127),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1089 70),Z3927,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,Z2378⟩,⟨⟨(R Z496 u12 12),Z3509,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R Z1294 u58 58),Z3999,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1915 6),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z677 70),Z3666,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1488,(R Z4085 u53 53),Z1488,Z1488⟩,Z2061,Z2767⟩,⟨⟨(R Z892 u84 84),Z3828,(R Z892 u84 84),(R Z892 u84 84)⟩,⟨Z1633,(R Z4158 u53 53),Z1633,Z1633⟩,(R u76 Z2262 76),Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2910,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z900,Z3835,Z900,Z900⟩,⟨Z1638,Z4165,Z1638,Z1638⟩,(R u76 Z2267 76)⟩,⟨⟨(R u7 Z297 7),Z3318,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1100 70),Z3932,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,Z2383⟩,⟨⟨(R u76 Z507 76),Z3517,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R Z1316 u89 89),Z4004,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1924 6),Z2547⟩,⟨⟨(R u7 Z691 7),Z3690,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1502 u32 32),(R Z4091 u32 32),(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u57 Z2072 57),(R Z2777 u53 53)⟩⟩,⟨⟨⟨Z35,(R (R Z3099 u122 122) u123 123),Z35,Z35⟩,⟨(R Z948 u84 84),Z3874,(R Z948 u84 84),(R Z948 u84 84)⟩,(R (R Z1687 u105 105) u113 113),(R u125 Z2316 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3351,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z3952,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1825 u44 44) u52 52),Z2412⟩,⟨⟨(R u76 Z568 76),Z3575,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨(R Z1348 u59 59),(R Z4039 u84 84),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1965 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3735,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1526,(R Z4108 u53 53),Z1526,Z1526⟩,(R Z2142 u58 58),Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u52 52),Z3898,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1722,Z2342⟩,⟨⟨(R u65 Z396 65),Z3410,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1191,Z3968,Z1191,Z1191⟩,Z1850,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z609,Z3602,Z609,Z609⟩,⟨(R (R Z1398 u12 12) u32 32),Z4056,(R (R Z1398 u12 12) u32 32),(R (R Z1398 u12 12) u32 32)⟩,(R u71 Z2000 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z792,Z3763,Z792,Z792⟩,⟨Z1565,Z4126,Z1565,Z1565⟩,Z2188,Z2844⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3301,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z3916,Z1057,Z1057⟩,Z1751,Z2363⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,⟨Z1271,Z3988,Z1271,Z1271⟩,Z1890,Z2478⟩,⟨⟨(R u6 Z651 6),Z3645,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1434,Z4073,Z1434,Z1434⟩,Z2038,(R Z2695 u84 84)⟩,⟨⟨Z856,Z3792,Z856,Z856⟩,⟨Z1622,Z4144,Z1622,Z1622⟩,Z2251,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2928 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z3841,Z907,Z907⟩,(R u1 Z1647 1),Z2276⟩,⟨⟨(R u71 Z303 71),Z3322,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1110,Z3936,Z1110,Z1110⟩,Z1797,(R u63 Z2390 63)⟩,⟨⟨Z516,Z3524,Z516,Z516⟩,⟨(R (R Z1320 u89 89) u122 122),Z4008,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1938 70),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 Z700 7),Z3708,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1510,(R Z4095 u32 32),Z1510,Z1510⟩,(R u57 Z2080 57),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3103 u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z954,Z3878,Z954,Z954⟩,Z1698,Z2329⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3373,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z3956,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1829,Z2421⟩,⟨⟨(R u76 Z576 76),Z3581,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1365,(R (R Z4043 u53 53) u84 84),Z1365,Z1365⟩,(R u7 Z1973 7),Z2607⟩,⟨⟨Z739,Z3745,Z739,Z739⟩,⟨Z1532,Z4113,Z1532,Z1532⟩,Z2158,Z2812⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u125 Z3186 125),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1032,Z3902,Z1032,Z1032⟩,Z1730,Z2348⟩,⟨⟨Z421,Z3417,Z421,Z421⟩,⟨(R Z1212 u84 84),Z3972,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1857,Z2466⟩,⟨⟨Z619,Z3609,Z619,Z619⟩,⟨Z1405,Z4060,Z1405,Z1405⟩,Z2005,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z804 1),Z3773,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1582 u127 127),Z4130,(R Z1582 u127 127),(R Z1582 u127 127)⟩,(R (R Z2195 u44 44) u59 59),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3305,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),Z3920,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1763,Z2368⟩,⟨⟨(R u76 Z463 76),Z3495,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1277,Z3992,Z1277,Z1277⟩,(R Z1901 u69 69),Z2483⟩,⟨⟨(R u70 Z664 70),Z3654,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1452 u61 61),Z4078,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2045,(R Z2699 u84 84)⟩,⟨⟨Z866,Z3818,Z866,Z866⟩,⟨Z1626,Z4149,Z1626,Z1626⟩,Z2255,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z3860,Z919,Z919⟩,(R u1 Z1655 1),(R Z2297 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3327,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1122 7),Z3942,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1803,Z2395⟩,⟨⟨(R u76 Z555 76),Z3563,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1333,Z4012,Z1333,Z1333⟩,(R u70 Z1946 70),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z706 7),Z3715,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1516,(R Z4099 u32 32),Z1516,Z1516⟩,Z2117,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 (R u121 Z3138 121) 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z962,Z3882,Z962,Z962⟩,Z1705,Z2333⟩,⟨⟨(R u1 Z376 1),Z3380,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1158,Z3960,Z1158,Z1158⟩,Z1836,(R Z2433 u127 127)⟩,⟨⟨Z580,Z3586,Z580,Z580⟩,⟨(R Z1373 u123 123),Z4048,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1978 7),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u76 Z771 76),Z3754,(R u76 Z771 76),(R u76 Z771 76)⟩,⟨(R u63 Z1549 63),Z4117,(R u63 Z1549 63),(R u63 Z1549 63)⟩,(R (R Z2166 u105 105) u122 122),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3210 u122 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z3908,Z1041,Z1041⟩,Z1741,Z2355⟩,⟨⟨Z440,Z3427,Z440,Z440⟩,⟨(R u57 Z1223 57),Z3976,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1878 u5 5) u53 53),Z2470⟩,⟨⟨(R u6 Z635 6),Z3620,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u76 Z1413 76),Z4065,(R u76 Z1413 76),(R u76 Z1413 76)⟩,Z2019,Z2678⟩,⟨⟨(R u65 Z821 65),Z3780,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1586 u127 127),(R Z4135 u53 53),(R Z1586 u127 127),(R Z1586 u127 127)⟩,Z2205,Z2862⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3309,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),Z3924,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1774,Z2374⟩,⟨⟨Z490,Z3505,Z490,Z490⟩,⟨(R Z1291 u58 58),Z3996,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1909 6),Z2487⟩,⟨⟨(R u70 Z673 70),Z3661,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1481,Z4082,Z1481,Z1481⟩,Z2054,Z2764⟩,⟨⟨Z878,Z3825,Z878,Z878⟩,⟨Z1630,Z4154,Z1630,Z1630⟩,(R u76 Z2259 76),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z3864,Z939,Z939⟩,Z1661,(R Z2302 u61 61)⟩,⟨⟨Z315,Z3335,Z315,Z315⟩,⟨(R u7 Z1129 7),Z3948,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1821 u44 44),(R u63 Z2401 63)⟩,⟨⟨(R u76 Z560 76),Z3569,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R Z1344 u59 59),(R (R Z4035 u32 32) u84 84),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1951 70),Z2586⟩,⟨⟨(R u71 Z721 71),Z3721,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1520,Z4104,Z1520,Z1520⟩,Z2135,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u125 Z3155 125) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u52 52),Z3886,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1716,Z2337⟩,⟨⟨(R u1 Z383 1),Z3386,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1176,Z3964,Z1176,Z1176⟩,Z1846,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z599,Z3595,Z599,Z599⟩,⟨Z1379,Z4052,Z1379,Z1379⟩,(R u71 Z1993 71),Z2626⟩,⟨⟨(R u76 Z778 76),Z3759,(R u76 Z778 76),(R u76 Z778 76)⟩,⟨(R Z1555 u32 32),Z4121,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2170,Z2835⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1053 u69 69),Z3912,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1745,Z2359⟩,⟨⟨(R u76 Z448 76),Z3446,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u57 Z1231 57),Z3984,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1883,Z2474⟩,⟨⟨(R u6 Z644 6),Z3635,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1423 u84 84),Z4069,(R Z1423 u84 84),(R Z1423 u84 84)⟩,Z2028,Z2685⟩,⟨⟨Z845,Z3786,Z845,Z845⟩,⟨Z1618,Z4140,Z1618,Z1618⟩,(R (R Z2220 u105 105) u123 123),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3313 u127 127),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1091 70),Z3928,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1780,Z2379⟩,⟨⟨(R Z498 u12 12),Z3510,(R Z498 u12 12),(R Z498 u12 12)⟩,⟨(R Z1295 u58 58),Z4000,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z679 70),Z3670,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1490,Z4086,Z1490,Z1490⟩,Z2062,Z2768⟩,⟨⟨(R Z894 u84 84),Z3829,(R Z894 u84 84),(R Z894 u84 84)⟩,⟨Z1634,(R Z4159 u53 53),Z1634,Z1634⟩,Z2263,Z2906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
