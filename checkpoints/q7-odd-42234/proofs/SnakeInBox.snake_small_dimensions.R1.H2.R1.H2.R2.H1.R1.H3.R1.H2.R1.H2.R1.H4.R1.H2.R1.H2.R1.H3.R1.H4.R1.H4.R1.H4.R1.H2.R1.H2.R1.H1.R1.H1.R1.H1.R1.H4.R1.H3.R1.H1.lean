import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2438093 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68727060930661) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 3195245) (lf 6644129827) (lf 6644129827)) (lf 35738222026797) (lf 62128917192781)) (node (node (lf 253969) (lf 140203773485263) (lf 253969) (lf 253969)) (node (lf 3837174991453258285064) (lf 12886007872) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200551833775) (lf 52232909905995)) (node (node (lf 100615985504407) (lf 16980353213) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906218149) (lf 100066832859176) (lf 15906218149) (lf 15906218149)) (lf 55530505183301) (lf 141302345474265)) (node (node (lf 3394471143134332141588) (lf 3162395) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 30239992635415) (lf 126458467762266) (lf 30239992635415) (lf 30239992635415)) (lf 12175256455500821782594) (lf 57731273498697))) (node (node (node (lf 873787397950718084) (lf 139104127639757) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 1187845) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665309) (lf 8265082710607389065360)) (node (node (lf 1433759) (lf 508967238281003088) (lf 1433759) (lf 1433759)) (node (lf 128104447385737) (lf 16912539772) (lf 128104447385737) (lf 128104447385737)) (lf 292768064666533920) (lf 68725987057755)) (node (node (lf 88520954929301) (lf 141304359002305) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819243183) (lf 14631207002) (lf 12819243183) (lf 12819243183)) (lf 56630151012419) (lf 7181492323)) (node (node (lf 6375612447) (lf 3326247) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558569) (lf 128658296356966) (lf 35737953558569) (lf 35737953558569)) (lf 1053962173263995074) (lf 62129453998121))) (node (node (node (lf 1237127) (lf 62129856929895) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 13422862408) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244527) (lf 48384015106068)) (node (node (lf 3422724115) (lf 132507057660081) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 13422960712) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728433) (lf 139103322218715)) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 62126769446953) (lf 131953610063926) (lf 62126769446953) (lf 62126769446953)) (lf 44535120453641) (lf 468429893160960036)) (node (node (lf 53328528793625) (lf 3309885) (lf 53328528793625) (lf 53328528793625)) (lf 106115288703145) (lf 15906480331) (lf 1080992018976014504))) (node (node (node (lf 368645) (lf 110620845065368920025317422) (lf 368645) (lf 368645)) (node (lf 127005875298467) (lf 17046741118) (lf 127005875298467) (lf 127005875298467)) (lf 96114251527134608856825886) (lf 729113)) (node (node (lf 86321931657363) (lf 2072757) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234859) (lf 17046839422) (lf 7315234859) (lf 7315234859)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 120409073901723) (lf 3293453) (lf 120409073901723) (lf 120409073901723)) (node (lf 8855301943827497320592) (lf 125357211287616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107132035269) (lf 495453140528414790)) (node (node (lf 123708011454621) (lf 3244363) (lf 123708011454621) (lf 123708011454621)) (lf 2287666513556575436826) (lf 6375989319) (lf 131407411765419)))) (node (node (node (node (lf 548883) (lf 68727060930605) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 3211631) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 101553901350691461298487312)) (node (node (lf 385031) (lf 9372026984762366017742) (lf 385031) (lf 385031)) (node (lf 101716168335525) (lf 14630838362) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751548574) (lf 423388948615217178)) (node (node (lf 10671546515) (lf 8523726942) (lf 10671546515) (lf 10671546515)) (node (lf 3288719403) (lf 119858042454056) (lf 3288719403) (lf 3288719403)) (lf 112713432342723) (lf 123709622460577)) (node (node (lf 14832345243) (lf 3178785) (lf 14832345243) (lf 14832345243)) (node (lf 252231819058266134) (lf 139652607492186) (lf 252231819058266134) (lf 252231819058266134)) (lf 120410416455883) (lf 62129454243881))) (node (node (node (lf 303109) (lf 132507057823917) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 10201636888) (lf 125906229469349) (lf 125906229469349)) (lf 106115557138589) (lf 745555)) (node (node (lf 1187857) (lf 141303419363565) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 10201735192) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421881) (lf 6241869853)) (node (node (lf 88520954929289) (lf 141304224686305) (lf 88520954929289) (lf 88520954929289)) (node (lf 16040452267) (lf 15704948842) (lf 16040452267) (lf 16040452267)) (lf 13490512067) (lf 7181459491)) (node (node (lf 4228112407) (lf 3309867) (lf 4228112407) (lf 4228112407)) (node (lf 3825655833) (lf 131957099724906) (lf 3825655833) (lf 3825655833)) (lf 6241755211) (lf 128108608659625))) (node (node (node (lf 40134926082057) (lf 69826572574823) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 15033475168) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211743) (lf 1769670)) (node (node (lf 5570224147) (lf 141303419117745) (lf 5570224147) (lf 5570224147)) (node (lf 129205167038635) (lf 15033573472) (lf 129205167038635) (lf 129205167038635)) (lf 141300197695649) (lf 139103322218701)) (node (node (lf 50031738740763) (lf 3293443) (lf 50031738740763) (lf 50031738740763)) (node (lf 91882494649641645356941328) (lf 109963645616186) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 3837319124235667931144) (lf 15638241477)) (node (node (lf 53330676293661) (lf 3350935) (lf 53330676293661) (lf 53330676293661)) (lf 864792845495992488) (lf 14832738501) (lf 61030211084331))) (node (node (node (lf 630829) (lf 132507192090855) (lf 630829) (lf 630829)) (node (lf 8486322021408760414342) (lf 1187975) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691405471) (lf 5973286937)) (node (node (lf 702645114753925252) (lf 68726792364093) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4094009381) (lf 102264782405656) (lf 4094009381) (lf 4094009381)) (lf 3615931174303144902723) (lf 1843297)) (node (node (lf 981886983952629915) (lf 3244303) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3959840803) (lf 138551351017536) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769540) (lf 495452590436827174)) (node (node (lf 8265006124671624773776) (lf 3211601) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 270248416591036442) (lf 14027448519) (lf 129758144315562)))) (node (node (node (node (lf 1335429) (lf 110016824881924623630434348) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 3252619) (lf 55528357404707) (lf 55528357404707)) (lf 11658900736126696767532) (lf 132505178595533)) (node (node (lf 647215) (lf 9372026984762097385646) (lf 647215) (lf 647215)) (node (lf 97318121824393) (lf 15301927012) (lf 97318121824393) (lf 97318121824393)) (lf 1581121) (lf 14765744330)) (node (node (lf 1253401) (lf 141304358887615) (lf 1253401) (lf 1253401)) (node (lf 3154468903) (lf 128654135607336) (lf 3154468903) (lf 3154468903)) (lf 918844288368394372) (lf 1153045214430691488)) (node (node (lf 12684861589) (lf 3178789) (lf 12684861589) (lf 12684861589)) (node (lf 101717107859607) (lf 131956428636256) (lf 101717107859607) (lf 101717107859607)) (lf 129207314784459) (lf 7584161893))) (node (node (node (lf 1351813) (lf 139104127590573) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 1474693) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084401006900703232156) (lf 6107586579)) (node (node (lf 663569) (lf 132507192074449) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 1474705) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389105) (lf 8389402717)) (node (node (lf 119309428007063) (lf 1157564759124345056) (lf 119309428007063) (lf 119309428007063)) (node (lf 8781505959783715651750) (lf 102266795671606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15503794375) (lf 59930162520133)) (node (node (lf 10805829783) (lf 3309873) (lf 10805829783) (lf 10805829783)) (node (lf 3825541145) (lf 139654083887216) (lf 3825541145) (lf 3825541145)) (lf 7315529805) (lf 132506789388489))) (node (node (node (lf 110512261243017) (lf 69826572574767) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 15436128358) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148527) (lf 14497136790)) (node (node (lf 10403094675) (lf 9445818464107209818288) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 15436226662) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545760) (lf 1135030266232520860)) (node (node (lf 87421711769747) (lf 3211529) (lf 87421711769747) (lf 87421711769747)) (node (lf 132503030849705) (lf 126456320278586) (lf 132503030849705) (lf 132503030849705)) (lf 119310502125765) (lf 15369543845)) (node (node (lf 87046201075363972919820304) (lf 3162439) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 864792845361676440) (lf 1695823) (lf 495455339820105802))) (node (node (node (lf 1679505) (lf 140203907735783) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 11275395112) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117047) (lf 123709622395033)) (node (node (lf 30238247673875) (lf 68726725247036) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686315) (lf 123155503644696) (lf 11879686315) (lf 11879686315)) (lf 111063963566275) (lf 53332689952801)) (node (node (lf 4093878299) (lf 3178773) (lf 4093878299) (lf 4093878299)) (node (lf 12416622757) (lf 125357748158536) (lf 12416622757) (lf 12416622757)) (lf 8560262142083443769480) (lf 130857454854342)) (node (node (lf 2617548835) (lf 3162463) (lf 2617548835) (lf 2617548835)) (lf 103916399583387) (lf 16040714439) (lf 68727060930667)))) (node (node (node (node (lf 1597575) (lf 132507057873069) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 1105925) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187757) (lf 123709085556937)) (node (node (lf 1695889) (lf 62129856946225) (lf 1695889) (lf 1695889)) (node (lf 101716705222821) (lf 15704580202) (lf 101716705222821) (lf 101716705222821)) (lf 35738222010401) (lf 14698496154)) (node (node (lf 3246879176145877778452) (lf 140754603065534) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 7449468967) (lf 12215287862) (lf 7449468967) (lf 7449468967)) (lf 1026932878649892996) (lf 6913040483)) (node (node (lf 1302559) (lf 3162407) (lf 1302559) (lf 1302559)) (node (lf 101167352037526) (lf 128658162139236) (lf 101167352037526) (lf 101167352037526)) (lf 129207314768067) (lf 7047258153))) (node (node (node (lf 188423) (lf 9298240007368015970476) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 12483338298) (lf 30239321546787) (lf 30239321546787)) (lf 9298010295745849426076) (lf 6241853509)) (node (node (lf 1712273) (lf 141303419347177) (lf 1712273) (lf 1712273)) (node (lf 58827831861283) (lf 12483436602) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744801) (lf 8389369933)) (node (node (lf 7969714099905612644488) (lf 1157563658807279808) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 62126769446959) (lf 123157516910646) (lf 62126769446959) (lf 62126769446959)) (lf 15503843527) (lf 59930430971941)) (node (node (lf 12819095703) (lf 3309875) (lf 12819095703) (lf 12819095703)) (lf 101717107974297) (lf 3984911095072614334532) (lf 1080992019110461640))) (node (node (node (lf 237585) (lf 69826438324303) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 16107217008) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705567) (lf 794713)) (node (node (lf 1677893651) (lf 811059) (lf 1677893651) (lf 1677893651)) (node (lf 1417261) (lf 16107315312) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 69825498701915)) (node (node (lf 120407060603027) (lf 3178765) (lf 120407060603027) (lf 120407060603027)) (node (lf 132504104607917) (lf 139650460008506) (lf 132504104607917) (lf 132504104607917)) (lf 114912455614601) (lf 57731273252903)) (node (node (lf 123705863954585) (lf 3293511) (lf 123705863954585) (lf 123705863954585)) (lf 34638710399003) (lf 7449747535) (lf 495454789460115498))) (node (node (node (lf 1417373) (lf 140203907735727) (lf 1417373) (lf 1417373)) (node (lf 26940786647049) (lf 12214919222) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309471) (lf 52233044189259)) (node (node (lf 10256632915856606773254) (lf 141304224653533) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879686309) (lf 131951596797976) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 436900847076114464)) (node (node (lf 6241394717) (lf 3162391) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163456660) (lf 138551887888456) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829979623499) (lf 130857387475110)) (node (node (lf 2886000675) (lf 3293535) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 62127843434569) (lf 59930565189709))))) (node (node (node (node (node (lf 286725) (lf 62129722662989) (lf 286725) (lf 286725)) (node (lf 3615787041520735256611) (lf 3309933) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738222026781) (lf 62128917192777)) (node (node (lf 385041) (lf 140203773485231) (lf 385041) (lf 385041)) (node (lf 3837174995301750325256) (lf 13422362631) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200551833759) (lf 52232909905947)) (node (node (lf 10671562903) (lf 1153060608667254972) (lf 10671562903) (lf 10671562903)) (node (lf 15906349229) (lf 102265856147496) (lf 15906349229) (lf 15906349229)) (lf 6778593349) (lf 123709890961569)) (node (node (lf 10805813403) (lf 3195163) (lf 10805813403) (lf 10805813403)) (node (lf 34638307581975) (lf 128657491050586) (lf 34638307581975) (lf 34638307581975)) (lf 12175328513094859710530) (lf 57731273498665))) (node (node (node (lf 1089541) (lf 139104127639725) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 1089553) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021037) (lf 8855378520966094717072)) (node (node (lf 1695903) (lf 508967238281003056) (lf 1695903) (lf 1695903)) (node (lf 101716705222793) (lf 17046683655) (lf 101716705222793) (lf 101716705222793)) (lf 292768064666468384) (lf 53332555816989)) (node (node (lf 84122774184073) (lf 141304358904033) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040468655) (lf 15033860192) (lf 16040468655) (lf 16040468655)) (lf 12027628456416746422278) (lf 6913024067)) (node (node (lf 2080595991) (lf 3162411) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558553) (lf 131956831289446) (lf 35737953558553) (lf 35737953558553)) (lf 1679437) (lf 7047028777))) (node (node (node (lf 1368199) (lf 69826572574827) (lf 1368199) (lf 1368199)) (node (lf 30239724199971) (lf 14630469637) (lf 30239724199971) (lf 30239724199971)) (lf 35738356244511) (lf 50583038361620)) (node (node (lf 5570207763) (lf 141303419314385) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 14630469649) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728417) (lf 123709890977949)) (node (node (lf 1269787) (lf 3227907) (lf 1269787) (lf 1269787)) (node (lf 91880723694654925561987088) (lf 138550679928886) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 44535120437257) (lf 486444291670442020)) (node (node (lf 53330676293663) (lf 3162431) (lf 53330676293663) (lf 53330676293663)) (lf 106115288703129) (lf 14027432133) (lf 1925227))) (node (node (node (lf 630789) (lf 110621361578709332567638062) (lf 630789) (lf 630789)) (node (lf 127005875364007) (lf 139271) (lf 127005875364007) (lf 127005875364007)) (lf 96114251522628260181950494) (lf 6510288969)) (node (node (lf 99516071190675) (lf 1876149) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703013) (lf 92369177608216) (lf 3288703013) (lf 3288703013)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 120409073868947) (lf 3326221) (lf 120409073868947) (lf 120409073868947)) (node (lf 3959873587) (lf 126456722931776) (lf 3959873587) (lf 3959873587)) (lf 128107668906181) (lf 495453140528414758)) (node (node (lf 123708011454617) (lf 3293515) (lf 123708011454617) (lf 123708011454617)) (lf 279256166205636650) (lf 7449731143) (lf 130857723322570)))) (node (node (node (node (lf 548899) (lf 68726792429645) (lf 548899) (lf 548899)) (node (lf 93469629776035) (lf 3285391) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311917) (lf 101553901350691461164236816)) (node (node (lf 647175) (lf 9372026984762366017710) (lf 647175) (lf 647175)) (node (lf 92919941079177) (lf 15033171975) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751483038) (lf 414381199000682522)) (node (node (lf 12282159251) (lf 8523726910) (lf 12282159251) (lf 12282159251)) (node (lf 3288719399) (lf 123156577386536) (lf 3288719399) (lf 3288719399)) (lf 125907571876035) (lf 141302345441441)) (node (node (lf 10805813397) (lf 3211553) (lf 10805813397) (lf 10805813397)) (node (lf 279253966913847318) (lf 125359358771296) (lf 279253966913847318) (lf 279253966913847318)) (lf 129206509478091) (lf 7047274569))) (node (node (node (lf 565253) (lf 139104396091597) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 11274616837) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472885) (lf 680003)) (node (node (lf 139273) (lf 132507192107217) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 11274616849) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421873) (lf 68725718605901)) (node (node (lf 101715631349911) (lf 141304224686273) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819226791) (lf 16107602032) (lf 12819226791) (lf 12819226791)) (lf 127007083520195) (lf 1876069)) (node (node (lf 6375596055) (lf 3178801) (lf 6375596055) (lf 6375596055)) (node (lf 35737953443865) (lf 138554169589866) (lf 35737953443865) (lf 35737953443865)) (lf 7315497035) (lf 132506789404873))) (node (node (node (lf 79790579942186610048679940) (lf 62129856897103) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 15301640197) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956087) (lf 14497136790)) (node (node (lf 3422773267) (lf 9445818464107210014928) (lf 3422773267) (lf 3422773267)) (node (lf 102816082649251) (lf 15301640209) (lf 102816082649251) (lf 102816082649251)) (lf 141300197630113) (lf 139103322218653)) (node (node (lf 50031738707987) (lf 3326211) (lf 50031738707987) (lf 50031738707987)) (node (lf 97318524526761) (lf 119859250413626) (lf 97318524526761) (lf 97318524526761)) (lf 3837319128084159971336) (lf 15638241445)) (node (node (lf 53330676293657) (lf 3195205) (lf 53330676293657) (lf 53330676293657)) (lf 864792845495992472) (lf 15906480325) (lf 59930565173323))) (node (node (node (lf 9887797121271134814212) (lf 140203907735787) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 10200743943) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117051) (lf 15101272265)) (node (node (lf 810733704834072708) (lf 8389492828) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7315234853) (lf 105563317338136) (lf 7315234853) (lf 7315234853)) (lf 13356277955) (lf 53332690051153)) (node (node (lf 1286173) (lf 3260687) (lf 1286173) (lf 1286173)) (node (lf 3959840787) (lf 139650862661696) (lf 3959840787) (lf 3959840787)) (lf 7969930299079227113608) (lf 131407277777063)) (node (node (lf 8265006124671624741008) (lf 3244369) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 279255615845777434) (lf 16040730831) (lf 130857655943338)))) (node (node (node (node (lf 1597573) (lf 132507057873125) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3187075) (lf 55528357437477) (lf 55528357437477)) (lf 11658900734477227884572) (lf 123709085573321)) (node (node (lf 9961593105864873607174) (lf 9372022478413690945710) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 15435874311) (lf 128104984289447) (lf 128104984289447)) (lf 35738356260913) (lf 14765744282)) (node (node (lf 18143619768329) (lf 17181958382) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228243499) (lf 131952670539816) (lf 4228243499) (lf 4228243499)) (lf 8412634141899923931268) (lf 1153045214430625952)) (node (node (lf 14832345237) (lf 3195173) (lf 14832345237) (lf 14832345237)) (node (lf 105015642742935) (lf 138553498501216) (lf 105015642742935) (lf 105015642742935)) (lf 120410416439491) (lf 62129454227529))) (node (node (node (lf 1613957) (lf 9298240007368016167116) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 12214255621) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401697964) (lf 6241804357)) (node (node (lf 1187977) (lf 132507192074417) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 12214255633) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 6510321693)) (node (node (lf 119307817394325) (lf 1157564759124345024) (lf 119307817394325) (lf 119307817394325)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (lf 13893165251) (lf 59930162520101)) (node (node (lf 12819112095) (lf 3162419) (lf 12819112095) (lf 12819112095)) (node (lf 11511056563710617518104) (lf 139654889193596) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 6241755205) (lf 132506789388457))) (node (node (node (lf 6198790635083801870468) (lf 69826438324327) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 15704342533) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148511) (lf 1622166)) (node (node (lf 10403111059) (lf 9445818464106941382832) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 15704342545) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 1135028616763637916)) (node (node (lf 102815008792731) (lf 3227913) (lf 102815008792731) (lf 102815008792731)) (node (lf 132504104607919) (lf 128655343566906) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 106113677910173) (lf 3211591) (lf 106113677910173) (lf 106113677910173)) (lf 1531963) (lf 5436465227) (lf 495455339820105770))) (node (node (node (lf 1286277) (lf 132507192058063) (lf 1286277) (lf 1286277)) (node (lf 22542605918217) (lf 1474567) (lf 22542605918217) (lf 22542605918217)) (lf 140200686117039) (lf 123159866572952)) (node (node (lf 30238650343447) (lf 17249050861) (lf 30238650343447) (lf 30238650343447)) (node (lf 11611234469) (lf 125354526933016) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 53332555735073)) (node (node (lf 6241361947) (lf 3195157) (lf 6241361947) (lf 6241361947)) (node (lf 103915996881045) (lf 126457259802696) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443753096) (lf 130857454854310)) (node (node (lf 2885984291) (lf 3211615) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 1071971074416656582) (lf 62129722712141)))) (node (node (node (node (lf 1335443) (lf 139104127639781) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 1089543) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187741) (lf 132505178579145)) (node (node (lf 1302663) (lf 62129856716849) (lf 1302663) (lf 1302663)) (node (lf 97318121808009) (lf 16107044871) (lf 97318121808009) (lf 97318121808009)) (lf 35738221944865) (lf 1810525)) (node (node (lf 3246879172297385738248) (lf 17114710206) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 7449600047) (lf 12483723322) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 7181475939)) (node (node (lf 2214846491) (lf 3211559) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552431766) (lf 131956697071716) (lf 855785096552431766) (lf 855785096552431766)) (lf 981897982156300482) (lf 57731139051561))) (node (node (node (lf 319495) (lf 9298226494919463764140) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 12885426181) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808193998979228) (lf 6241689621)) (node (node (lf 1204243) (lf 132507057856721) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 12885426193) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171361) (lf 8389369885)) (node (node (lf 7969822190145161576596) (lf 3162371) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737416605737) (lf 125356540198966) (lf 35737416605737) (lf 35737416605737)) (lf 8486430125394151096454) (lf 59930162274341)) (node (node (lf 855771900802187414) (lf 3178809) (lf 855771900802187414) (lf 855771900802187414)) (lf 106115288719529) (lf 14027432139) (lf 1080992019110461608))) (node (node (node (lf 368657) (lf 69826438324271) (lf 368657) (lf 368657)) (node (lf 127005875314855) (lf 16912449541) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672815) (lf 6510288921)) (node (node (lf 1946329107) (lf 679987) (lf 1946329107) (lf 1946329107)) (node (lf 3288703019) (lf 16912449553) (lf 3288703019) (lf 3288703019)) (lf 4765294659) (lf 53332690034719)) (node (node (lf 120409073885339) (lf 3195149) (lf 120409073885339) (lf 120409073885339)) (node (lf 132504104607913) (lf 109964048269376) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906183) (lf 61029808365607)) (node (node (lf 123708011454623) (lf 3342663) (lf 123708011454623) (lf 123708011454623)) (lf 33539064487963) (lf 5302214727) (lf 131407546245323))) (node (node (node (lf 1679517) (lf 140203773485287) (lf 1679517) (lf 1679517)) (node (lf 31338833158153) (lf 12482723847) (lf 31338833158153) (lf 31338833158153)) (lf 140200551866551) (lf 52233044189211)) (node (node (lf 87421443301523) (lf 141304224522429) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685025453) (lf 138548666662936) (lf 12685025453) (lf 12685025453)) (lf 5167947843) (lf 436900846807679008)) (node (node (lf 4093878293) (lf 3211543) (lf 4093878293) (lf 4093878293)) (node (lf 1499191) (lf 139651399532616) (lf 1499191) (lf 1499191)) (lf 50033081278531) (lf 1908841)) (node (node (lf 3422871587) (lf 3318163) (lf 3422871587) (lf 3422871587)) (lf 103366643761306) (lf 62128917192783) (lf 59930565189677))))) (node (node (node (node (node (lf 548869) (lf 62129722662957) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 3342701) (lf 11208532131) (lf 11208532131)) (lf 68723839311931) (lf 101553310987325458780586000)) (node (node (lf 647185) (lf 140203773452495) (lf 647185) (lf 647185)) (node (lf 3837174995301750308872) (lf 13422878792) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 7084410014100092207262) (lf 423388948615282762)) (node (node (lf 12282175639) (lf 2089087) (lf 12282175639) (lf 12282175639)) (node (lf 8707709976289488486564) (lf 105564391079976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6778626117) (lf 141302345474257)) (node (node (lf 10537361557) (lf 3244315) (lf 10537361557) (lf 10537361557)) (node (lf 279253966913945638) (lf 131956025983066) (lf 279253966913945638) (lf 279253966913945638)) (lf 12175328519692063703115) (lf 7584161895))) (node (node (node (lf 73733) (lf 139104396091621) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 1187973) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021021) (lf 8855446076609906966672)) (node (node (lf 1695919) (lf 508967238012370992) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 17046757502) (lf 128105521225897) (lf 128105521225897)) (lf 292768064398032928) (lf 6241869901)) (node (node (lf 101715094462613) (lf 141304358904001) (lf 101715094462613) (lf 101715094462613)) (node (lf 11745452199) (lf 15302295652) (lf 11745452199) (lf 11745452199)) (lf 12027736546106338197510) (lf 6913024035)) (node (node (lf 4228112411) (lf 3195179) (lf 4228112411) (lf 4228112411)) (node (lf 4362543159) (lf 138553901154406) (lf 4362543159) (lf 4362543159)) (lf 5436448843) (lf 132506789404901))) (node (node (node (lf 1630343) (lf 62129856929871) (lf 1630343) (lf 1630343)) (node (lf 56628003266595) (lf 14630821978) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956091) (lf 50583441014804)) (node (node (lf 1812127763) (lf 141303419314353) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 14630920282) (lf 102815948431523) (lf 102815948431523)) (lf 106115288670369) (lf 139103053766861)) (node (node (lf 32437673631771) (lf 3252619) (lf 32437673631771) (lf 32437673631771)) (node (lf 91882494582086001678942224) (lf 139650191573046) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 3837319128084159971396) (lf 486445941139210276)) (node (node (lf 35736342732825) (lf 3277119) (lf 35736342732825) (lf 35736342732825)) (lf 101716973658265) (lf 14832771277) (lf 61030211084387))) (node (node (node (lf 368669) (lf 110621361578709332299202606) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 1187847) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691405495) (lf 53332287234073)) (node (node (lf 99516339626131) (lf 16913301684) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094042157) (lf 12080840728) (lf 4094042157) (lf 4094042157)) (lf 5570617411) (lf 12913153249393756454942)) (node (node (lf 837756402579759250) (lf 3162383) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3691405347) (lf 128655746220096) (lf 3691405347) (lf 3691405347)) (lf 128107668971721) (lf 468430992672604198)) (node (node (lf 7084274890716363292816) (lf 3342667) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 279256166205636634) (lf 7449862223) (lf 130857723322538)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792429613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3309935) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 114912858317001)) (node (node (lf 385055) (lf 8855513644349823500462) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 15033491552) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588483047582) (lf 423388398255423514)) (node (node (lf 12282224791) (lf 8523595838) (lf 12282224791) (lf 12282224791)) (node (lf 4228259887) (lf 125355600674856) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 1153045214430691536)) (node (node (lf 12684894365) (lf 3277089) (lf 12684894365) (lf 12684894365)) (node (lf 279253416822489110) (lf 126458870415456) (lf 279253416822489110) (lf 279253416822489110)) (lf 120410282221763) (lf 7047274537))) (node (node (node (lf 1122437) (lf 139104396091565) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 11275378728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472877) (lf 679955)) (node (node (lf 270353) (lf 132507192107185) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 11275477032) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421857) (lf 68725718605853)) (node (node (lf 119307817394327) (lf 141304224555201) (lf 119307817394327) (lf 119307817394327)) (node (lf 16040452263) (lf 16912908412) (lf 16040452263) (lf 16040452263)) (lf 13893181639) (lf 59930430972003)) (node (node (lf 6375858207) (lf 3211569) (lf 6375858207) (lf 6375858207)) (node (lf 4362543145) (lf 139653681234026) (lf 4362543145) (lf 4362543145)) (lf 5436448837) (lf 132506789404841))) (node (node (node (lf 79791760533807327459983364) (lf 62129856897071) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 15301910628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956079) (lf 1769622)) (node (node (lf 3025491222364862709779) (lf 9445818464107210014896) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129204361715875) (lf 15302008932) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 1135030266232520908)) (node (node (lf 10404224882845128286226) (lf 3350935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106114751783085) (lf 123157785346106) (lf 106114751783085) (lf 106114751783085)) (lf 3837319128084159954952) (lf 15906676901)) (node (node (lf 87045020344130017658339344) (lf 3227973) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 833265998702641304) (lf 15906611405) (lf 59930564976683))) (node (node (node (lf 1286289) (lf 132507192090831) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 10201653272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691372719) (lf 15101272217)) (node (node (lf 810733705035423876) (lf 8389492796) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7315365933) (lf 109961363914776) (lf 7315365933) (lf 7315365933)) (lf 13624713411) (lf 53332690051105)) (node (node (lf 2214830107) (lf 3293455) (lf 2214830107) (lf 2214830107)) (node (lf 11289668611578869858322) (lf 119860189937736) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 8265006124671490523280) (lf 3342673) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105016045559979) (lf 13893198023) (lf 1941613)))) (node (node (node (node (lf 1204359) (lf 139104396091627) (lf 1204359) (lf 1204359)) (node (lf 10773096719422698307588) (lf 3219847) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 11658900736126696652828) (lf 132505178595529)) (node (node (lf 1302673) (lf 1974385) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 15436144742) (lf 128105521160359) (lf 128105521160359)) (lf 35738356260897) (lf 120960977551514)) (node (node (lf 18143619751945) (lf 140754603065534) (lf 18143619751945) (lf 18143619751945)) (node (lf 7449468971) (lf 138549740404776) (lf 7449468971) (lf 7449468971)) (lf 1026930679425286276) (lf 1153045214162190496)) (node (node (lf 14832607389) (lf 3227941) (lf 14832607389) (lf 14832607389)) (node (lf 104465954168998) (lf 139653010145376) (lf 104465954168998) (lf 104465954168998)) (lf 129206509461699) (lf 62129454227497))) (node (node (node (lf 1105927) (lf 9298240007368016167084) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 12214902838) (lf 1368103) (lf 1368103)) (lf 9298023808194401697948) (lf 6241804309)) (node (node (lf 1319057) (lf 141303419363537) (lf 1319057) (lf 1319057)) (node (lf 58827831877675) (lf 12215001142) (lf 58827831877675) (lf 58827831877675)) (lf 106115691323553) (lf 68725987057741)) (node (node (lf 119309428007061) (lf 1157564759124213952) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737416622121) (lf 109963377180726) (lf 35737416622121) (lf 35737416622121)) (lf 127007486173379) (lf 55531981545509)) (node (node (lf 10671579287) (lf 3195187) (lf 10671579287) (lf 10671579287)) (lf 106115288719541) (lf 7315497029) (lf 128108474212521))) (node (node (node (lf 7379382255801213173892) (lf 61030076833871) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 15704563818) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705591) (lf 1777753)) (node (node (lf 84672462880915) (lf 9445818463007429755056) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053937981860438178) (lf 15704662122) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 1135030266232406172)) (node (node (lf 120407194837147) (lf 3293449) (lf 120407194837147) (lf 120407194837147)) (node (lf 106114751766697) (lf 131953878499386) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013063) (lf 1892455)) (node (node (lf 123705863954589) (lf 3227975) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399027) (lf 5436465223) (lf 495455339819909162))) (node (node (node (lf 1417349) (lf 132507192058031) (lf 1417349) (lf 1417349)) (node (lf 26940786663433) (lf 1474695) (lf 26940786663433) (lf 26940786663433)) (lf 140200686117023) (lf 1794139)) (node (node (lf 30238650327059) (lf 17249050845) (lf 30238650327059) (lf 30238650327059)) (node (lf 12684992683) (lf 126454038577176) (lf 12684992683) (lf 12684992683)) (lf 42336097181763) (lf 436900847076180048)) (node (node (lf 2214830101) (lf 3227925) (lf 2214830101) (lf 2214830101)) (node (lf 12685058213) (lf 128656283091016) (lf 12685058213) (lf 12685058213)) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 3422855203) (lf 3244383) (lf 3422855203) (lf 3422855203)) (lf 104466222637226) (lf 1712209) (lf 62129722712109)))) (node (node (node (node (lf 1597587) (lf 130307900350669) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 1106053) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472891) (lf 132506252353741)) (node (node (lf 1433735) (lf 62129722695761) (lf 1433735) (lf 1433735)) (node (lf 128104984289445) (lf 16107233392) (lf 128104984289445) (lf 128104984289445)) (lf 2398355985748246003744) (lf 6510321755)) (node (node (lf 3246879176145877778440) (lf 141304359002353) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 11879702699) (lf 12886376512) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 6778806339)) (node (node (lf 2214846487) (lf 3227943) (lf 2214846487) (lf 2214846487)) (node (lf 104465886920854) (lf 138553766936676) (lf 104465886920854) (lf 104465886920854)) (lf 1053955576194228418) (lf 7584161865))) (node (node (node (lf 581639) (lf 9298240007367613317292) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 12885991488) (lf 30239724216359) (lf 30239724216359)) (lf 1564735) (lf 50583441129540)) (node (node (lf 1543675923) (lf 132507057856689) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 12886089792) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728441) (lf 105181121531399715726917660)) (node (node (lf 7969822186296669536392) (lf 3187075) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 62125695672361) (lf 126456051843126) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 486445941139456068)) (node (node (lf 1318945) (lf 3178813) (lf 1318945) (lf 1318945)) (lf 106115288719513) (lf 13758980293) (lf 1049465172316979368))) (node (node (node (lf 630801) (lf 69826438291535) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 16912523388) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672799) (lf 729161)) (node (node (lf 1946361877) (lf 6577340466) (lf 1946361877) (lf 1946361877)) (node (lf 3020251173) (lf 16912621692) (lf 3020251173) (lf 3020251173)) (lf 5033730115) (lf 69825498701903)) (node (node (lf 102815008776339) (lf 3244301) (lf 102815008776339) (lf 102815008776339)) (node (lf 7084346957107568115856) (lf 119859653066816) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119310502125705) (lf 56631493189671)) (node (node (lf 106113677893785) (lf 3162443) (lf 106113677893785) (lf 106113677893785)) (lf 34638576115755) (lf 6375989323) (lf 131407546245291))) (node (node (node (lf 1679533) (lf 131407411994831) (lf 1679533) (lf 1679533)) (node (lf 57727649128457) (lf 12483354682) (lf 57727649128457) (lf 57727649128457)) (lf 140200551866543) (lf 51133398278219)) (node (node (lf 100615582834835) (lf 16980484317) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906250925) (lf 139648178307096) (lf 15906250925) (lf 15906250925)) (lf 6778560579) (lf 436899747296051232)) (node (node (lf 6241361941) (lf 3227927) (lf 6241361941) (lf 6241361941)) (node (lf 34638441930791) (lf 123159932829786) (lf 34638441930791) (lf 34638441930791)) (lf 58829979639883) (lf 62129454243941)) (node (node (lf 6644097059) (lf 3342687) (lf 6644097059) (lf 6644097059)) (lf 104466155389082) (lf 53331750395977) (lf 68726792478797))))) (node (node (node (node (node (lf 286739) (lf 68727060930637) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 3162479) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 101553901283135817486237712)) (node (node (lf 253959) (lf 140203773452463) (lf 253959) (lf 253959)) (node (lf 97318121824421) (lf 14630469639) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751548590) (lf 423388948615282714)) (node (node (lf 100615985488019) (lf 69826438225983) (lf 100615985488019) (lf 100615985488019)) (node (lf 1433647) (lf 109962437656616) (lf 1433647) (lf 1433647)) (lf 97926681079912863791333380) (lf 123709890896033)) (node (node (lf 12684861595) (lf 3277083) (lf 12684861595) (lf 12684861595)) (node (lf 279253966913945622) (lf 138553095848026) (lf 279253966913945622) (lf 279253966913945622)) (lf 113813212455107) (lf 62129454243913))) (node (node (node (lf 172037) (lf 132507057823949) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 10200743941) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138605) (lf 8855446076609906933904)) (node (node (lf 927837191354318982) (lf 508966138500743216) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 10200743953) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292766964886405152) (lf 8389369947)) (node (node (lf 119307280507029) (lf 141304358772929) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226795) (lf 15436513382) (lf 12819226795) (lf 12819226795)) (lf 113812943986883) (lf 7181459523)) (node (node (lf 6375596059) (lf 3260715) (lf 6375596059) (lf 6375596059)) (node (lf 3825655849) (lf 139653412798566) (lf 3825655849) (lf 3825655849)) (lf 5167996997) (lf 128108608659657))) (node (node (node (lf 1122313) (lf 62129856929839) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 15033171973) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211759) (lf 14564253847)) (node (node (lf 3422740499) (lf 132506789224625) (lf 3422740499) (lf 3422740499)) (node (lf 129204227498147) (lf 15033171985) (lf 129204227498147) (lf 129204227498147)) (lf 141300197695665) (lf 139103053766813)) (node (node (lf 50031738724379) (lf 3260675) (lf 50031738724379) (lf 50031738724379)) (node (lf 91882494649641645491191824) (lf 105565599039546) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 3246987285079943315464) (lf 15906709733)) (node (node (lf 53328528777241) (lf 3309887) (lf 53328528777241) (lf 53328528777241)) (lf 106115288604825) (lf 15906513101) (lf 61030211084363))) (node (node (node (lf 630813) (lf 110621361574202983892762670) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 1105937) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405487) (lf 6510288921)) (node (node (lf 99516339658901) (lf 2072701) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315267629) (lf 100065759117336) (lf 7315267629) (lf 7315267629)) (lf 5570650179) (lf 12913288357932668928030)) (node (node (lf 981871590655615122) (lf 3211535) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3691405331) (lf 131954281152576) (lf 3691405331) (lf 3691405331)) (lf 128107668906121) (lf 495453140528185382)) (node (node (lf 8264866511433774596240) (lf 3178833) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 279256166205571098) (lf 14027448523) (lf 1071986469458493610)))) (node (node (node (node (lf 1204357) (lf 110016382146554406048989228) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 3342703) (lf 55528088969251) (lf 55528088969251)) (lf 11658630518499585654812) (lf 123709085573325)) (node (node (lf 647199) (lf 9372026984762365821102) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 15301640199) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 121510733373595)) (node (node (lf 6715326495144419672198) (lf 69826371108926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449485359) (lf 126455112319016) (lf 7449485359) (lf 7449485359)) (lf 125907840344261) (lf 1013430876934635680)) (node (node (lf 14832378013) (lf 3326241) (lf 14832378013) (lf 14832378013)) (node (lf 105015777091735) (lf 128657893703776) (lf 105015777091735) (lf 105015777091735)) (lf 129206375243971) (lf 57731273269289))) (node (node (node (lf 1220741) (lf 139104127590605) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 1474565) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139101174472861) (lf 6107586627)) (node (node (lf 401425) (lf 141303419363561) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 1474577) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744829) (lf 6510321741)) (node (node (lf 119307280507017) (lf 141303419248833) (lf 119307280507017) (lf 119307280507017)) (node (lf 16040583343) (lf 17047126142) (lf 16040583343) (lf 16040583343)) (lf 127007486189767) (lf 57731139264581)) (node (node (lf 10805829787) (lf 3260721) (lf 10805829787) (lf 10805829787)) (node (lf 4362543129) (lf 138554572243056) (lf 4362543129) (lf 4362543129)) (lf 6241787981) (lf 128108608430249))) (node (node (node (lf 79791760605864921497911300) (lf 69826572574799) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 15435874309) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823350956063) (lf 14497136790)) (node (node (lf 10134659219) (lf 8892402629997261095088) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 15435874321) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545776) (lf 1008927827197264028)) (node (node (lf 10404368998033204142098) (lf 3178761) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106114751783081) (lf 125356808634426) (lf 106114751783081) (lf 106114751783081)) (lf 114912455614661) (lf 130307497435301)) (node (node (lf 87046200935750735069642768) (lf 3342661) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 864792845495894168) (lf 8707854109071898132676) (lf 61030076801067))) (node (node (node (lf 1417361) (lf 132507192090799) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 11274616839) (lf 1384489) (lf 1384489)) (lf 106115691372703) (lf 14564270233)) (node (node (lf 1237015) (lf 8389361724) (lf 1237015) (lf 1237015)) (node (lf 3984766962290204688420) (lf 119856968712216) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 13624729795) (lf 53332690018385)) (node (node (lf 1946378261) (lf 3326223) (lf 1946378261) (lf 1946378261)) (node (lf 12685090997) (lf 123158724870216) (lf 12685090997) (lf 12685090997)) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 1335331) (lf 3342685) (lf 1335331) (lf 1335331)) (lf 105016045559963) (lf 16040714443) (lf 62129722712165)))) (node (node (node (node (lf 1335431) (lf 132507057873101) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 57349) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115557187765) (lf 132506252353743)) (node (node (lf 1433745) (lf 62129856946257) (lf 1433745) (lf 1433745)) (node (lf 128104447402121) (lf 15704342535) (lf 128104447402121) (lf 128104447402121)) (lf 35738356162593) (lf 120960977551514)) (node (node (lf 31337759285257) (lf 17181958334) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228243495) (lf 139649252048936) (lf 4228243495) (lf 4228243495)) (lf 1026932878448541828) (lf 9445746396616225063072)) (node (node (lf 8117414157133615939732) (lf 3309861) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104465954168982) (lf 126459138850916) (lf 104465954168982) (lf 104465954168982)) (lf 129207314800843) (lf 7047258185))) (node (node (node (lf 73735) (lf 8855504637150434525356) (lf 73735) (lf 73735)) (node (lf 25841275035683) (lf 12482723845) (lf 25841275035683) (lf 25841275035683)) (lf 9298023808194401632412) (lf 5570600981)) (node (node (lf 1450129) (lf 132507191877809) (lf 1450129) (lf 1450129)) (node (lf 58827831894059) (lf 12482723857) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744817) (lf 68725987057693)) (node (node (lf 6789122479188201341064) (lf 1157564758318907584) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62125695688745) (lf 119858981978166) (lf 62125695688745) (lf 62125695688745)) (lf 15503777987) (lf 59930430971973)) (node (node (lf 12819095707) (lf 3277107) (lf 12819095707) (lf 12819095707)) (lf 101717107974313) (lf 7315628109) (lf 132506789159081))) (node (node (node (lf 7379454313395251101828) (lf 61030076833839) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 16107044869) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705583) (lf 6510288969)) (node (node (lf 1220629) (lf 811091) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 16107044881) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602263833815416992) (lf 53332690034767)) (node (node (lf 102814874558611) (lf 3326217) (lf 102814874558611) (lf 102814874558611)) (node (lf 132503030833321) (lf 138550948364346) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035271) (lf 61029942616103)) (node (node (lf 106113677910169) (lf 3260743) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399019) (lf 6376005711) (lf 486447590205374506))) (node (node (node (lf 1679493) (lf 140203907735759) (lf 1679493) (lf 1679493)) (node (lf 57727649128487) (lf 12214255623) (lf 57727649128487) (lf 57727649128487)) (lf 105015911309487) (lf 52233044189267)) (node (node (lf 10256524826167014998022) (lf 17249050813) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15906218155) (lf 128653061865496) (lf 15906218155) (lf 15906218155)) (lf 4899512387) (lf 436900847076180000)) (node (node (lf 4093911069) (lf 3277077) (lf 4093911069) (lf 4093911069)) (node (lf 12148056213) (lf 131954818023496) (lf 12148056213) (lf 12148056213)) (lf 50032947060803) (lf 127558852591782)) (node (node (lf 6644080675) (lf 3277151) (lf 6644080675) (lf 6644080675)) (lf 104466222637210) (lf 53331750412361) (lf 68726792478821)))) (node (node (node (node (lf 1597603) (lf 130307900350637) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 139269) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665325) (lf 132506252353737)) (node (node (lf 1695879) (lf 62129722499121) (lf 1695879) (lf 1695879)) (node (lf 128105521160357) (lf 16912449543) (lf 128105521160357) (lf 128105521160357)) (lf 292768064666533936) (lf 53332555817037)) (node (node (lf 3246879176145877762056) (lf 141304359002337) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 11879702695) (lf 13423247432) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 6778806307)) (node (node (lf 4228128799) (lf 3309863) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 139653278580836) (lf 1515577) (lf 1515577)) (lf 1053962173398221003) (lf 7584161833))) (node (node (node (lf 1122439) (lf 1957999) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 13422362629) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244535) (lf 50583441129492)) (node (node (lf 1812111379) (lf 141303419347121) (lf 1812111379) (lf 1812111379)) (node (lf 10994736881380318609451) (lf 13422362641) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115557105825) (lf 123709890977997)) (node (node (lf 7969822190145161576584) (lf 3195139) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 62126769446957) (lf 128655075131446) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 486445941139456036)) (node (node (lf 35736342749209) (lf 3277117) (lf 35736342749209) (lf 35736342749209)) (lf 101717107875993) (lf 14832738507) (lf 1080992019110232232))) (node (node (node (lf 237573) (lf 69826438291503) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 17046683653) (lf 127005338427555) (lf 127005338427555)) (lf 96111964126363120197550110) (lf 5973286937)) (node (node (lf 10182728842672787832836) (lf 2072805) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009387) (lf 17046683665) (lf 4094009387) (lf 4094009387)) (lf 5570601027) (lf 69825498701855)) (node (node (lf 120407194820755) (lf 3260685) (lf 120407194820755) (lf 120407194820755)) (node (lf 8855234388183685070992) (lf 123158187999296) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595147913) (lf 61029808136231)) (node (node (lf 123705863938201) (lf 3195211) (lf 123705863938201) (lf 123705863938201)) (lf 34638576115739) (lf 7449731147) (lf 130307900137643))) (node (node (node (lf 918828892453732484) (lf 131407411994799) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750325284) (lf 12885426183) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551866527) (lf 51133398278171)) (node (node (lf 10268893331) (lf 16980484285) (lf 10268893331) (lf 10268893331)) (node (lf 12684992677) (lf 12080971816) (lf 12684992677) (lf 12684992677)) (lf 5167980613) (lf 123709890961617)) (node (node (lf 6241624093) (lf 3277079) (lf 6241624093) (lf 6241624093)) (node (lf 34638307680295) (lf 125358956118106) (lf 34638307680295) (lf 34638307680295)) (lf 58829979607107) (lf 7047274597)) (node (node (lf 3422904355) (lf 3178861) (lf 3422904355) (lf 3422904355)) (lf 1548349) (lf 62127843418185) (lf 68726792478765))))))
set_option maxRecDepth 524288 in
private def p2438093 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc4754d05817202dc682877b0f3a2b6446a8d0b8fda23aa682cad51a0a34265668d0791c62ac2682c71b0fee3402681c7f111d53406281873c99ff024c430896d13f628324eeca1313b910d627685bd0a2d10ce21a80790865325e30e8c9699fb0eec67dc25b055d31362178c4c99f321d412f877299ef0eec1ca4cf583c21b2c3884cc18a723302679c5cd00fe1b2c41d4cf18b921442677c53719da1dc4329887510e604340534ced803e14dc3b8877710ea0992675c5c90a2d33a643a88d299cf012408f4ce58d321a4432980d30d8e0592671c64d0aaa194a670c1b10372134a5f7c6c717dd337e29984f099bb11c448b4cdb878e078c09f4cd98ce21c5266bc52f0ee133563d5877299a714c43284c1f945e00045138c4f0cda291c32a8ca9183d33461ad84ce999f19bc3264ccd84a20ab2665c66f198533261298398998f096c1cc4cc5907e242a661c52d0ca133064398770997b20fc4844cbb846a1de265ac261073132ce28d8778990b08d41c24c7d94a61fdc5254c77861e1292627c0ef0c993126225890a988308d43b94c3f889624324e2c341050925be6428a4e928b024c22f896b141627122a3c2350ecd018e222890c80bf1b04481400192de28cc0318a3b01de28bc1da839900020ec4515825b149e30fc620400192de28cc0318a3b01de28bc62a847114be10f4330805f143e009c0128001142e243408f81ab196a03e40e8897914262622031c063075e19840778cba80c70ebc33080ef004e00940318a5f023e072c523892314ae151c65e8a4e8a8f00ac01287850c9a19ac6248a3e80c70ebc517896f146619840778063143e00ac01380250002285c08f819d039603e4523897912fa24f44a289e712d2313c527864d0cd628fc329851b0a8e314c659860898a7175c63b4c4f989e10f41ce8397046a0edc6298a2a92df03bc3308a2f12de307c1d48027004a047c0de8ca918fa291a65fc3c118c931f60158027004a31f2628c3c118a132f6659865293e3284c4f84cbb8056009c012811f037a072c5238c7d8c9a19ac3228a3f0d36194c389851b0bea151a4b7ca2f12de307c51d866118fa297c4938ca9148d32de1a784cc996700ac012851b0a6232cc51f4ca98056009c6544c7d98fa28ba642cc39149531f601280270752198408f8a3b01e603bc02f8a1f0056285c65b8a4703a224bc4c48a57127a259463e890b1212116c049864d0bc2175c3358c8498fb287c50b8c7c996f241401280270752198408f81bd11ce00a43748931196a2434484843d0706115441f8a37082e32e45158c53050232dc527877b0ee132e61e0835b099932de014802518a60a0452787a30a6228fa65ac02b004e1bb4322496f81e6198407783a90056009c012811f0396291c326866b147e190461288db12de297c491865314ae146c659c79d0a9125be50f8a170896242c48683850bca1b9418c89fd129b024c4a6896e9963243c252889b0df532be30186fa995b058c34c4cab89d614ea654c6b10c89329e301854c994b058c1fe4ca3904e01fa650c85d1211327e1d4811e993b1b744874c9b8fda23b264cc82b11a9325e41388d498e720ac6394c9588e23152649c84919231c643b04c8f8e321d92646c465072d322e12d8772991311ec1fb4c87910a244a642c547147d320e29887709903217c4854c3f8efe30fa63fc32b014d31f64278851012531ee28d876098f31b7437d8c778bb2242263ac66b0c9931ce416807e98e3214c3b44c6f86c60e124c0ca13130131b61ff84a098d724342f2890a930728544c14c69883a0fda633c5e3121131961ad84d498c71e14630c7210ec5317e20288ee98bb165c34c4831906201fa62dc5370ca5314e3c68c5298b311ac5eb4c578db2243262ac3b5072d314e01480250501313e50f8a17121a242c2f28c4e98a30d6c26b4c4f90be024a626c42d00fd312e1db839898931524623c51b0ca531161e082290551310e424890a988330e461fc8e3149530e638c8c38987b20045254c3b91ae190261cc02b00521d0261bc6a111dd30d628f876098671c8460b499d94222672618c6d70bf61a7437a4c2f8a621dda616c029004a0a12615c96913ab28444ea4c298e422372613c8531215309601580270c521902611c927184319ac38a4c1d8056009460e4c1f91c2296a60ec5490baa15324d3c9871416269a60dc5030e81306638c873e982f18a446e4c0d8be2303260ac2d10fd5304e38d87ef0fa5304643487ea981f1c6c3fb87d0981b0cbc0534c0b8b320b440104c098e361f62603c8411719301643b8c03923a244a600c84111412ffe0a983f697fb11fc48d4bfb82c61a4a5fcc46907ed2fde120838497eb17343f14bf38caa19225f8c93f00192fbe362807e97db1f943f583030b8201fa5f5c32b0415259e4b38be980d6256e4a0895a97cf21043b1493b927600325f2c5990fd12f8e006806b1276284c4ac4be18f221cfa5efc9651426279a5eec76517192f6e411882100fd2f662cb869097af105c1fb4bd588aa242a5e9c5310c912f462818b6e8a4f149c5e7c59309e12f36123824917970034049893f142a259a5e4c96701252f1e1b188dc978b13b43f14bc3820a193a5e0c531177f096c3bb4bbd964e1e145954bbb96660eb45804bb996322ede1d28b1c976b2ed45cb878517352ed63bf87911745) (ReplayFast.packedGroup 6 0x38d60d7818303cd38ce0ed8161037538c61598c129c5f060c1fb4e2d8d36340a715c3ff11d938a640088ec9c4f14cc3244e25902620544724e238d4223aa710c59509e1387e497861f11a538761fe83f5030e2fb270dc4170999328e3f687e4906b20a46514833906601f441a49d19426274270cc71910921d8a70bc25b072938563ca8d649c270d8c22a83e49c232f544858e0f888a2cca244c2610739121e24480a1090d383635b88ef02ee1bda705c47918191b2e36486cb00fd382634e86d91ad912f625e84af072910c603d807d0861381e30188410f0e1fc44504e058efe1d92701c46f02020e5a700cb53080a2d926ffc5c70c4137f638c8d009bf70d8c6fcc43f070937de2818b6c98ff010c63f4df590f211f448a4df386a221e44694df18cae18a46b14def8906245a6e8c1b90ca536de38c871b1741259650989649b2313b42ce4d8590e22b626bfc3a5070d35be48d891308d624e2503ca13140d34d623d839c9a1308d43b24d058682229a605c77d0e791b3e6918d6f0d9e195432681050cc22aa2367cadd1afe35bc03680710daa341434d88eb11de0bb43f68d0915b21b3c5128a690e0224bc3268649157a042c0828c5f15522ae45588c0b0a6e14c4471802115822b340f78503101618f469a86449817146c5688c0b0efe3752605cad11b0a2b845128a691b221d844298ad50fc6302c3f24d9195a220fc3b08d858e3237526bfcd0515c22b746848ad90d9e02e405b80b5012e01b45128a69013201c434d88eb11de1fb46c883ff11a223545688893107e1dec485843d09a62af462f8d7f15722ac4347816307ea0b444718021159a1b5438c87150ec219ac28d851909e135be6828ae115ba342456c869b156a35bc05c80b7016a23ac47787ed07fe234441f890b087a112c6c24d91817202dc3f688d111aa21a43d28d9115a935be55a8d0515c22b746848ad9017202dc03680710d3636dc6b786d50e0224bc3268649157a03bc298844b15821974475890b070e1fb441f88db119e18f43d28dd09b231fdc5664d6f956a34145708d0915b201b40388d6f089636426f6c72110a635e26dbcd0915b201b403883a51b231b544978abc9adf35bc077806d00e2193438086d49adf341456e8097012a1a6c6b78abd091a24d4380864d156a0e9462f8ab911de0ffc5588db707162b4405b80b5016608d41208aad078a0a9c1bb81409adf342456c806d00e224bc36a4d67907e32ea682cd0915b2341448e8d671ade37344898ad1107e36443b0851b1bd734543244de98a36379e07786529a0b2b746f38d0915b202e405a869b12461c54489866b10d634145604de780da01c436a4d53803a034c6a94de59552041455a4d0f9a1e242a6f1c5030a89378600e8537021e194a6efc87b1225377638c88011a01376e3f68dd9907e1f926ebc5030c8934266918add0d3636246844dd591c62b326e9c3c7099937462818acc9b9f13346dec43d121536de04a8a69021e36ae06983f691f710f425246cf817202d403680711b561b3c3698715125236dc49688fb11f22b645708abd1b7a242c04c8071109235d45688dbf0b35373648e8dcb90e2244a6bac83f1ae9372605c80b70fda1fdc467886915a9371e12a87729b8b01241404dc3809215226e0cc5f157135fe21e84451afd36f621e8dbc9b7f14dc3244dbd812a01b42228ab907ee059c6ddc0d30c9936e630185449b6f247c38a4db58db224226d8c51b0c9136ae562806d00e21a6c6d5866b0da62b043148db111be2b326d9c445121536c632a8d629b5f1ec446a496992d2024a6d6c72911b936ae03680710d9d35be05c80b70ef635ba6d4c83f11a1369e42989089b4b11544864da3924233726d0c01d02c6354a6cfc7ed1b3b1a6c4754d9b90021cf26ccc3ff0d3623ba6cbc20d0e7d365668d84cc9b272b5443588d09b2321c44358ad10e422b526c7c7ab0f622b4438c8acc9b1b22443f14d8b91de10f41ff84cc9b1320044754d8790821c843b04d8589a62af26c1c83f1229360631888dc9aff0fdc55c4c2b8a4630ac0494d7d909224226b6c65b1ad935ee38c8d7984821d8a6bbc6570c061bd26bac8430fc62b526b9c105027d35c605a80b3073e0ebc09f8aa89adf234c46a8871104a2b443bf8acc9adb072c37b4d6b86820a0a6b4c51b0ad5348638d8d209acf02e405b886b102a23426b2c3411145358e281863c9ac320fc4674d5f908624226aec71b0fde1cfa6adc79718352566035858113ba25626acc2610ef1355e13087769aab1a7431f4d538b3a1a626a8c8530ec1329e2818ca69a9f0d8c1c34d4d8c0622826a5c603114d352642987629a8f0ed426b4d458a021cf26a1c36b11b935063fb88ec9a7f09043b24d3d8c5618b45f14d3b887e0e1a69cc71b0ff2141439e4d3784f2047a69ac62b1a67299451080a901b203745f14d318e361fbc3c8873c9a5f10f41ce4bf1801a266c49fca15127d25064a084fd17e134b60e4896792ce024a695c2e905c6129a694c7d90fa616ac2c04d2790a63122692c1c30892129268acd151a4723845584d218fde344268fc7af0ee134764ac806a9a2b341c68a4d1b87fe23ba68acadd15aa2b343fb8d151a332b2468bc6b111d5345656e8ad50cd62b046838acd0e36344e3fb8d118f2e340249ec315057524ee49e893a9a1f10f41ff84d29a1b)) (q (ReplayFast.packedGroup 6 0x1c7c5e54ef7963a0eb457f4ef595fe0e9c58c4ef3887e101424f4ef1960a1e545b34eef85a23872776c6010bf6259a775ca0b1a822912774cee916020ec45734ee987520e9c5714ee789da1a5a772cb3f0fee2cea771c3b100920a12770cb9f0f322c5a76fc329065a082a76ec2d11cfa1f9276dce7d0fc53b663d587709daf0114020864e9a931c846a44ecb971e1a845c14e0f9c1e3b2a76ac44508aa2cca707c90d1b4a383a767cecf1da72eb43fb8b9e9da321043e84ecf975a3b1c5cf4ecd9b6e1fdc39e4ecb968e30fc5984ec9948a282c763c71b0e793b067608ba90fee2e6a762cb9f162e2e9c5a287191a7d3b0e45788b90fc5301e6038b8e80af02cc02b4ec18fe220045cc4ebf9716199c5794ebd97161a845bf4ebb82160e5a75cc2f10fc93ac64fc86a114d1393647588011649324e3b987790ab61f02634c07b02c92a9602280430ef12a863f18a9110792a7610483949513081c5444a99887e0e8424f4a958b3213c2548c7e305ee1faa546c1cb0756129a544c2f304592a161b1843f07422fda540c213183129e63be8c9294eb1dfc61c402194b20082538ca3d14f129b651a8a7494bb29745384a69949229b2533ca6114d1291652a8a669433290450c4a1594622852509ca29142528465288a10941729345054a01945a28024fdca3913f527e652289f8944b119463440a7944a029a4f1ca2513c5277e51189de807f00b401f4035943600d24e4c023139129f60188e4c943b0c747584057805a015a029c02d00a501560168054809b02ac026404b8156012a027c0ab009d013601b804c809700dc025404f806e013a053ca1d014d006600c80a6802f005c0534015802a029a010ca9d004129e6540802094eb29e40104a7195420082536ca8d004129a6552802094cf2a640104a19950a008250aca750041284e536802094232a540104a0b95220082500ca71004127ee53e802093f32a2401049e394d200824efca670041027604e80208137026c0104045808a0082021c043004100fe01f8020806b00d401049c99432008204fc09f00410106020802080d72724035400d939200324c7c9c9131d26864e489a092af27244ab409393f6024a4a4c9fb129127664fd89e293af27ec4ec49c393f627e24aac9fb12a9257e505895e9297282c4a549479416251a4dcca0b13ad26be50589ae928728444a14995942226524beca1112f925d6508897492a728444a9496d942a25b24dbca15140126d650a89de934b28544d24993942a264a4b9ca1512e525ae509896a9367284c4e149a39426268a4ccca13133125e6509897886db26dc1b6496d936a0db24b5c9b306d9258e4dc836c812725b4049495f92d6024a035c96300d525764ae806a9297257c035400d929600324a4c9490019251e4a3800c9287250c0064eb78e36305a6fec7811bf933be00c8cee99db00646764bcd80762f326eec7871bb9378600c8de09c0b1c647024c718e4231c270cc77d1c31382e0228e0a9c070ef47014cf5925a33d207bc03901ed0d1e0578346868b02bc1a24349815e0d220e6c0ad0399074605681d0839f02b40e74343815e0d0a10bc029042d0856014821481f300e407c424d80760932125c03b0495093e01d824e8a4700f42914525807a1492283c02b0a0d18160588604809b0094026404b804a012a304c0b10c11181e05886068c1702c4305404f804a013a06fc02701bd39361798e4c9d6302dc7584dff817237fa655c045195533c60198cf099d700cc67546278172189a29dc0450a751456019851480af00fc02b462181721882312c0b90c49188e05c862281d300bc07440eb805e03aa1afc0b706bd0d7605b835c83cb02d40f241eb816a07aa029c03f00a507b605a81ec80ab00fc02a41e7816a079a606c0451819043e020810e84d7010c135426580860992288c0330a2103b601780ec86c302dc1b04233806208ca0f4c0b503d109a6021826884db010c13642678086099a28bc0330a2d144e01985128a3300cc28c4231806208c2117c031045d08b6018822c9c6b02d471a4e4f805e393a6c8c5bd1b2110d601984349d6b086c11282d49d6723641b282150e7d3ac617883609d5f065436a807d08753ab6028813e9d57210c4854ea98c1a15aa753c2351d4b14e43bc4ea38b2e1f8a750c1dd09ad3a7e46685eb11a93a7664287729d37165c43e87e29d3301442b84e978b2e17ca749c5311d253a5629886529d2719ac2b44e91836a194a747c32907e93a3622d890a9d1701440a04e898be2194a743c22705613a160b083f69d070a1c3b94e818a1613c273fc61d0e2539f640b881900fd39ee16483f492cb25940494e798b161f8a73bc2f705a939d638d88609ce706f437e4e7186360c641c24e6f88ba39b636f890c9cd719b40a04e698bda1f8a4b0c06b13f62582733c8d70e7939960c9870e9cc71fc44764e61919a171c4694e5f8db2357a72ec5311a3d24fe49f800c9cb737a43b34e5981de146c328495b868601ac4ad89ac9caf1c643b088dd09ca148a4e6ca1113993956186830b0709394e16783f49ca30ffc1fa49cb942a272a727c0d1030a03aa726c2070461392e02881369c9320047154e4784120fd2722c87b1235390e41f891a9c83091c39287629c7f1b646d34e3d8c0e2f7e5ef80929c770b441fa4e398cd6192271bc6a11b11) (ReplayFast.packedGroup 6 0x3f8638d8b289fbf2cac4248b269efb2ca44218b2a9e67037408f427b965a2abc5398a2f16462bfc32c8f331efa1e64485890d0bca1b7c13d8b1d1dee1cbc107821312820cd418c84a518de1bc458c8fd91fbb072c5724fd99faa041458f86531f63140c28d8544928319644b28bc91eca3f0431f863d0a0a13f468e80db127d1cbe5578a73145e3e945e48093141a3ec43978ae50396128420184011f4203647b189408e5f3f5458f427b95fe3ccc3cc86590e5e083c1098fd907623bd413d8ae5020a194c326851b0cde2c7c7edc5030a913f663cc890d0dbe242c2f2883f155e29cc5178fd915ca3f3c42f8851061e0c645938b2b050601247e88b1e9fb3242c5588a311fb20c1c42f8319164e31bc58c83bd020a380c7db83989fb3243436f890b0bca19645578a73145e2f247b28fd5163e140c7e6cfc10c791cbe2488aff1e661e645588a310cea10541cf83b11dea2b940828f2f1c06194c326839908da19bc7d98b1f164e1c6460d44158f32243436f890b0bca20fc32c8aaf14e628bc7d28bc9012610545068fb1163e3f54572872f06c60e1412082351f922c9a397c7991f4a1b7c2f286591f563f3431f86b30e5d3f56337864d01de04146a78b18882b3d8c4b28bc9012626f44a0899f06d602f405f80db070e10541f24f338cb22cb45578a73145e10f422c845508ae111458c8b1d11be2c947978ae51faa0ec47998fd7841e084c7e74fd5956228c436e8c5312121bd441f884f10b21a6c5958b29102a1f8c2c88c4d12053f3e32c896517923d947e78fd39f8218fa7e7c0dd01b2347427d893e9f9726d45e44f33965a111458e88df164a1e6422a8b1908ae116421e8659155e29cc51786751e663cbc5728fcb1cae242441f8fcf0c7e19043598503163e1cbc650884f164e2cac7e8c7ab19051cbe5e480931f4225044cf8a0d06d61cba7e7c8d70e823f343198f9c9caf115c22a84590cb22abc5398a2f0dba241c5e4894d13b63f3431f864112821bb4281836b02322c7c72b80ef1d2a2c9a7e6c96912fa2f244c188d711b618b439f80f90232071c7d0814f05c20fa27e5c7990cb22abc5398a2f01b23d8c4a08bc90dba31e46298ca112120454593883f0bc60a042a58235163e3f26298877892833f1446e874106d225027e2c71f0e3a24fa799c799088a2c7422a8b1908ae116421e8659165a2abc5398a2f07fe0f547e28ae51f5624247e48fcb0c7e237434d86b30e361c644818b29102a2cac42780931e66267c506872e9f97235c39f874105da18cc37b86f502ee314c7d04fc981ba03647b188dd0e3e1c7449f893b133626f420acfc908293eae3cc86590dba25945e4809312d226f44cf897d1f9210547b2817702f63eac31f4fc985ca0bb413f873f18321c7c1274fc790a62e3a7e2c3bd099e0ccc13f8fc3846a04141cd4fc18c5618b449f4fbf92ca2f244b489431a3a3d9427d4fbd84120b4a4a3c385121a242c73782390dba251a7ddcb6b087e2d127dcc1051f693ede7d986529f6b19bc6694fb384c214e47c74fb18f36140c60d8fa70e8a1c6c38c8f65100a21827d7c5030c813eb605580af05091cbe32088dd0e361c7c38c872f049e218419e827e9f5718b407c81189f53050c3494fa78a061e6c31e88d718353e96187831904fd138627088dc928f251c4a1898712d2053c18a83ea9f4718fc3228f5f0a0a34727cfc9030d260ffc7cf4fa192ca2f2468e8f650a0a191227dc62b09f618f27cfc14307c93c261c38e711e1203da7cecc530de93e6e28187449f3321245b149a7829e269c15e4f979736210c5cc4f9596ca210c5b34f93846a35227c8c2c70fc93e3e00c801500853cce5e4809317d2283443088030c021d1445385b306663ccc37c4f8d80920a0a7c5c11505053e263e985ab0fb13e1e2fe8f85809215327c1c5370ef13e064018f7f8c0222823fcc71b0ff21f4a1efcb2f164628bc5398aaf165a2c841ef8f7d91be2c9277dc2ff04590f7e32c869d0c521b64343890d0292115c1ef8efa9ef71c742c14f798a062c7a7bbc7230e4a2f2a78bc6290c7a1a1c342890d121205242d385df1e2d3dd642d890a9ee714c43d58f7190d21dc27b7c84317a93db65c6884917213dae46f8b9e9ed316b437e4f67866622927b2c6b30d5e2fa27b1c8d70c6e1d027b0c84917a93d7e315862d12753d763578f349eb71e6c60d4f598c06199437a4f5780c62c727aac63112853d4e5e485b517d13d464b4897d01f13d3e408806b14093d3626d85249e972b3c54989669e931e8c5b84f4780923d160e5811c9e8704143264f418e4e3cfe31788dc9e7b073437e4f3b847e08ec5e54f3983921bda79bcda717193cd62fe86f49e6706f42694f318682127a797c3bd1e5b04141cb4f2b850a0a0c0f8824e9e530d045464f279752180c5ba4f25866a259a791c45517ed3c8622a83869e3f1e7c1a08d4a9e3b17a43104f1b866e229278cc4591e2f115c4b34f158e362372785c21308020cec15a8f0a9e27052c5f14f118c06152a787c0b1015a1bea562cac50032005400b89f89e1b141c00689ce9e171fec1774f0992fa25a2783c1cd1e0b252c4c64f038d5e3c06282863c9dff250c4f04efd8e32237277cc71d1df105b6314869d0dea1bdc629895f131a07340b686869df71a7446e863f0d0e1a1438e871f0dea02fc2e98bca9df3))) (q (q (ReplayFast.packedGroup 6 0x46c06188dca0ab0d1c173903d880e23b27fccaff1fb22abc5398a2f1f862c9c82886b11ff23f3a7e1cab10f563f0a7eccab115fe1dec3d1878d163e2c9c7e1c53119de355c329810b142932f65918cbd145e2abc3318a73207932f657f8b1f197a242422a8b19087a3f0c1cf83b11e5a2b927e1c4551632115c22c843d112a12445578a731646415457283bd1fb221744b2894f135601347e1828305020b8c1a34fc395ca3f0c58c4fd995ca2c7c22a8b1908ae116444a8491155e29cc5178b2720ae25944b4894f135626740268f2b068e01940348fd8a0af1eac41f8ab1146217443b9826104c6380c7c75055955e29cc5178667207b383435890029e2f1eac78b4fd988ae11644a68f19141e101c43087ff11d93c5e41f8c82997b32f457f878d164e1dec641494787561cbe0e584a4849f2cb45978aaf14e628bc5918aff02da196412787a3128e2c7477b844500c631ac48586df1e2e2b947d5872f16313f5e13985489f5719647d5472f820a194c28d88df164a140c3978fd90a921bc413c84a49e2f11140e5904d094a100c200833517923d945f485fd0df9251e5918aff155e29cc517849112562cac4a386d90dbe1b745908f1715ca10544858fd710923bd4593827b820a09ec80ac5390ca53f5e4958b2b10862ca441f8ae50cb22abc5398a2f206e165c13d8b191f570d8c1c38f090c5a02f406290150c7d09ee1de8f2d08de09ea78bcb230c061e8c29e8659022201243398db10a95251e30187a30cb23d746bb890d12121acc81e884f1e320cf477182eb114d093e57f8b1f049e3bd41d88e5715c9093e58f8b2f049e2b944a38fd49caf19bc7a14947888a2c74572841588aa3c5a127cb230cb22cbc5578a73145e2bfc0b6824f126e2c7444a84451c12072c826890d18d6242c252840308021b7c19a8fcf179225344b4800700160da44c189db141e25f40a789470a460fac07c82b9040207e408e886104fa1d92127cb2d15fe12444958b2b0f3e093c46f8b25082a2f547c0890b1cae0cf440288a29caf1b745578a732012115c36c86df145e3f3c5f4820f01ba3eac72b44158db21b7436f8aaf14e628bc48388511fae1052829c20f1f9d4146392823b0ec5093e57f879f0cb22abc5398a2f1b4a2434484845908ae21244278bc912d2267446f8b25049e3f3c7b2820f0e3e1bd444b873e849f0cf4402821304fe093c39f504f964e3d8458c503d921a242437d845908ae213c0bc903ca09b11147f4504b92a62572824c6f503421bf2300c6010b6a2282823c6290c7941160e4817d0ded410e05e80f6a0831c645d3502ba056073a81fc33d1012228a776c0b11dd940f6787902d0df540ee405880d17d140e627b8524a06f1f8c47c8690a06b07044b350338bda1672818c6010de940be4d182bc9e0b1a8c81741cd8dee1bd40ce81cd0c023c123f9c5ff0fe62282817c1470d0d40b60e6902b92be2632814c6fb0b5e1bda803c7a30092401a813c2630ef1409634485750fc5408e12e8394a0431dc45cb501f8bc6151280ec0491e9b152c7a6854c9e2300f401b8f111505406e1208c6ea0331e9c641501792be27dc372501587d60f9416f83151eca2f22809c0b1015a196437e501185661f92807c8f50d25403605880ad0df9402e20388ed05c20f8a78dc8511e35402622c84571791401e62985e30a9540164068a809e430d8c790427b88da3cf20b6c27b02da2cba801c90d08ae116447788eb0dea0f7c20385b112cd3ffe1f183e706d6053a78bcb1909f710f4797416d964613ec5908aaf14e628bc0b686590c521b64358863f01ba3c5c7fcc40711dd05b636c890d088a115c22c8659155e29cc0b644fb89f62c8c57f8ef5075a0ec47ff8ae5164619643588aaf14e628bc485890d18d620fc36f81050c9a194c33788ef11d6101c20487ed13123fe442f885b10a22c9c5948b2b0a721e9446587e3200316ec3104fff88ae116432c86b1155e29cc5178ffd91de23ac2038409131113ee27d8afe9ff710147f4c1cb09413cf655880150032005c50a44fb96461ac45578a73145e196447788eb18be0f7c1ff840708121fb458e84fb1216243441f86df1e7a3fe47c5885f10b621445938b2916561e943f188cb1982320c7f44f8b8cb21ac45e4896501263f3c5f489ab141a001c00588070ffa16c42da834710c21bf4322878d1e763e2a7fcc83f155e29cc5178b251c9a202c7fb8b2b17d22c7c5e4885f1fa22c9a79ec6b111d619641ef88ef07fe101c2048c5f163a13ec48686df121620fc5578a73145e2b944c4830710be216c18c8851164e2ca45958f3d18de2c6279ec7ed155e29cc51783d31faa2c7c7fb8b250f4a1dcc13087e5119a0bc4169498987be25947f589890b623cf27fbcfa70a06202c1078ff59a7a18f227dc7ed0cb21ac45578a73145e0f4c21e845908ae2f245f484fb100e1ff42d885b516562ca437a86fd0c7a241c0de88d70c5a3f0426981ef06b20d4c16987e510d22c9c3c68f3b0ec53fce2c189e500d6298c00641a3834603140a741a98352067c08e4ff18e321e0c3a04fef802e280279ac6b51e693fae5f48feb17913fb62fb86fa9fd71b741ef8c530d6a3c1c37d4001804e0094000811a9fd316443104fe7820a04f2127c1fd049d3f964c3814e9fc7260468e4f9d8f9e0af21efc6dd1f3909ee1ef827b165d) (ReplayFast.packedGroup 6 0x50c1fb514b929626fa8a4c92b19a13e2e7c591469ff33fe452e5147802600440078a5d2143004400780131ff3238450a4f8b94723e2c51a8eb1146229847fc839f075228a433690a09ff311541b18a231436008c805890b1b4a31ac1c383851ce206ac04989651352238c5268ff9081234748a2c80b22871ae44754ff987c635047fc50a1805e00b48504f8b802600440078a49142a3ac45308a39146a11541b184911446286c01780130022008c00780310d62346c1bc839f07820f0c5008a1311d632f48058e6f121631ac7388f8aa28313742c0513d91c6362452644a9805e00b425684a9026d3ac67588011001e004c50a802f0062246c48984af09660de2758ceb108ea42bc89e513f86c60e2289eca49146211d40098011001e245c490892514ba008489dc8e3149a44e63588d88a26f252c4df840ea25b05848968698a25f0584349512d8fc20ff2758ca3500e6004c0088077001e3ac4052832908e6220c443859d225e44b446f862913f21a4485786d4a25f3ac443c84730026220c03b80a50b3a2934009800f002244bc0104eb1946a01d400880a710ee17bc442888105aa3ac4896c0130022003c5088a55225a30a2899c41d07e944b60098011001e0d8c899846b13f53ac652a80130022003c010912d124e248452e8eb11a0544b6039800f225a059489ac46b122d44ce0098011001e0d8c4fd8a312263105c1fa512f802600440078917124e248452e8d891d63004c008800f0d361a44758512d8026004400786990c5227e2895c39f054d44a6191835e9cdb11647364c9d909e327272ace551149449e0248a40a24b12940bb849ea247247c4895121909e1b74484511f867239c4451511d84b2446e1a78330a233078c38887130ce241c288bc887014d44560168d72a227095c236839aa223116c738890aa21f0b3c3f2510d88960e12885d10511d5442646b8a231436008c35c86bb0c661cf43a0880d041e34f2883c7350c81441646e87310c79440e3039101838e1bf287fc8eb14b9376e6ed8a44a1f300b401890f8a1fb06e409b50fb837a04da87cc35b056143de43c8877014d43d67af90f393220852878c773063e0d72877c71d0e3e24ea876c075005a00c415682b1063e0d82875c34104fd43a642488a2a1c7438c01050e78d622922872c71d0e3e2f8a54cc3411531438e29f8a10a1c3050409e81b103d1437e40a87e2a1bb200401050db8a0a436627e8be2a1af06d434950d5836e1212869c80d081623c2868c81f103a01fa867c07b00f220ea866c43d07ed432e0c483faa1930fdc17a83fc86230c440fc82baa18f0fdc1fd83271ced43161a0879f1149430e20681c5094d430647688eb081a102c2d79060a17f11ec1fa50bd8d261a640ca85bf00fd42e640688ec8a7f1c643be88490a7e1d8285ac03d217114fe42489090bc214fc01e890b216a06b43be8719100241a44a689db0e7a178485dc4db0a4542e65f490aa8a7f21243be87191002228429f873ca16f05fc1728be8a16b0c5c70c50b391ba0e1c1c2872301e203cc5e650b1910a246a857c927122d42b60da810ea1571784854c1ad1791429e1c38317071142963da80510add2f9e3908be6a147005c00c8040a143078c0a0509f8dc2328284ec8690ee5426e3e2880ea13302c4055854d157d425e3708908a12b187438b509386b2134a848c6290d0d423e3348f84a11b0d64468508b83c61342844c34704fd421e0f982dd057942163c88b0ca1072004453508189a20c7c83fc2fb06bd41f640088a0a0f70f8c3e4890aa0f31aac3568f18a0ef26040d150758672127a839c0f7070d41c62f386228a27154c2758512a0df24246af8849174141b64f38604a0d7035c3205069816202bc452506788ae20c6428890a905f20bc41850658d361fb448150638bfe13fc2a24dbb8e42354267accf50d82418c34981db1b760592831c6c10e214186302905f80d627b282ec68d0d0a052c0a386a517c5416e4af8bc913ee1b943148be920b313fc82bc6a50c7941563368f42a06b26340e84ffd98a617842a54d7383c60ef43368d729ff307e415e4fd98cd62f4a7eac66520393eae1278cbd1a3a3d6635a880711d532f635b8989881223ba20ac6030cca3d6479a86fb0d6e40d213dce0d1e6a3472127c40702db202447640c3849e239c5978aaf14e628bc5918aff02da24d44988491112a030c20a86df0dba262458f8663121609ec58c8ef506c60e1c6378e71201603bc11c8bc912ca26ac82a86530a363eac4c987a300923b8c0788549042e13e449f427b8cc61b7436f8491155e29cc517827b10a6217c5e48965136e26ac82a8cbd0d623ff265ec7a30cc60ec40248ee305061d7c2a4854b0b5a1bac47788eb080e1cec407427b86f612445578a73164e32f413d8ae4997b1e8c1d88049197a3f0e1878319050532f64b289691356267482a8f2a93132abc5398a2f16462bfc485898916323bd41b18c6f1ce23f5480582391f9e2b924c4c491155e29cc5178aff1f862c9c42f86b111de23ac2038409197a19644c44cbd87623e2a20ac90d018722542488aaf14e628bc5918aff08b2115422b8b19197a1b74483900912ca25a44c989ab133a3f6420a8ae50762199c7fc8b1f009241547718f2b050641440618719042e101c17588ec818701243b0851b0a3a194c79d80ef06d6)) (q (ReplayFast.packedGroup 6 0x23bc8c8519d946a004c008800f0e8619548ca8eeb146212c451e8a231436008c4708a5d081a102c8d188e9101634748ce87970a06191431e88db1ec63d7c8d5c1f10709467651184b1147a003c00880131462238452e840d0046102c8d1880b17d227a447487430caa436450c919d1492469c3378a28a3530d9c06f51a7839635b48d2c6fd0bae181a8d1c00f0022004c51888e114ba23ac2588a3d001e00440098a3111c22974205840d146a1d0c32a91951dd6288c50d80230d621ae4524895d233a290461d8d1111b21c7c38e8387017a250a8cec66b0e8543660098011001e1d0c86c8a49233a19ac50c519d946245ac00780110026428452e8801096228f451a87430caa3bac8ca8a231436008c8cd8d1111b21c7c38e88ed1b120e1c206840b0d7202f45f1519b900230ea8ccc4f717c530ee2818c3b1a2143660098011001e28c486c919191c2297289dc0ef046a0e2a86cd13b14613bae0098011001e28c44708a5d1dd6238c52690d900421e44400919aa1b33bac1ff800f0026004451a84b1147a10fc4fd844b14c210f41fa8075123621e443582d49dd7004c008800f1462238452e90d911c63baa86cd0d914b212c451e8a350896298421e886b122a248c52480130022003c51888e114ba44f635888eea1b3004c008800f096228f451a8a31087e27ec4708a5d0896298421e88e3149a466477547438e8629240078011002628c44708a5d0d6246723a1c00f0022004c518919111c229744718a4d21b2296489e874311dd44f60078011002628c451a88e114ba0d941b388db11b212c451e8a231436008c206840b227a23a4405895d12ea250c27e863d22db190c33080dea27b288c50d8033005a004c0088023001e23ac688869b0d4e1ae450c89f912ba187c2b586911286146c2ba84fd09d143660098011001e28c44718a4d146a46444708a5d06ca0d9c46c84b1147a288c50d80231b1220043c887430d761ae439e840b21b11d0e0078011002628c451a88e114ba1ae435d84b1147a1d0c530844b232a288c50d802311da242c635890d0942127c18781a105ce259a3a1c00f0022004c51888e114ba44f434d86b114921d0c1ff91a3234a2964491916ca34b003c00880131462238452e874307fe23b4400916aa34728c48d1916b91c629323a1c00f0022004c5188a3523220d8c4fd88e114ba44f434d86b114921a9c4fc86b90d760d941b388d9096228f45118a1b0046238c3498a4d02c245ac8d1840b11d225744ca894309fa1cf43a187990429468e0078011002628c44708a5d232a12c451e88ed094220040de8a5912461c4289ec00f00260044518919d149223ac4718a4d227a1fdc52c8a452343248c8cfc86b1225467651a919106ca0d9c46d8a31096228f45118a1b004623bc475840d0816238c5268659101625744a1919789fa18f28c8d197001e004c0088a35096228f48c8843f13f6112c530843d146201d447088e314ba467448d887910d63bac16a8e50a33b10f449c8916a32f12c451e8a352322112c530800f0026004421f89fb087a28c48cb891f1246297401088e3149a20043c8919b1a824664522519b946a12c451e844b14c210f42498e43114546660098011001e3e2c48d869b0d4e220444189f9225e029a8cbd191146a12c451e844b22da29828c8d191232b12c451e83a51469464e35388eea32328d46278386a31f18a4353863ea31b0d048c5c6031149462611e8384a30f11f41fa4bf197e209328c2c2e3093d460e0e484a0a30321ac49c517f8db230fa636cc6d07ed45f63d68772a2f70b3c1fe5179a096012a8bbc5e10ec1445e4429116a2d712c451e8a3500ea004c008800f087a10fc4fd83f522d6246a8bac3250fc945ce4ce824ca2e30cbc246516f859e11f41fe516d887a245a8b5c329014e220416a5169923e245a8b3c64d0ca619ac28d8fdb148145965118a1b22c724346359016a2bf112c6214f8b900223c2758c65f1bad12c67c583d3146a3ac45308491005e004c008800f006228c4470841714ba0de4471839f07820f0c5268a0114261e642588a110e3209048af8763101620343f6871907a6288c50d80130022008c007883f10ba214c42f8a450fca1f8c15982cf22c623bc35386bb13f22fa42cb8bc90332029a8b1c80b101a19845118a1b004623a48b180dd02ee18fc322811911b61cec07982031f822f228afc79911da23ac54086b90d76458a258ca3509223ac45308f8b07a6003c00880131462238452e8031005e105c1bc839f11c629341e08a010786284c8b28a590f3219848af84b0a2cb1e645118a1b1b12200435886b90d7623b48b1821305ca40fc7d2873f114e3b8c42788d90c0a456c5ef51639446008c89b51619086304a8afc07500260044007915f14321eac8b082d510ea0c943b95161859e21a41328772a2bf004c008800f1402293428180490a92146c76482cf10d209943bc4ec9949a004c008800f14aa1fdc76444b19d6229840088a3111c200c40178f8b082e0de41e088e300ea01dc1fa843d08ce11a425984b112160994053883f0ee61de429785ed0bd21f04608883b11a1457642c8964a2b711741c39159835624328abc5b311d5455605f814ca2a711740798386a2a314042d78544a1cf439c8a7c033005a187c33585728a87047c2a18606a29b1b644868687087a) (q (ReplayFast.packedGroup 6 0x3c0088a55096200c453084711c2e28445168ff900421df438c8395046a44227fcc7b721f100c68df8a4d228e28b452a80130022003c0188ff90f6e1ebc87150fb8a7e0082018c0130022003c8df8a4d239600848a38801005e00c447683ff21f5472e0098011001e28b48e987ab142a46fc526914714aa12c401780130022003c018837907fe23bc4768d410d4e1fb452289f9239645d41ca846d08de029a8bad17504cd474e8a38a2d005e00c4518837912ae474a7fcd1bf149a12c401680130022003c01882ad21f2096c11a80211c322842764c1650d2528b65208a2d0ef612c47fc8397072a04348df8a4d0a062954039802f002600440078031146223841bc841714ba0ffc0b28ec923b223b405387ed22eb0cb48ba4ff9a37e29345208503002600440078a55096201cc232846d08de05940538ff923b346fc0098011001e3b2462e89f9222b18a4724c6a70c7928d626884cd118a24c2516ca4114aa46fc52684b1005a004c008800f00621e5c7248a2d055a096c87c82351422008470c8719146a2984884ce430ec539268df8a4d14821e5c52a8a23143600bc00980110046003c0188e49146223841bc841714ba0ffc4ab91d911de1aec4768d410a06292488487ed101a29143208d1d23c6284438c8ff1222a23741078a13018201248eb893aa3c712c403a801110d21dcc3f2826305a547862fa91df8666233a724c0130022003c7248020a3bb13e438e87409c9300bc0098011001e00c47248a3111c20de47158a5c9c9346fc52680130022003c4008ff894ab46fc526802f00260044007803114aa39240104a5594aa00440078013142a01d4039802f00620de4470843694ab00bc0098011001e00c452a90faa3a312c423c8477014d29568508a54a1cf146c7024dd98c2e232a52ac3ff0026004400791bf149a29746ec88ed0fee29526ecc013001e00441ff8a5d23a228646ec90e711dd474e8a78a48a3a322546ec80130022003c8df8a4d0962288c016802300621e5c28191d911da2034477869b0d621a9c35d8a4913f201ac8e991cb13da29848ed854d0a8a146c8e88a1300921a4c3298a2d036a0ab412b80a6a3b7314c3044dd98026004400791bf149a28f42588a23143601d4039802f004600c43bd8a3106f223841ff843714ba350452291d91bb223b447787ed1002203435886a70d76296452489f91a3a472c8e98a6123b629042818c1b11ae1c7c38e87190c8224ec52880d910d228a43f283ed059e0e5c08080a6a3b71dec8df8a4d1446004c0088023001e1edc3d58a110e32476c3f2883f12161d84484844d2169476e258801107da0b3c1338394a3a7248c8e94dd9802600440078031005e28c41bc83ff237e29344708a5d1a8229140398075086e0f4c6ec8a19237e29343bd91d909620dec51180130022008c00788ed11de200440687330e761aec52c8d1d0f6e476c50091090c8137668df8a4d0ef60ffc8ec83d309620dec5118a1b00260044011800f0a0623b43f688010e662964477869b0d4e1aec4fc880d1a3a476c32091091ebe28b40f887ad14221a4c3b183f11bb1476e31a88dd018207d44b551d990161ae447851d78a3a15228eac87d1d49474e25891cd88f6245a8d9c44f12cd445e48e8916a1db004488b91b29bb721b43f14a35805a00c41568235237e293425880130022003c01090ed1c3228d2254c4a91bb6292287dc3791429376e1cf802f002600440078031146223841bc8a5d12af0ffc89e44a9873e46fc52684b100ea00bc01680130022003c01891cd14b212a4508877f0e32255c538911514260ec45168a3106b643e44708379054e1edc52e83ff082e08d412b8a411a820b4c3b18ddb1a21255e8df8a4d0e321dfc52c86e9073e00bc0098011001e00c41d683af146228b451488e106f229741ff90fb0f6e29046888503101647443b085450a921764304804b12ae27b28e8c4b10a36473e082866d0c9d43ee258802d00620ac415683331e5a12c4017802d087a0e4c87d84a289530e7c258802d006212a451e83ad145a1eb412d82ac89530e7c25891cf08da11bc0538873095228b43d690f8895312c4236846f014e0e7c0178031076228c45148ea506f20e4c25451cf89620e7c01680130022003c70b8a01076235cc51451cda37e29341cf802f0026004400780311c9328c447083791c92297288ad1150961472e2cb91c991de1a6c34851c79102246a8e2c19f034224328e1c3930ca5470648d88af122d46fe0098011001e238c50a51bd877a46ee0828c8ca37313dc32051b788f6246a8dac32b04cd46ce1968266a363078c26651af846a0e728cec267073946561ca839d020a0f428b5c9251dd711c448a4a3588e229823a1c3170616127a258ca3122d6004c008800f1dd646542588a3d233a128451a8a190e8612c451e80130022003c337866b1426072c52451a386ce18b446e4a35a33a28d40098011001e28c486cc8ed232128d63cb84b1147a46547758a350e8619548ce84a1093e288c50d802305ce468c0bc85b712ba34744ca90d907160e140ce88d906ce0d944a184f90e82085413c83350a9a15242ea8964a1b3288c8d185b7004646542588a3d1dd61d0c32a919d093e0b9c250817917d227a44d6879721b20c2c1a282750a0615342a486f3235b175430451a3a33a004c008800f1462) (ReplayFast.packedGroup 6 0x1c747c280d911d616bc5f14075946212a400780110026297401884b1076a28f42068d51237e29341db8a011446286c01187f711d229147fb8075143112a60078011002629746a884a9006212c451891bf149a0edc5008799076a28f451180231a8229146ed8e7321862a34476880110161cec03a8be9148243664f4904d80923e148d6854880eb00cc52884b1006228c41db83b5237e293403a87ed1002296443487ab21e24132739c0130022003c52e8031096228c41da8a3d237e29341db8a011a8229140198a5106660d0452c886911da1fb4739904d143139ce0098011001e297401884b114620ed451e91bf149a0edc50087990682376c13c873b1f0a15242ea91bf149a202c6a88a23004623bc35886bb20be18226edc03314a2004c008800f14ba00c42588a31095246fc52683b714021e646a08a4511da1fb44008a5910d2376c1998e730e8241342818a40a09b00c42588a31076a28f40198a510f56233c2fa861f1492072c81dc6b10df939ce254803314a2004c008800f006212c451883b7140246fc52687991a822914476880114b221a46ed83330fda1cc447786b1149239cc140804914321eac30f88ce9ce708d413a87790ee6146c3d585491481376e8df8a4d0f32004c008800f1dc609fc50c823519a935460098011001e00c42588a31237e29341da8a3d21422974530c80d081623b251cc25b07a122ae455871293f31eb46454033806212c40098011001e00cc1db8a148af714ec32940a78bea39ca03bc33b042609fa039c5031b8500ce8df8a4d0026004400784b11472292482a8a1314021e0c019864d22ce19ac8934033a37e29340098011001e00c425884a921f200cc4fc8a611472292482a83d10af6238452e853f14b2284c50087830e321d545118073004603bc1c78391021a01dc0f280a71482140c60d80491a223e14175811b1016476c06e905e814f46fc526871900260044007866b229e187c32487150a3614b44628d51014e0cc41678a449473004c008800f13f2298451c885f10ba285487c8a3d006246fc52684b11446286c00980110046003c1dc88e1142629740e586b11ada1bf447590d311de1b7c2d8840d12cd28e625891bf149a004c008800f14021e0c38c803114720e3c63d8652947327e453084b1237e29340098011001e28043c190f9147a1c643aa80310952288c50d802314720294133839d01de041450983d10396238452e87630ec2242c484811d047e42ac13a9147218640ea51cc7551bb627e453084b1237e29340098011001e28043c190f9147a1c6401884a91446286c01180a7060e28e450983d10396238452e87630ec2242c484823521560e748a380ef101a202c08e8be904ea430a51cc4b1002610ee0828f430ca619bc29d40779bb601d40088077014a21b42f882d50c92194c1fa813106de0f4203bc07500e6004c03b80a710de0ca42ce83f50d2224041b7843a93f315ec25880130022003c50090f9147a1d54254807508f6376c48b891b107e43dc8768021073a041450989f9149243641ff90bf0652029c8e382d493f343e451e91bf149a004c008800f123e29744008e148af700cc33a84b10026004400790f9147a00c42548a3914620ee4509857b13f229822bdc57b088a36cc82684a110be06fc8b249f9895243e451e8a390af6004c008800f006212c4500803314620ee450991bf149a1e0c3aa807313f24364524866b148201248b3838f021a245c0b287010d2543660098011001e28040e58a8d09420d0421e8a591bb643dc48d49f9896246fc52687190c92193428d838f1c861d82019d0f9147a438c51c80330af7476451840338026004400790e3147243648df8a4d146200cc40691908067004c008800f140227e487191d3147243648df8a4d0f0643e451e8755006212a42588a23143600cc01680230772284c7f8820f0c52190431e80dd01b216dc34e8be91a3a292449d91d7143219ac2bd851b0ad615bc30f87ba8af746fc52687191446286c70284e9047e09c42bd8bc90886127a8ebc04923ad474e51c91bf149a1c6451891d306d2305a8e9ca39096243e451e91bf149a1c6401880130022003c1dc91d31425436687c8a3d146243648ecc0130022003c2029190a1b3004c008800f21b1474e8df8a4d1446286c01186290a0a13f446e836b1286257435491d1828e071406e8180a1c7003c009801113f2280425890e3087a11ec8e88a610ba2285487c8a3d237e29345118a1b00260044011800f11c22974486890b0dc6217c5e48965228e20344058d1d239710348cec6ad11dd451e8df8a4d0f0643e451e87191446008c4768a810e7a23ac20685b317d1438e00780730eaa376c0b38013002228540078013002227e447090e2a1f300c425880130022003c1da8a14a1c70fdc52e8ff987fe464a6edc4b100220284086919c94ab1b8c4864a2d821a0e723b5c5971bb500c652a84b1145a00c45308471072a3fe43b58917046a12c423891bf149a00cc0168013002201dc0078925124e43e450882671c0a029428d90e2a1f300cc016807712361dbc44290e38c4a15b23b5ca55096200c453084711ff20e548df90e3124a1eec3b5891aa1c72954258803114c211c40088a2d1ff20e548718a590f56099c1968914a1c712c42388395237e22543dd876b12293fe68df8a4d0026))))) (q (q (q (ReplayFast.packedGroup 6 0x48ae15882af040a08c2658cacd15922ad46588ad9245620fc1d2844b0922241453280a914421b3c92e8ad10e321dfc42e885f10a62b5493087b7158249b456e8d451cde30fc4b290e30816103468e526d812a025c04c8acd15922ad48bf8ac5102a1f8c935c7e524d316643499267812a01b4932801b05a20592932c09700de278c0b182d2a4c713bc29d5261959a02e405b88d3119e205449a525d8922241456680b9016e1eb446988cf11e624d2658c26f156a112c5668ac914ca02a451083a50f22327492e8667039632c425084a505ca0ce44b28969179226444ce922b109222647598387221a03c41268fc524bf07c439f525d889609bc92e8ac1121620fc4248e5d15a132c622586df038632c292ecacd1592196464e87910c06140c2a685450096253c4a889d124ba310c292525d8a062b3456486590152288438e84e523ba344431e82eb1ec9496e42888a4a4b305e425052578d5a1aac5f4525580360592929c23504b62ab40248d6a9c37119470d5251817202dc05a88eb11de1fb41ff88d12482134a927c40d0d7623ba926c40b11da0b9c25352478d7213fc31e4acda48e2b32925c3a507153ece19c8fb2a493202419f88a2a48f19b405c80b50d9e1c3a922c68511d615d43f687e2a487442c2835241887a331291fc8511d1905b6205816ca47b2024476923585ca228a905c3bb1c2d370653280a9089a113c5e44d07889a32024e2c7a100920eac4e24acd9552341c6e08acca33720049044dc18cc248d43678d2315ba02e405a8097012a0264387866b15821e5c281919b15c248ec400880b101a2b644978abd1a66356c6e09115158937066918add016a1b3c05c870f0cd62b04281880b101a34cc3fb8ad5100229940548a210d261a440a185991b823ac432086bb11d2236c315862d12ba250c0f781f313c60fa49054dc19a462b7437480a914420374035896113da265c8ed8f85042a07bc0fa89e311ba058c31a8dc09a67235c38e871f1a66190291dc5030f2e344461d88ed11d61d1438e871f0d720ba4699519b8cc2348c56e8923124e2b6455e88012336344447688eb0e3a1c7c20586b91a6537962cc8de4a47301ac4fe523783f6237291ac6cf017202d43895233880a23b2918c40b093d48be2eb85e5114148b62cc8690977f1ea45df522b98922ad2914c8431891489e2f29016a44b322c55652238fca2b526f2c1ef13c535c61d28d71075e3792910c1c10ded487e173849ea43b0e7414a8396a437042c1ce521982c60fea90bc97501bd485640588eaa4271aac47552118fee1cfa907c6850f8e242282fd05f0c0d48364f48606a417058c55c52098d4e23aa903c6b115b948163588d029b2702e405b87ed0fee364a901c86b15a90cde7238264846f0cdc11b8282a40302d405983b9027d47fe1d88049023547f6049899f0495386e05b80b51c3547ee3f185f109e147e623291f9030a2f5a8fcc8e300f211941da8379072a0fd41fb8209030608bc14384cca3ef101459851f586b623328f9c42f14a147c63f787d0a3df19746b151ed873246d41cb51eb803a03a28f4c2d10fd1479e20f842100fd47964a68a0ea3c71a8436c868897d71f6c1808beb19e520c61868830a3b323ac4778807081234728e9c15f0d253d562e6819500fd18be3178f54a37f060c0b2519190e617ca8b3c36911b938f636c86591b6a18f42828503212224341ef86f5034a0c6c71e51658f5a453e12c87729a8b202c6a251479e6a1bd437b85f702ee259a893c475122d443e49090ff910e43e62398914a1ef2ad400b8015003229b2878c92b21db0d6c46a50e391de434637684a0a187242c63591c5061e2f226fccb6916ae37e45a14c3b8cba30ea85ec61f125e1c5a854c02b00521d12851d1a306ca250a850c06b1fd328144074d6788aa2f546b383849fcf072435986f69f6f21045944fb3867e259a7c7c87b1905003e00790bc9ddf003c851482f801e20ba76ec00f21a13b6e0078fb29daf003c7c74e7d801e3eda739c00f1db938760078eee813b003c04e4ddb801e3b6a04dc00f013501060078040813f003c04f4043801e010a6a8c00f1dad01160078044954b003c5524835801e20d2365c00f0d9533ce0078e1c98e7003c73e4c4d801e33ca5f7c00f18e52fb60078c4c97b7003c5f7407f801e01fa52cc00f17d929460078bda949b20fc3e84a49832a06241fc4a418b7a166a51ec333055528c61d78fe89453061c0b24a239002306250dc2f305a5284e32c863e9403062c269460b831e079a258c5d7215112a60fc824c80471c640168023005e12a2011cc191502008a254cf3b179209fc1738be8805f08fc7d28762805b084c011c20f17c5004e1dd84651c2d00461dd839a801f12c40098011001e008c518802d07721984509402d80461954258802f005a19847f38a28806321fc88740238962008c5148013001e004401883b9142901d611a8076806721ec48a4023a14235440098011001e00c42588a31237e29341db8a010f320ed451e803314a2288c0118a5d0952103403a8a1b1432290435886b914922fa44f4860b1a0a29643d5914e948301d40078011002643fa305d1bf149a288c011860b2182176470a4a1b80ea28c4254800f0022004c52e803109620ed451e840d1aa246fc52683b714021e645118a1b004634442818c3b0e3e) (ReplayFast.packedGroup 6 0xb6c05f83e908c13da666a8ac1159a2b243328ad90c0608d46f58fb10ef13d4638f925e9c3747944334deb80da2b8466a8ac1159a2b2441f887110f62b6456a86031b171fbc4504d5d8132025c04a8d5d157a08d40368ae108e20e541da8f3c9abb33545608d8b009209bc0368ae11aba2b345648665046a044424881cb023a03bc1ce8399087a11ec1e884a1157210146bd4d9588e233da6c5c099012e02545568f3d00da2b846ae8acd159208d41db8395087a11ec2388ab9157a3fec6bdc8e115b935761cf83b1075e2ab455e84711c2d34de279857299ab01b4570823513c62b6466a87910a621ddc3bc87af107e21ec5568ad504e21fbc4514cd580da2b844f18ad919622b5443d8fc899631e446ae49e390e233522a1c79115b21e5c560877f15a21dec05c80b3190614c44348d150ae101b604c8097012a01b479e40b590be242c18b926e80e3101c85c406d959a2b244708add0d62362456c807100da1b542a18abd016a278c20b8cb1156a34dc65c8aad0f3223ac68687ed15aa0fd45eb8d8b0fc620fc4348d7b15a1362e0a18acd1592025c04a80990aea478c9338ac49a6f2b345648097012a026421e890b121a20fc36c8ac50d260fcc4758d0d0fda488a658c3b51c35278e566807100da238436a8add15921ac432c8543157a02dc05a8ab913c62ad41da8cb1107e362c4854cb1959a2b246c48ad90a862af453280b9016e02a4510925111d6343465e87ed15aa400c46787e51f463b0a4f1cacd15922ae473686b10a862af448280b7016a025c04a837b17aa369424786dd13c60e7c6ca49e388aa0d8c5668ac90d6229940548a2111d632f48058e711016259a367c7190e79150e5668ac90cb22b3456489e315a21dfc38c8cb11552072c7a8873d0a8616cc7b44543959a2b244f18ad10efe32c455483af03963d4460c8d2b0d9e217c42e884914ca02a451085430dbe241c0498965094a12844d88d1d068a05ec69b4543959a2b244f18ad10efe32c455483af03963d4460c8d2b0d9e217c42e8a65015228842a18deb1a39150e4f18ad10e322b34564877f1ea21cf46588aa9075e1b3c42f885d10922994054926117be150a7d1cacd1592025c04a80990db249a4562454383961bec82285429ea32b3456489e315a232c455481cb075e1b3c4248ad910be2174429883f0922241453280b9016e02a43f68d7111a224d44738dc1102227fc6f5d26112c9370617382ed094d35c62db85b10df932c665881051ae232c40828acd1592278c568877f0d9e217c42e8719015228843378ac11ab6344490382eb120e37047f38f5d17d135c604b809501323d424f1c6cf19622b345648097012a02646f58d711782278c226830f094a072c55481051ea3480479e4bc1959a196456449e39bd635c45668ac919621b3c41f8bc114ca02a44f1890d18d61b7c04989b11e8619343248aa901de14c40e5811d158212942508049216e39d6172834493c737ac6b884451572113c3678907159a2b24658883f17821d5453280a914423f9c4f18f511582140c7ae8fa3129a25945078d1d05d60b8c6888d4b1ce93e8e2fb901e9ea32b345648cb10d9e20fc5e08a65015228842988c831fa21de43d78ad9046a2ab44278077041e25024f1c9e3158214c46418fd10ef21ebc56c823521d62ab24f1cacd1592025c04a80990a06306c7cd88d711b21c6c3f691050c822b5434e80d7158a1f943f182d10b32278c932810b01a937ae65886cf107e2f0404b8095013219548298ac11ea22aa40828deb240e10f47d18396a40f140c5668ac914ca02a451092071876191432086b311ae24346358c1b0dbe0bac7d05207996202d40598097012a026406b81371f470ee479e4deb9ea22aa432a8acd159232c4367883f178212444828a65015228842268851061e0c6456c8deb0f5a2ab41d680771f4a127c892820d041e0ffc55883b906f2035c47092071f453d468298ac10caa2b345648cb10d9e20fc5e0837b092224140e583af216e2b646f587ad155a012408f811d017a49847f68f51089a31da7f6c6dd1fd949865668ac924a71b7c8a8c44f12193d4653280a91ea142de5668ac9039632c4367883f14ca02a4510884f10a2180c92986fb0dfa1de436f89070a362f2425284a122a242da829cacd159232c4367883f178229940548a210a62320c7e8866f0ef21ebc56c8aa9046a2ab44278851075e0d044a3807704fe113c829522584b61f026f5d2611a292f063bd879924491b3e65886cf0ef61e643bf8797155a2b445e08ac08d9f24245668ac91962242c2228ab9087a1b3c04b809501321b6456286930d22058c2ba8deb072a49c41fa82b318122b54933c59924cd49c604b809501320dbc79e4deb846a49bc568826113c6166429b8deaa4df1c643b1526d8d423432935c205045d3c964028d1c9aeb1c643c18d789963348c55a844b159a124448280b9016e2b747928cb1100249b456c4cb19e4a32c45568ab5089612446ba8ad524d62b644858905159a02e405b883f24b949ae4218e149aeb025404b8099159a2b2455a917f158a3c946588aad24de2b643678e15107e49ac6ba526f959a2ad4792844b0922241405c80b724db331492ec93511a13c9656e8ab519622ab41d0844b159a2b2453280a914421fb447588ed1cde30fc635817f0d6a1bb42058f250949)) (q (ReplayFast.packedGroup 6 0x3cf225fc35909ad017e02f84bf00da2fbc47e81e10e26230426b44bf80da017c48186cb06b2135c95484cf0e061c1c9518c0d0c91017e03688df164a017c593877f083a240447f8bed1636187495084ad097e12ec468883f1f3e2c641ca823524dd3e7e46f8b250e320d8c22a88dd1f3e4a52950c06d2541017e036805f10ea21cc79e81db254e0d6445b86cb0e254a9e02f887510e63cf40ed92a7163e1eac30f88d5255723f438952a980da076c26b92a192024a82953c06d11be2c943cb85030cba017c43a88731e7a076c4348b290e361cf43f6929712064a8673f8bec80bf237c592805f0f562c7c95087ed102a2ca4952c71b1a214a8602f87ab163e197446f8b250a064a8495188d1120612fc38952a380da23f484686caa54301b445d861d17da240c94bc69b0d824a5a02fd2a10fda1dc446f8b2519823f4429b8b1f0a061e5c02f8ec716514a8603688cd11960d6430e86cb17da240a02fc06d102a1f8c46585bb0b362fb402f529f8212026a94ec1b901a94a6e3498b20a533179c80052978c7a4a563148b20a52711541b1838ca52303ec04d528f83b63cf28dfc1b501a646fa946c53f16554a2e178835ca513095c67b40cb81960532943c25505594a16084815f01a94a0e1318772a5031a44590527f83fe0af293ec7e5165149ee48689090d0a0c6c2ef8cfea4f32c6c1b18b18a4ef16fc2ce527583721212939c6990d2206240b2527180f21b52934cb5510022d3a933c0d302c9499603689172172244a1d1c3a3087e3fea6dccb730caf1e4c28186571b71498e3c0877d16ed498603680151ddd302e38c8c0a9f6f2cac7db8b26a4bf1ac43538b7ca4b7494434c86910312171436a52518bce16ec312523b886a1a6434881890b921b52911c1030c99481e12b8394a40701b41678cf2a40312048f251f19102244a8f2c8831229478e197888ca2cb14b4324514b80da005c00c801514b9444e2b785710b86145a875c321055d42e60dc8c0ca16f014415850ad80a20aba766c32d0129359e086864c812b01b404a4a2386c6359a445c7c31d9922263be8a228da32224052888a8d9b1b3403d86d0a0bb18a482e41cd9e1e0732851c8d92145407632f901ca1571e4c6a6402d805200b2816c78d1af13cee01d8f3aa00b02b48164f4b949e3d2a7fbc71b23e13d7632b8f5c95031e0c5404ee38f463b8a7dec78320093e8e43a9164896302c42584f69807a42aa76bc87b0ef137961dd91129bab0c947de4d938bda498a50dc2071435363e06990ac9a5b13cc2b44d238ade17a42b94cd780da005c00a8019142131fe0368017002a00645384aa599ae026603680150032005c552409780da31fa04ac0171dad01b604c8095012e01b479e4d198dd618f263dc3b508e20e525e0cdbd07292b861b18c2895bb1154637406d80da375256cc0d70c892b560e18d2c95a323bc37b82ed238a451a566c6d90d421bd2564c83124b52b062768510957b11ec1ca4ab9820a0ee41cc4ab591ae18fa556c66f0ae52aa65f484b094cb1b746504a2185d20b9413f45439f3609e42a640b7840e08ba036cd2300d902ce8a58412815331ec2b5406d80da2b744008d1880df041464a406d9b2601b45708ad9124a2af403783ad216e2ab2037cfa315b22b7485b8f691b2601b45708925157a3464406880b0fee2b5405b8ec301662aa45e0854315922ab445788b90fca1cac53280a900de28844778c5f07fe103455c894b17d20b444bb8951045e0de41dc8ab51fee2b040268d8f0f56468c56880df0482191439d8280959302cc5548acd159229940548097012a288404c80d701c61ac4927863f231e34747af8de5158942de0598aa91f462f0456e8ad9016e150c3d687b7078a2b4456087191ed223bc1ff8c1b20a7140c822c20d203f19147d8c0d706f13e8e04b809501323cf205cc2d10fc902de68c806d15c202e405b87ed0fee480c4674d939a46364c56e4f879c56135a6c9cd931a313da656686b11591399e12983949bd7006c0754d4f887e353a6e4cf650c79364e0368ae11002364c56c4d858942129c18683449af721ac4928d5d88d62452558c77f183102ce6918add159a2b24358865b15622b64059811100da2b840548a210132343456a886b1a321fb4406880b1b261f8c4928abd249e2fa44f491a70a7a498c69bc6730c9134665668d1895632b345648d2322722b72230c2151322274429140b3956235ec5668ac908c22b0405987ab22722b6268ace670c7902ce2308ac100da2b8405c80b3190621c443d8ad915aa345469b8d309a67007c28b4cd592421212230cd2315ba118456c8801247513e6079811c88c301b457084f9123a2b742308aad0f5a372491d44618f2e13e40368ae1124a2af41d78acd1592072c48e8add0cca11840248077023e2b34564866514ca02a451080dd0d623fdc47544f980da2b844388797159a2b243328461017202dc46988d10f5a1fb455683b100920a041098d110a063e1c699446180da2b8411a8cd5158211843bd87931b0a1dca230cd5d156a0ea45668ac919aa2b0433282351bd61de43b9851b1ed21eb45568239047a01242a585490bee17f427c8fa308c204727d1ca650152288407980f1179511865668ac90cca01240368a65015228840e581c1038e2f240498be9127e271c10980f106ce3b8c08d838705ca) (ReplayFast.packedGroup 6 0x309c5948b2511ca205459591799b6229e2856cf3d0372193283bc3db0d0d418e0828cc29d4f19543349165163d39a64298b2897e31edc8564865875e0ea458e846f163116961d48b1888c306dc34942b7880a464a0e6c051054d01de0e688df164a01dc593877f056e2edc58c8f9f0b4a21945948913123e24745918b2b08c23edc3f785fb1141169615b81cd163a219448985a5123a2caa432c077164e073446f8b250efe0adc38c883f065e1d8479e851b1ba10ade03b81cd11be2c942e88c0517e2244c47982b708c21f8c2f6886488c32cac5938b291f6e1182432c06d014a028c43282b706f612140e68c0517e2244c48f8b23253623d447b88f311be2c943f187e517b2494421a858b0b2a0fcc16482d1164201fc50a869d0c5218f431f850301ae2c7c0cb80d503d604a4096856a856f01dc59381cd180a2cac5f88913123e2c8c052929b11ea23cc4328b1d0ba2237c59287190efe2abc5178a73163211ec58d82b716521f8c5ec857516421a7431486850c7a237434586db0a0a13f41b4836b028e24ec49f8d1d1792201419f884d11450ade38c877f10821fbc15b4bf190ca2c740e68c051656174446f8b2500ee2c9c38c877f107e220459487ef08c22c6423d8b1b056f32c43e982b7056a0ae470a926f042a092c4cc899088c31fbc38c877f205a34c428184fd1832228c720876105c61182432c1cd180a2cac2e888df164a01dc59387190efe28bc539892108e211ac4898b19163620fc4408b290fde0d8c8d188dd1a7234c47fb87d30c52137c8a082b91dfd01de0e68077163a248423a84731226221479e4077839a237c5928dcd16561e443aa843d145e29cc03b8bb716320e94432883f065e21ec79e8b2908fe1c6c3f78d311636385445184fd18de0ce48d18f5117e12ede24184811e7921960e688df164a373459580770b4a2ca438d891311ea348458f8865012e3f22432c1b708fe120c3498b1b16322c8433ec363182d16960e68913123e2c8c32c88f511e6237c5928791087a2abc5178a730fc61f942ba82b3064e3cf40cc81b708fe120c3498b1b16322c841b183a50d3a18a446e910507c61a1438f911f080248bc4a04077839a237c5928dcd165610f40528885122623cc48f8b23253601dc59487e30fca3a6c2f68b210ee21de434e8629041218f42818b1f0f5e1694132407791be2c943c885d109222abc5178a73196234843f78b1f0a5e1dc43bc87af046a3bdc57f834100ee385410784a5108e070c4a045a58fc617b40fed1c30ef1073659681fd1656073423d848308e2120458d8f3d163a48cc62f87f10d362ca45ec86a7164107360fe8b2b165a10f458c85a50cfa21940e68b1b08fe11f42358f3d163a40bc5db4e078482091c10a4bb796562cb45db8d0316522c6c5578a2f249e23ac3f688070fc61f944a585750b2e165416889871642027c314868b0d0a02ec0d3814c976f2c9c595869b0d4e2c843488bd90aea2ca47db87f10e421f420e6c8650cfa2c9c58c85a5122607f45958b2d087a2abc5178a7306c6093c0b98c6f070e2c74124892708ea11cc5918f3d25363eac65e85d112ca06ac07986b10399219633e8b271632169448981fd16562cb421e8aaf145e2edc1d4892708ea11ac2398ae516463cf458d8fab0ba2093c3588d0311d62ca43f68e6913460d8c5578a730c92194c33780ef163e0e3470386b10492091c15e8d7712ca069c1f5467d9632169448981fd16562cb421e8865124e11d4235847316463cf458d929b197a19f41278ea71dea0e9c1d490630ee21ea447250638a3614bc58f8603155e28bc83191790a953a9e7538c6e90cb2c642d281fd16562cb421e8aaf145e2c745db8173163611fc23e8f3d0a722192817c40b067e127a7f1c5ff0a021512432c779046a379c1c5467d8ef61e743b8852f163d16960fe8b2b165a20fc19785a508ea11ac79e8b1b110222142f7836316522c9c39087f11852340c3e8867d0d364a0233fc1e30e2916960fe8b2d176e2c74197883f165610f45578a2f02e62c6c23f8f3d110222145948b27177a1fc468187210ec6492447688a10fa61f440bf85a50622268c68e4173880a0d8c62f9233049e31bc1f283e30b6e05cc3f88d1d0e8607e481741fd965a10f45578a2f03fa0cbc435887110ee2ca45938f3d08ea11fc2418b1d16362c642028363176e30a462f923320160f941c385b702e6347433f907683fb2cb421e8913124624945918b1d03fa11fc241886483fb2cb44898923124a3f8c0fe8f3ca5372c8c32a86670cc619345728649163e040c2968f3c9fc72c74591843d090211f4432cb1916360d8c2028c5f07ca1a6c35081432535090e3588c5e83fb17444898925163a248c5918895165a241421e8aaf145e29cc9538b250cb21ac462f8b1b08f62c645db8fe31652493c47788eb05da1ff468e895d17d226044ee8a0713d24aa40fe88d711b618ac7af83850b02090c0fc824710ca1f620fec9750cb218f431f81fd001213dc8d380de83fb428c1c2838711ba02f40fe893aa55318a48c791550afe1f2c85188dca2ab1a2c34281a722a93f8e0368b1d18be2c6c5578a2f10261f943f182c905a215d42cb858b0b2a01fc50a8b2111d605ac05d862923261a2c342863d05da069c0a685b51fc54a9e39588e4a54721dc48952a18f6e23527cfc47508e6))) (q (q (ReplayFast.packedGroup 6 0x647f750b980da0e643bb90b90ee54b262f792c78d32194c34892c583123be2961c0cf021d4b0623e83f50652246a95fc32d04c94af6225890ea5771fa43f1832905a54ae60368017002a00644fd52b7864e0b4a95ac5ed09de166a959c6c30d254abe00f859505a94a9e036859100fe1b0c94bc1550d2530be3d78c2ea4cf087476f4fe9910e246a71ecdb50d3a18a44248e3c9df306d49334865955e28bc539843d00ee2cbc43285d11fd2237c5928ef90bde17b432986490caa4a5c5948597164218a4485890d0db21b8c591866b0cda2c7c57285030c7a1aa49538779164e1c6442f8d111ab60bac82d52a781de10f411a839316320ea41c5529790ca3be42f6865301de17bc03b8b2f087a309c4858b2710861de43b88b2b046a0e4c3d68b191dea0e2a77cc86500ee2cbc21e8ef9252e17c43f18b29184e14e4593529780da4a5c5908ef91fd2237c5928865014601dc597843d0d22339434c890117b60fcc3f48b29184e242c421871b164e20fc5958ed90ee217cc58f88c71ab6083418252979df2219403b8b2f087a242c486883f0db21f8c5918b29184e210c5938b2b232314e430b91909df33fa446f8b2510ca174403b8b2f087a2abc5178a730fda4a5c953883f255e2c8448686d90dc619242f98b230cd619b430b8b1f15ca2cac61d8d1101b2214477c52af9fd223f434852a780ee36f459752979fd21fb446f8b2510ca14e42968b271bfa2c7a7f4c86500ee2cbc21e92971652309c593853900ee2cbc21e890b252e2ca46138b271fd220fc3b8874711c94a5e5968fe90fda23ac34d8865252e2f645905297965a3fa493ec7ed24113fa603b8b2f087a2cb4486890b107e21942e88aaf145e29cc93e8b290fc6165c2f68b210db21b8c59186490caa19ac3368b1f11ca2b94314920923264abc8c7872b01ba491c1768bc900d621447f4527d91ca01dc597843d1216210c5958c27164e21943d28cc090cb01dc597843d252e1fb493e8b2d121620fc4328f3d25660c9c59587e5215b1fc4594486580ee2cbc856843d24fa243436c8b21121620fc47292970fda1ba443281b9036e194c34c86931b2613bc2df86d50b3a33c40c987e5250a2854168820716361d4c3d480c2a4fb01b494b87ed10ca2c7c32e8077165e10f446f8b250a0649f431e8645121618a406b883f16424a9c79e81b9036e118494286530d3216fc5ed84ef0b3a3e4450a52a7a15a01dc597843d11be2c944328b1f24fa243436f890b107e1e5c281865d0c7a19147b1862b0c5a0f7c94b87ed155e28bc5398307064e2f243f2893f1652083c6138d2115fe2c9c7d18b2aa4fb237c59292970fda42b403b8b2f087a2abc5178a730d361a7459084611e7a0c1c197832724fa1f947b28b291216216448686df17914a5e8568865163e197403b8b2f087a345c59688df164a1e5c2818d111a2a1c6434d869d121624345938b21107e1bac2308de3012e32ca856c077165e10f48568b21256a4adc59688e5121623ac41f869b0d2606dc79e8097064e4a9c3f292971ef94ade03692b5215a2c845918865163e237c3608b2508c21e5c7cd8d111e7a025c106871b0e320cbc193820b16522c9c34987e50fd61de452884ef02b2285295ad0ad16422c8c4328b1f00ee2cbc21e87ed256a237c3608b2508c23cf404b832f064e0c843f28b29184e34845938b2b0ef224a428d88d10bea378a95ac7ed215a01dc597843d155e29cc596890b18d6243441f929716561fc44288b290fca0c9c79e8199202d4a5e03b8b2f087a242c41f88e5215a2c845918865256606e494b8652a56701dc597843d121620fc4728f3d012e0c9c3f28b29184e2c9c954c7a50ee54a5e03680a1036e1a643498d9309de1b0c67886bf0f4a167403f87530fca0b2450d50ad9646219458f865d00ee2cbc21e8aaf145e29cc3148c6b1216243437192b31e7a42b40dc81b30cda194c572851b256a4a5c59688e5231e464c92392af0e5603741768bc900d64aa294bc65d11be2c942818de3252e17d444b871312522caa95ac077165e10f448692b31e7a06e4329851b164642b43368ae50dc6242c635862910ca2c7c32e8aaf14e64ad44f48bc910a2482459688df164a140c6f1863d0b5e476a6f1c65d0f2e378a95ac865163e19745578a2f14e64abc59688df164a30ec68880d91f894ace03b8b2f087a2434371890b107e31ac3148865163e19745578a2f14e60c1c1938bc912d2254c4ea92af165a237c59287970a0618f432086a920b649f47cd8d1104261c7438c8fc50a4a0364958c04b0a9149f63f687fb24f94abe31486a7231e464c92388eb05da4ab60bd8be8a54f4a9c3a38773164d4aa6502885110b6203a940c15b07f52196940866b16464aa4337886515c94aa60368077165e10f45178a73060e0cbc19583271f922c9c6138b290fca1fb49538b2511ca1dfc60c881514a22cac0b58849121e228c45086df05c63bb2432d2810cd601dc597843d1e7a06e43298ce30a3614c42a8855b164e331403b8b2f087a309c594886516464aa446f92a70ea61f9450d8c4308d22cac49a88caa55301dc597843d184e2ca459288e514f22cac40a88cb119e24ac199872f16394a068568077165e10f4197832b064e3f245938c2716521f9494092a780ee2cbc21e8c271652204c94dcc4316554a0603b8b2f087a) (ReplayFast.packedGroup 6 0x50fe020943d808a194aa1dcbd9002950e659d83a915e550de19787e2a86b2eac5a18ba51bda2c527becf7d165d2b062de8ac0a8672d444248b54a8633be434a542f92162cba5f3cb91171a2e3c59c8be7161550b65ac8b6b04862e52a15c001144d50a65b28c2716c5509e0528484a84b24d446887b89cd339a45935423803200546a85421a4c2042c2998044a83f2eaca0ec85317492f9e1208be6a83724ac4685419841a0a9aa0bc0d127f1505668b8b8aa827034c6c793f90281504676088eca81f19745ba540d8ac2170c28c443780f601f421b45538aa613ac28a540b843e0c12a02cec1280a2e72a04c2cb0415501e23e847f002d50165d587ef175d500e5cf8bad1a622ec2a00cc2717314ffe19783270fc94ff649788d0a7f7120c2408016a7f306140b253f78436082a9facbaf17562c545a18ba527e72104390902ca5b34b64585532f88e24cba9f8c5630aa619229f7cecf17654fb648593eb9732214c5cb53e38e924f8a9f4c741173d49761ae925c9b6f36dc5cc8721172d4f9e8f486d10be54f962b18648a7c710d434853e1975e2eac6588b9ca7bf1ac45c553dd96462cb4595920516514f6e47586b116bd4f665d78bab1a622e729ebcb2b165234c459250b3884a01fa7bbd0b311ba116c7bb50fba1f6282a9eac07f27a716446ed53d18fca205c6399281a3ce4a029e7c1b9036a0ff29e6c32b09194f2e5d286a717014f26497867ea78f1dfc937445388a2114c5e453c584520f041bc53c390821c843c28760a783070437b81ab02394efe11f88570ec54db600b936ca12b24bc84a53bd90021cfa9ddc46d09a94ee61ad87ad055d4ede436886f24c14ed646888cb063a0bc43d9835ca76716ec27853b184364a1a66cc61f19b14ebe12a937ea75b1dc43bc87a904c94eae0848652a75308941bc53a78c92193429c93a5820649829d1c80124654e863d487729e27051c7894f31875a3cc29cfc32b04c94e7607f80d4a70f03f41e8534b8c0643125dbd38726962eda9c3c01b26ce4e1c240848326994e1e9b3891b0ede486a9a5d34b12364e1c24493890ca54d2e240848312224d2c9a68099013e4e349cdc3930ef12ede6438bb7122d4e660b08cd6a72f04141de839aa72b26c46c2539384ae0e729c8c34f054d4e3e1298a2ca71b00642998652a5cb2214972538b84b630ba8bec87122f94e2629b8044a70f043499853858cc219745764a2d890628b29c1c5391c1611dc23c8098a703072c5ca537f8f521dda9bec77910e621d400b537b821a11bc1ce53618a7211bc2369360a6f30eec663537788ca0fda9bacbed12054dce19088d0a6e31fbc70a536f91a21fb4688536d802a0064533536b89ee24ea9b4d18506760a12799c1c51e654d9e0858652a6cb10244ad536388de025c1da846d24c20e629b0c01726994d7e43f887d24c14d76439887524c14d6e46988cb05fa0d729acc99512b94d5e086876f0ca54d564389353924a24629a8c59925754d3e3cf934e9c2f0edc70b534f8fe235929a6c5370a720054022534b84c2005c752c8851d494d260c681e4a68f1a746b65345876e331a9a1c7f1114539f61318e7ca68302f407c533f88063bb22c3c5870be6170c278533d8852079a7d4cc5f07ca1a6c7d451ad8a9246b42a6533b87fe0de21b0c2af055a0be41b05339876e481a99bd25f11dd37161d88dc4a66b1dcc1318aa4a6671a6c62f5331910a221c930532f9272244a6aac6591aa94cb609e8137030607a43858912a65721bc994c351119d457642d915ca64f1eb4878532588ea2452991c671157204147968e031986025a990c6a70d154c7e46288b906094c76214842700fd4c6e11a824115722cea98cc6930d22056c98bc59100fd4c562118e7aa6274c4457583a515cd4c461d783a916654c3e57b83af16c94c3612d8d94a6170fac1f3836906d610242038be2a6130d044a35257880a111462f92330942127c35586ad243e2fa48615079a0ce495c83c9307909e425a83cc459049e41e44b291d8a4af419c127890d18d61b8c4b28bc924ae4762982c6ad12cd05ce21f8172859b0b3400b5303888a315a980c26104a61efa97fc41b083201fa97ec425084601fa97dc57912cd4be62328394a5ef242c6358cfea43f0bb490f518585d2461297ac3a106ca08e488652f387e64ada978c86d10de0052977d2ed161a1e345cb52ed8efe1e6458751f3973a1e6458a406d80da47ca5f5c06d17d53d560368f54801f01b40074eef80da3bba417c06d105d3b760368edc9db701b476d4e7d80da39f2739c06d1ce538760368e1c9bb701b46ed401780da005a00ac06d002900660368018906b01b441a4e0b80da382a365c06d0d9533ce0368cf298e701b46394cef80da33ba626c06d18992fbe0368bee97db01b45f64bdb80da2f6a029c06d00a501560368054981b01b4606407f80da01fa52cc06d14b129460368a50a5d70bb489b52e98c5618b45e652e780da0fd41fb82c902b601fa972c52f0ee94b8e38c877f0e7905164ae814512d1484638d9210a5c301b41538c2f00a94b7e1df8f2ca5bb248c48b52db9762112c5b352d9967209045c64173874a05ca96bc7110e2a171431151e780da479a96ac195086d4b4e181830106f14b463588d0ca59f10fc0b952cd80da29443f252cb8c92194c337810e915722a44554fef80da)) (q (ReplayFast.packedGroup 6 0x194c331800d995236ac33a83f707ea1a3c15984f10fb201042c081ef13ca2534006957fa3462acaa7ec6990b7e479c4e1c3f707f60c9c16a40db81b61dec47186910aea1ba41e9867513862cbaa30d4fd184d270e5948b27184e214ca7e87211212020456d89c30fa15076846807e93871c846a48dbb0fb21ffc2f083110dca270c4d45093841649842c9804081b7036c47186bf0d8601fc3d887b3212619246c995830e9655b2849c6bf0d8601fc1ac892f25fe424c381866d08ca518206dc6bf0d8601fc16c869b0dd21ec43d9877b2afe296c54f8adb174a2eac58a8bb316f22da43908853283a19746dd93bf20a2309c28e851f1ed2113c49f8fc120b6036c31f557f91c61ec435f86c300fe1a6cac08d932b0e10f4abf5587ab06394447755859b7654dca3755838d32058c16282c1008a14ccabd55818d7e1b0c03f87b30a26192432987010dfe19b4ac081b926e61234930810b07261d2ca9d8bcf008156061e8869b2192058c3478d8f072a13c40208d1b1c8d55fea378b2eaafb4c74182557b8032058434c55798c9219b46f04ed59daa3eeaa67c057299d424e36187030e02424c03f5577922e55d63808648aae71c1c269557197662ebc5b48ba522be2d0aab7c17b1a39523ea478b56978b21ac5e255558fee2d82aa3d5552a8d55b61ac92ff060955ae3018b78aad34bfc1fc5567969a317c5af555186525542a2acb2b28aa2cb2ab2c65d16e5558e3588b38aac31ac45c7555f87ea0c7426754dda5fe537403f555d86a6134a7c9cf93072953461dd94d119ed556e1ad83bb099951e6a3c8b4eaab32cacaabcd5f16515556484890d10a654daaa9c2c107e9537616094dcaaa30c943bc554f96c230fc59d554d8cba2dbaaa5c88b11d2503c3224bbb97760e941d38b04aa930bc41fa554796ca30fc59f5545964e352459455438d221a4c2de815b00fd4c063bd82c52a760fd411a9301083255065978749121654dc630953f967e112c5b2553da812097c00b553b858a082aa9ccbaf10862eca96dd2db168154de5b1844b167954d65b98b5b1a4e2cd24acce631a061fc40bf88a30fa61f54172872712b154ce16883fca7db2cec5b0844b27d954c65b087f716c954be9f58908aa5b005c12e9408aa5719140bd88eeaa5302d44b35041a81209448205409a812005aa93c86b27a954968f4809f2a471f8ca5e8890aa434faca5d551f813a027c04d9040aa3b14fc5a7551b84c60e52827d04f165554665938aff1af22c626c6d4bd17b23632a18d4310c99545e5b1843f167954565d786b1172152fea5f8ba4aa27146c6dd5511909236caa87c649123617c429d550d91de542e9f28b1aaa130404930550791de23ac70087f12a0b2d5462f8b66aa07018c7cc8908aa0336cc58e54ff96d20eb458a54fd90a636ec6a48909007a53ee18b85e1035a405a092c395024a0e72a7ccb49088a2d6aa7bc179094d53d604a9261073553ce0698040a9e323b4856d0ad165553be0618b4c9f773eec5ac54ed96ae1ac45a654eb96a211145b154e98eda194aa73c44b168d53969028b54a933526448554e3946a0a9426954e197aa2c62a6fc2c329bb0d341824f2386c60e9c79154dba96e2422a28c2cd28a15366166820a8023010402180109f333e645b354b197b252c434954518fca3b34a288890a9af0f2c15354d5914a0b9c45054b9802a0564a5c54d390d62462a68c2930999533e1e481369403064450054cd80f2056404e82d2a9973c3c56354c9899e134c1e38e34a98f1d0439e880526b34d6410a54c596ce10fc5a054c38c8205f431e54c1a4f22372067c0cf008152fe3588b8ca97b1f8c19487e8a9772d3c5ea8b3aa97352b403f54b7a1f621245a08da516a943ee5a88da51679410600a90fa9b372e7c8208d9aa1f7452c66b801721f64db2a5ac251041552ce10c820aa96302844489490a95f028444854ad910652ae16187e4a953057c04d54a79236527434854a5967614fc5a054a38a7e2d9aa50d3e511d9527e3a48908a93b17bc6c8549b968e52662258b30a92f0b343f2549580364aeaa48c15502be524403f5493886a1f8a9c3c39d072a4e1c02054919f22026aa47c43f168552361cb839500820974930541da83a2422a45c87506a64ff2a44c2630739521e5a486631699158e5ab8455168515862b185610e19521659d8b3f1dca3b1aa41cb4f088a2d82a40c5c90d2151fe5ab844516d151f65a9844516c951ee00a8164a0372d5c58a8b4316d20e9c21f901aa8f310fc5b05477a7c623bc6868e008e931d24424884317411d265d188531751144e3a48512a8eb0c9c1908304a8e72d943f88b66a8e30b243f44d9b973e2ec46cd8bb2a8df39a4485546d9b1e1942a35c649181a244aa34c86b0fc9519e9ff82c90fca1fa42cb8890a8cb06e4930546392162cfc4298b3ca8c30f3426b545f85920c12a2ec8411ac9516e1d38bf6a88300742cc9440a8b31b0c03f5457965651566818b28a8a72c647348bd4a893028ca2454518416027233fc9270cfd513e0dc81b701aa026a518cb2d163628c49f2c4051639406e5ab8b43174a406c58a53e3969e317c5b04513a7c6172428993e5289b172428c5373865e4dcaa25c0c316355126052848ea88f194477c8698946323bc5c98b6914622beaa22c3592835510ea0288eaa8831a640c481b702c9) (q (ReplayFast.packedGroup 6 0x3458d47d5801a396c3bd959d0f6a53844ac8749293e242c6d9843d243a116422b87490ef619d496f810b021a49cc6c986490ce61ba43ea8a9f15b62e945d58b79202e147c6dd47d5887a4874086810b28ae1f5434d86931df228a40c194d128e51f564768b2b16520f5c3ea49598e9219d451b8a7b156e2d5c5a48b5516a61fc448488a1285e180c2ff85f9035a25641899016a9c319d4acf874929c1567e3a48a7b156e2d5c5a48b5516a62cc43f888a1121250bc30185f908ba116c80b559d8f7e2cac5948b1b01862c9c33586490a364f0a72dd58911c6396aaccc09b14e202741da94f4ab2f05643495461929a27b4acb4e5b801a5184409876b0f621ecc3bd8e5aaa6b06acacc4e5b964e396c33a8b1b01861ba482a8aff2a6a20fc3f185991b264d9c329810d292e0102a9ac90b2a6a2c7aacdc3b115c954d622b8459155e29cc57286690092242480b8c530a3e152a72dd5351cb62d42a9acef529c220fc3f18d930ca603bc7908b189cb749e477a8b03166209041c480ef1cb620fca9a559983420472acbc5490a9616b4304546191c65182acac40708120f5c7c48f18ab272c0c1d38b30a8c31dec00687b3165e19d45578b1b16522c9c06186e928c100363a3800ca5b7243448492db109254daac8c41905ee0fd2ac7c7491215560e3588b94aabb2de4a92c6b116dd50f600c9261287947ee1a98330949321dc468400d91be0032261c47908ee005a006c8e30a26003426191fb2ae25574a9295830b22165c16882210fca4c6403f889127fe2922aaec1632a762fec34c946727fe16442cb807f2aba0052ac1c513142a55c62cc84f10fc617c4a9151fbab0655c48fd5583a3d20b4410585970fca0cb4448557190ca54ea8fdd5710b2e47ec04f5571aa4655062cc943e8987562447184c2a9fb058ca7e8bfa898700343a48dbd09854726a2c92d899bf415457546d18d261a440ad858d00fd130e3a58cdf09861ed400687490da2144c3bd93e702b6058403f91c92a820fd410583ff046a094400b85890d221a6c2e285f30a3623bc3b38ba4aa83056c03f81610596005c2c4869128b24f728e4c15b00fe0584a9d954107ea0ffc8e48ba517562ebc52e858d09e2146c6c351c9aae2472404e5571a392027c2bd51c98b1a4722aa0c15b00fe0b5404e858d0d2213c434d851b28ae2e94980cbab1b0e2eba66fc4c30f6a00342898227260243240b181612a820ffc1f8841905f6337c14a80432b0655c412b958eab071d24ac1825729ea164c8e44cdf8e921b44198958f2b0648747778cdf0081560e48592db1cc654faaa0d0c902c2058c3bd83f505660b04ac79541243a3bbc02085932b0613c2aa0c1630e925504484558fa296297466fc59319bd55063a4890b035a550459487d58fe2340c3ea958d8d3655162ba8690aa832b5c52b8b7717462ea40108b410e4235246dd84d92346147c5e6553b82c62fec86483f70d3251640ca8fef8b7e1b52261c00d1fde130ca04c16127cf4324ac64fef8e9236f2261c74b09852f9ea2c958a8987003426145278832391ca9d44c38f7e1d24289877b1b7a3fbcac6815b00fe149c9f394092a5a08d472393f52a820ffc477913d0d362f9c30c866b0e1a130c38753e78c1a162429693e68a4f1d246de958d2a8a149aac6c00f07ed55160b1815b013a01fc2c68ca58a5213c2293c52705aa32927f7c77b0e9236f43df86d10a26551416083f505f63fbc198558b8e26159438855458e9236f486481630a4e0b141058fef846a5512293c2670a4e335c00c92611fde29141ce8721205a43da293c527013d0036006958991c62cbaaaec1b903260352006d55d0019561e41f8f90ab0b0b24ac0d4592631394e9ff8e52a8b31afca2c555d8f625572abfc66d27915576896954d8ed651bc2bd81610d32364c32495478ca6040c339546fa7fe51ba896c76b225a10f49ff890b0af620fc0dc95358fc64ace6c98652a25b51bc2bd8161225a4acc86493d4a8df21bc901457b803249842bd53b588ce5572849cb1507622bea568c90d12120c6ca658a9714a62eac5ba8b8f0d622b4468b4dab90be25921a3c96513560d1a006c8e3001a2cba06dd3970ce500366d580db0f621ecc289877b001a1a446c990930c92194c0828672a1271dec06d87b10f6650d42898dab001a1a4c3488d9317f619243298673025a1d2c0989093146a0ffc47794bf0d624ed2849c16108ce0fcc1359092a32b164c00c400d801a11947978673232a1922938c07d24e1003634d92d9286a23bca37843d07fe0fdc0c486d500fa168c00652d98cb25532006c43d0d3623bc1ff83f515120fdc0b0868f02c64b6472394090ba22c9c9da8b29087a1a6c47783ff07ea0acc42987211b76352448487d9007a146c18b86df09c6003432953b596162e3c6f68b38a5b30b5404e84f1232b146c5938dbb165136ae06d87b10f661dec6d586910aea364c47183d30ca6192432a8673020a2cbca379537286a551c48381ad2a7e1c84a9a8dbb1a921f643e8803d0a3e147496c831703f20b8415d8ca91352024cabf89489b57036c3d887b30a261dec4718b2f126a36ac8ca843d28dd465675783f707ea062436a807d0b8a4ed419482d51c8e46526d5ceaf0d3650d4a379547165223ac21e9537120e06b439095352b0a1ff46a4803d0a36147c28e92d9062e) (ReplayFast.packedGroup 6 0x1c64ad9866b163a578c6d88764abc7129458c827520aa2b94af0c6610239117e38c80b5120e06b493787610076117a501c00d06da1ef45cb8b0d14063f34a7a8b4f2b6b238406154f5902a4ab4164842317ca48645058e3b0ed651bc1fd81b7002d4ab65ed93189f9b205436089290c3e240cac5870d031a19c43498691035e16445f681e494072e744728a8f1596292c3bd8a0311ae53d47e68b8b27be1b7436f86591a2e23bc31e863f17920bb42da92ac9f9b53d433a95b52bc23f32a7ac30710be242c21e8457089a116c5a78b611676105c5eb91f9076a0584639876b29e957862e88c6b0bca178421e87670cd608d41208b3b0c92486c32683950a520114086837129b156d646c8199238a06b40d5890b107e1d6c33595b1071a2d8459d83ad09421924202864d0a5a14a45a7810b00820b349e84fcd8dd22a3c565901694072a3c5658a4b0f8614f444a877b2b6a2e2c9ef86dd0dbe196468b88ef05da578442f809312d22f2450189d5101e57242da8fccabc32a3c5658a4b20a21d8c11f931b1f9e2bcaadac61f2b6a0eb41d88b6115e6577633893c8ab6b19d43bd8acb151e1ba4ada95dcabbf16442e75231867648c2aeec90b10be20fc63586e9151e2b2c33a90170cd656c48e295ad16c2129459d90550c922bcc28d86610eca576e13a9534abab2754ae455b1925e187c33595b10e1a2064a2c55b5920e06b43b18761047e117e2f0901686db00343de877b2b6a117c1b695d4a42b1ad490a55d980d62fa44f68bc90c0e471437d55d596222e845cc8db711c25752aebc2f3016d57565d5890d1212217c6508a53152e2b4c7de95c32b9e574c5c78ad3152e294c650890d1212217c7de95c32b9e56cc5b255d38cb2345c3588e0d2006574697588eeab9f493c8d9436d88be2e840068b992b6a36dc3de88e106d9572e1d686df0dba572c485885f12d22754ae489412b9b487c54055cb875a1b7c36e8907089a4144adc89691502084c17382ed12a60a14546804c86db2eac588877b06d956b612087651cb20e2a844c0ef0ca10db61b683a707622cfc72b8af686db02d47de8a53152e2b4c29e88950cea0db45b295ad18d656cc5c786df2b72024c107823b13624222ad9c92f0c3e3ef4ad9866b0fda367438655b98dbe2502ad5cbf704820d94ad555ad9f7a56b21b6d5c3016a3ef45298a9715a619d492795ad00d631ac4ed95b906da5726005823b0a461d92ae1c50510161cf21b6cb3f18d6493c5298a9715a6252c5f48d1d17923d7c8e286df035623742508b8f080a41541b68af70182198408c55b984824bd4ad5c38b035656aaad6ca53152e2b4c48395ac911736cc5a7445fab6a00343de877b08be2c3c5cb95b92b86293c5498acf2422222c6868d41042616cc0bf894b137e3474484890d10b2457478c844f081d56e65cb8db70ef619d4adc95c391c22e92adcc7f7149e2a4c5679211111634346a082e9041e1a6c2d9817f12c201ac68e89a913ca3cec60787d710b6457415d86df080a2e345b192378cd6187c497870c9e7717748a0445fab6a00343de877b10a6570c22f890911c23cea7c4c853278e36ec6138d270bc211340d6809312d2267c4ea824b09ca48da79dcaab14562c544e3d211111634346a08dbb016a309c17485b302fe42d222fc8e110a6369c22f95a715b5117e6db853d0cea117a3fccf8909c6148c2c089b513a5117e61c8d491b76309c0d685e10476090411f803b10a63da44b4845f134a27546d984e50ff2237222fc1ad0bc2090411f803b012625a44e389d508be139479d88dc8ff356e403482bb0ff113962f084e50a45571e1da83949e770dac1ee8f3b09c63022adcc9b5134a56e2ae1d5b511c2003458687bd0ef619d429e95c2ab8b24bc66cc1e319b1570e5ce8a8f1596292c4298db7121236ec9df8ded20a2309c2f08f69035a3f044b488dd13aa570c4b683d5227a405aae1c0090a4556d6ada8b28ab83107448155b5ab6a2c9aadfc1af2b7b060c0f255bb8c3e19ac38655b5801a36dc3bd86752b6a124457f8a73155e214c6dd93bf1bda24242f08c27035a024c4e3845f01861ba480b55b5801a1ef43bd8d49184e0c5c42989091b76178401d8db70cea56d461c8aaf15fe2c747b48ded20a2111469c89a5136a3f0446e95b992da00242c087d10fb21fec18855b786221f62adacc27087a36ec28d8d49046a4fb432483950cde0f42ad9c6752b6220fcad655b1925e187c335908d2b5f516438655ad92121d84828890b0bc206b4ad5c941202d56a65868d791675569e686958d181d5696077811cab474d8c26755a1a6c60e5aacfc65d169155c6374867295c70eb41d78ae2aa032d444298b52a9c33c9c3e8872116e62e8c6a68b8c9e4f2ea45c78f27114151cea808b1a8fab0e7c3ea8ee8a8a32d545ea8b40801b237c0064e5b875a2d92006c8e3001a2cba615c6bb0d723472325c66b0c95256634c81891db903f607e80408fab039c1bc400d91c6003472d87d512b22cb43bd853d0f6a30ac28987470e965384827d4510ab7194c2ad864c98572cac93c8ef5209e29ec55b8b5116062cc4424902d048248fc8ad89090e461d9c2f08c2a92b31f5472d800d0a2625643a3874b2ae21efca39843d243a5146085810d00825144acec59724e553869168d9f2ae1256672d904f12b151ce7ef890a92b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cf266fcb5f17da238497394ee9283243421e8ca1102a14f4031844f1406250466f90b38b22186c2e74cdf91c22c6c5f3d2e7262a42ca4a0c65912ca253c1d6869b17b61bdc6b682d9092e01344a0820f050928d6011800d06da1ef429e8895146a292c5658a8f173a2f9c5c593df0cb2383468b88ef1212328437a82ed10be16c4aec4be78c3e572466f8be716c1337e0318b4f121a10f497391e7164928d6011800d06da1ef429e88950ef628d45158a6f15562c5466f8b0b0cb238348ab8d17016a328440695d899bf337c5828be78c3e5724484883f17cd337e5558a6f1456242442e885f14c257dc4864a358046337caf28a34a7a732f478c525d93ce181a51ac023121220fc1b68a3500f64f4a51ac77b0046337c92e95fd12122174486836d2c0a2cb421e931d2bf2158c1da8a351e5a31540d88e350c161a4ab02c90d087a1c64af18c3922ae3ef4ae98b232bf2580e5a696019e3257fe35d8988abfb1c6461c95e316d22d7cafdd1572ba5497666f8023001a0db43de877b24ba5796a6595a38cb22b1a92ec491126a2424af2883f00fa205c2c8861b24ba234418e87e699bf008c006836d0f7a568c1d683a70762187cae48909107e2f9c66f541d98e65072afcd31d2bfa2f5aaf2c491121a57e47de95e4ab4700341b687bd0046568cafd861f2b92242441f8be7121a10f430f95c90aca383caed8b1cabfb0fd40ad95eaab47187cae495a3155d57ee248861f2b9257ec7de95e52b9957ee3bd861f2b9257e624895ef0e32578c61c8ca1121a57dcaf2d5e5165957de8ab95ce804700341b687bd2bee008a9ccc815255a0b24211876b1ca64e641fd55f5887a57d4a7555f79f9a238443280c3163657d698a92acab5f072c3338d710dfa16b4971548d91c22aba501c8e11645008e501800d06da1ef429e88950ef6008c5678a93149e2c3c5d295af171a52fc68b86dd0dbe1964477880b101a5234aea827f074e0ec459e8e5715e909fe7d2890b061a0c5c13f55d5841e1cec322863d02f634f2a46ca93159e2594a468f4aab5f22cc5b183ad2b5d22ce30f95c9125e2f9c41f88b310da21bc4858cd7087a076c26995cb9b321c4aae4c5132bd156be3748a4f15262b3c3e188950ef619d4248924f14c2159459e9537121631acae4808d1ce21b9446c95af13e5572680b886122b6282446c95afab862fa2011ca03001a0db43de853d112a1dec0118a2b14de2aac58a95af16161b7436f86590d62455c68b80b5101a2f244b295b32b562fa4881c9e7220556beae4861f0dd22aac3bd86750a2657a4ad783a50aca2c02ae4c61f0dd22aac5378a2b112a1dec33a85132bd225acad7cb0517ce20fcad6c45f121525ae05a9157249e298422f896117d231ac4d88bc9068a068425245658c3e19ac326810d276e575440c88b92b5d008e4b58a03001a0db43de88950ef6144c01183ad074e0ec42b28b431cae2bea2b2d5ef1f7a57cc8ab87192bc630e429e85652b571b7436f86590d6225947f588ef291b279c0bb8a958c0e1bf22b2cb391cae2bc2011c77b2bde1c64af18c390a7a56b42b28adb16d22e4c36e86df0cb2572c5e4896512d201940348a8104260b9c4a789d50e820a1413f95c909fa013411a82411f82008c5a18b2d01b20ed431f83990dda03bc08c4565abe63ef43bd95ef0e32578c61c853d0cea572c5af845f121631acad5883f202e2ce40cc8b231d2e19242b28a949d2f0ed4296852926c63aeca464a95876a3a5c9b39363152a5232aeac6490c9a14b4294810b292e3542ae5d5ef0e32578c61c86dd0dbe56e4aea8968ab5b1dec38c95e3187214f424889352b5a2b6cae58b92ab5b56b4af9c0b1015a40ee5638659207556b63bd853d2b5a57c62ab85650c9156ce36e86df17922fa4ad8c6b7081a23baad6cfbd22ae57bc38c95e3187219d492795cb17d2117c4858c6b107e2f240d084a509420ccc20288d1169a1fb440c8d4791d61a6c98c496b801a1ef430f8a030e320db43bd85132b6657a4ad8896b2bde351c5b495e5075a56b26a3c77b125e4c745f3883f116621b44378d7922962d0c0ed8d46abdf08fc42f926eabcb10f4a3f95dba3ce4b9aad6c7190cd6576cad68b42abbb16dc39e55db98d6578c37486750cd64154324901715f6146c8e286610eca576c252496b8c3e57a44b555b18c3e568c1d683b11576577455355a3815e02ac3bd828304822accad88abb125e0ed498e8be7116621b4ad155b1815e02b4af284a492d7455c3bd80b50e32578c374867508be242c635883f202e47145f3896b075a0e9c1d88cdf99be2cca4b5c1991f7a1dec38c95e3187219d4ad5896b2b612f9e30f892f17ce20648464be780fe07845f355eda63a11948fc83f52bd70b2403f55b183321c6433595b116664154324864d15d6146c2968529021619843b28a712a6a525c13987ed0e7d25ae7de877b0e32578c61c853d249e12942508be91a3a10144e995c91ebe23744b580c101760024291876504e21cfc3f688e90c7e1954324852d0a52525c02255e9902e1644af3c6bf0b9d579605780ad087a11142538ab707fe0fd471d83f70592058ca2c922d13bd4966206925911dd455e405915725c556ce5578b2d0ef61c64ad995e3807a00ec3b255b38cea1ba47de845f121620fc63580b51872405c8e281ab2b623bdcad580b51872) (ReplayFast.packedGroup 6 0x23bc47582ed225507fe15285132bd2516403f9597252e285201ac433253a008c0ff8295006a4c5e349869102b24c5a01ac77b0f6e4d44152826f14d21b7436f86b10ef609bc3db82a514d232f447788eb05da202c01a876b0a76272494bd297292b1daca12d425002d29a696c8b8d16de291c5638a8b14d21c648ab850303de344460d880d042a43d44cb94c312c14d465a494ed16a237f4abe88ee852b008c3db929d086607fc15282951f6352542c88d930d1e01fc0c980d5142303fc69b49df841a3ec2152c01f26a10a5694e869b11de1dec01187b7086607fc475957d0812202c17683ff2b0e1b7436f803504361dac29d89c900f606240c983790d320f0414a82a52c1a082a4e4c07f0b221a6477c8652806b284401a89df139254a2ac3d2d916de291c5638a8b14d2140c68e81ef1ebe18f2abec80b25b22d245a68a3714f62adc5a88503084a1914764c17b25d507fe28987b704de1decaf4945900fe48b476495970a2657a403f816b28b248b43e1869117b21a4c9538143030e060c978957d088a48cc2028a611b66202c1f383e5107e0c540ff82bd292e26a44ef89c912c155f65388c7f284b21bca4b52f1925e3142764c16b169228dc55b8b510a061c648ab874125c60bac4b08997042a07bcacb89fa88674a74006802308662e74978800d173a3b2459252f1964a2d3c1ab8079044a4bc491694df16c258e46d9958714154bc634d8d1b27c60f044978c512c660de4b1a80e8a25723bc475880b16461b7436f8b1b08122c9c5578a2f14e654a2219c079253a008c3db843324e21a4c3488ef925653b26938922d00460d5c03e800d0f6e089476486930d22057c2cb92f128761884161957d28493b2676494ed2c460b1c7c89629296620fc12984271c213b261128d1b2c520274b044433a53a008cb138433165a2d5c91694df16d258e46d9958714b910ceb13929d004644acb1c922d06ae01e4219892f1d923e443b588b110de1c4c0ed80169d93026c764443388662854b14c219058e0c12895d12b29bf08941ab807900fa0f04497931d2c5258cca6f8379287603a2895c225245a1ba41ab88950ef619d4b1c912b058e3e44a59883f046a242c93794eaac731a4c5ec815f002a4bc4a55512b84de00fc5388a11006a277c4e48043225625aab13d29d00461a6cb138b2d0d360d5ca8688ef125e0ffcb1c859928821daca5e84d303b60062b1cc69b2a1a0d5cb1c81db0e0e58d49fe8a1510da21bc00b563986ae1a6ca86892f11de0ffc3db84d309ae10f414f83bb1216537c2479449107e338429d93fd2c6f1bfc328563583b61c1c97893fcac670f1c0f184d6ac631664548562d9aa203fc32656278cea1dec011826f0f6e4a7416c86e92c5e08941ab8d1b2c5a0c14161876b2c4e0062b17ca5b153e2b6c5d28b7916ae1c6432e85031ab618f446d90f503e207cc93789070bca217c1f581a7202d58b611286e906ae01e433a8d1b060a0b1c16196092c2a1a642cb80152c4f0664b1496272c572d4462f8b62ac5324bc0ed8c50ac4f589438c95e3016a589c2819099202e117c6355625ac4a2d22b13d59f0cba589662f8b5aac2b057c3b5947aac1327ec04d809f007e010c62f82a7078231fa94ec00d00461edc94e87ed1032351cab6d54d1739351e3f68d46aa9b2e946fe8b78a53b0034aa68023253a2c9298cc59123d14a765ce961f2c0e58249ef88ef07fe4c64b0a82d1059e282c0b1869918ba4a742c8819300fd553601187b72ada5532b11c6b114d15886485843d07f94a76a9d929d0029587e2cc876b28de55eab0ec07b27a9586e03f91e72c33064c1bc5617a832356ab0ad28107ea164421e8cc50fcd584e0ad8698ac1b00342cb87e10c425092b05d2810b221fa2940d28100fd55b628980230f6e5834ac08b730cba2e9428195e905920d5c5f2960b17f6284410c8f91296655b441f82532a6e242ab05c2c917ca1a6c31e88d72c15583601187b72c12560438c82c906ae2f94b068bfb142a08647c8820b2c2320fcb07c235278d58361648be50d362cb4b05cd1b14330c1490c820d0432356c50c5609ac0e5602af4c61d2bd1581e20f835705920894182560582b61a4a37ccfe70dea2fa42ea89e90df157f606e8118ab9f1134ae755f9846a0e5237ccbc90c0e070c37c540b858e502aaecc59919493f368de8b1a946b1394459c37f11b910968ab8a61016a56ca1b6c0ad015e1292011c36d001a1ef40118425172e22cc4a0c8e1164d22ce5278a93159e14f444a8ba51166168c40b85910c36144c2e795c90d362e3432c8e0d1a2e242448683df146922ce5d28a4f15262b3c29e889512822d8c4598b8d297e19647068d17121224341ef880b146b203418d95d89283018c5a8890d087a4b9c8f38b26884b008c006836d0f7a28d428995f9084a3f34486843d12822fb447092e701862d3a4a0c43d17ce520a212c5132bf214f444a877b1f9a2504585865916162aac5378a2b0e322424650890d10be10f4a7786af0d662384aec80c305b22c0c03f842525cd25067e685130ef6250266fc5d50ec12506afc853d1282579438c890910be578c66f49418e32242442f8c392bc657944a055f9902a164430d86c50b9d337e486843d19421c6440a889519be1964a77869b11c22c744959374a9df1bdc37a91c512ca279c30385050b62)) (q (ReplayFast.packedGroup 6 0x14ec0c38653225a3be26a3c65525b21b045ec922d1a2714ec32449c982f2361201acd47006a008c3db800d13912b46406873f05d223b24e4d52f1eae36dc4e48ad116e6344c5d04ad19b6e24244868ca1107e214c42f843d15a62a5c5298b75281e2b446888b290d221fb440695f716ca0d6c94b85bb27f9272634d8f57139234345d04f57a83e24224e4c69b12122434650885310be10f45698a9714a62dd4a078dfd101a57dc4e48ad116ca3ec4a2c4ec99eae2c6a6a3c035001a008c3db877b1d922c9c6a38b25164e2cb458f8719194219742818d5b0052455c68890992bc62434406960116353f962f185d91bc536ae6a288d7248d351e6d58b9d1212243441f843d1c3a54ec50585991522351c3f14dab965a1c643db88950ef63f9496c8c39016a578c65095e51b56243465091570e32356c68882eb2bee574c5914fe58e321edc3bd912b016a3284484890d163e578c41f8fe4a51f024c0bc93949fcb10f461c87190cba140c6ad8d1121320bac3f695f7163a0d6c97f892f27fa0fd42698617059e4a3a764c7c3006a003401187b7112a3b247f28a9f15b62e945ce8b792a9a2d5c38c8ca11ab60bac486843d28fe402494e89b717263d744084fe59d9200d400680230f6e4c5c7f28acf1526293c5b98b510cba01c4484890d087a0c6ca758459253a52fc5c6914711dd4c5e3db8a4b15962a3c5b88b4f121a018c21e9483253a2e2c7ae95d2a53b44ac94b4fe59d9200d401187b70ef61c647f28ca1253a4b6461c80b52bc6532c98b535180e24f4a98bc90d22ae1c64688880d2bee574cb01529d9fca3b2401a80230f6e1dec895931700fe05ac6508909121a217c21e92970e3219742818d5b0052455c68890992bc6203478c929ca62f0b646508909121a217c21e8fb1253a018c53f8abb1476455cb00529d946e29ec55b95f7168d3ec61ab8fb09fcb1c64764803500461edc3bd8b491fca44ac031890d16b610f494bc35b078224bc98e84cea2571874ae44fe5957e2a0c51f955d16de317cae195d29f630f04213892f099d3b2601a802312d62424486883f087a5874aed4dabaaba53bc5b7496b9032581a22fc6dd0dbe32f49e98d1d1b56242a0ffcd491b76309c18b85e11ed214740d68969134a26d44ce8d2903f2092c22a83110ff60b7439f4035806a00346db80230f6e1dec33a81ff14962b2c5478b9727d62dc45cc8b9d1a9236ec61383170bc214740d68f69202e26944da86b11a2e23bc3ff87fd2b2a1604adb41ff806a00346db80230f6e1dec0ff87ed262e55320ffc00d006a36dc01187b70ef619d44b581ff08be296c54f8adb174a2eac5bc8b572a9a35246dd8c271ab6140c69c865d0ff63ec2534c65d16b5117e6db8ec91b6e570c22f92d926a229a436e86df197a4b4468b8ca915a62a5c5d0880d2a51117e6db826f0dd23f949088d411a1a0ba422f4fe58dd236dc5ba8d5b1a220834175941483ff00d40068db700461edc13788950ef607fc52d8a9f15b62e945d58b792a9a35246dd8c271ab6140c69c865d0ff64a5a0ffc1ff1d933f9459441ffab860f4c0ff92d914d24b443588d1719522b4c54b8ba116ea23bc21285031d92552a534cb8d171e291c56389c683ff1ba41e9867503fe1aec5348fe58fee42a46888abf138e2dca534d5c328b22fec5698a5316ea356c68882eb12ba265410a81ef0da229120ffcd0d11de2dd41ff8d5b041a07fa4b5cdb7112a0b641ab896b14d2296c54f8adb174a2eac5bc8b571ab619742818d391a9236ec6138fb1862e07c42f090b522564022534c6751f624a747f28b8d171e2b1c534529d85b20894a0a86b125393ec633a86e91f621ba416c8675044a50566db826f253a117e22f9317a152344455f8b73138e2dd222fc6bb2b861fdc4748ad314a62e845ba8b531a3a257422f80b51836268c4ca9087042a0da41f1529d9a1a346ca3b8b75281e0f04281901e92d70b646db896b0dd24b6493888bb1fca296c54f8adb174a2eac5bc8d491b76309c69c8c1b0a064a5e18b81f1216a3da4895cfc129853f9635889c891772fec03e841f044a0c1416282c1117525ae33a896b153e2b6c5d28bab1a9236eca7d8c2692d719d44b58fb1964e2ca45578a6988be309a4e4cd0d165125ae1e9807d04de19d420f8225060a0b1416081ff0d362fec45dc6930d2205848ca8433813e16720ffcd0d11d623bc5698a9714a62e845ba940f1016140c32280d702f60de4975839f12d500d600680350fda22e445d881918e607fc5ce8433282907fe01a881718e6206445d88b90fda4a7400680230f6e09bc3bd8519086607fc475955d0d6237f45c64433a8b21c4c0c18692806b003401a8b25006a4a7421982a5001a272434986910b2201fc0aa8159292a282a4e4c023001a1edc5ce82a514d24f7c9f183c111de0ffc7d887b7054a282c10d876b06f214ec0c989c894d3144caf4945900fe4a5cacb8a0a806b10cc289929d00461edc137877b006a07fe5bc8ba50e32356c32e954d05d6140c5ab8adb153e296c3e188950cea07fc5c986dd0dbe0a5478194c31e9d0a5646d862d21ea07c40f9926f120e217c1f583e312be05c47f241ff96f22e9438c8d5b05d62b6c52d87c3112a19d437495e92c5e01fc2db816b1e9d00d694e8433054a008c3db826f0ef600d40ff82950d364c5c3588a68852b) (ReplayFast.packedGroup 6 0xfa40068b9f0ef624bc35f9459263a0d6498c87b72c662dec02a850314324fba98cc3e9125e008c006877b0f7a187c61081e303b61c0c02985130ad6146c74b8ec4a25f205c98c4cad80462cbc1f4841707a6008c5d98491001a2e7c5d3871914be2b7c3bd8cad29de3b4c5d695c30e7e34346a082e90d7644da656c02307d2105c5d9800d225e2e549388caca0a72dec8298d5a995b008c34d800d173e1dec6868bad174e1c64ae183e909224db43db8b7b1bfa2034656913ca6db0fa400680230ef62e9c5cf8b171f7a1a6c6868bad0e32570c2488cad11dd4c7e11782072c1532b61e98a5f15be44dc0b58c732c3e05ac03f85bf263232b2897c69b17664e64a3d4fef89fa18cc46e836b06d224ea6cccd1d17d225944f481c315290fa61f4802314cf238459746f990aa1d842f086f88acb0b1410f931e87d3008c0068b9f0aca0fa45d983ff1a822eb46cc8a670fda0c0c47895812b05299e5d983ff1a822eb49168bfb14ce44bca4a4d999b322eca656ccad14cd15967f783e9801a008c5cf8bb316d62d64919880d10163b4c2028c5f174e1c6452f8adf0cea493c3588d1d12ba2e544c089950aca1ef45bd826f1ab60854003836903e60f8c1f48443029d15965b587b7162e2a142b28b449fdf00340118fef29de0034011936d17663b4c476817f16d6102c5d3936d17660f4c5cf871914be2b7c3bd86750d7234744d189dd29f22eb45cf8719162e4efca7a54f997663b4c5cf87b71a222deaa7acbb30d722eb47698b9f0e324fbc27e863318521cfc0fa82bb0fa61f5c42a8580a9df2fec9168a6705a238ec1fd81b702b631cca4a4fef97662dac34d936d18be3fbc5ac536da8f62eca7f7cfef0b9a20646398189165e4a043ef86989fdf4e64b0f8fef292a4db453385971959532e16483fa9fdf05841fb83fb03720b4453380d50d32064c7f7536da92a4db453382cf24314e66361945918e64e64164886d10de4db40b083faa8f73b4c47553998592587c7c8921914cd4dd618e88d0a53b0c9c1fb51b388324bfca2c8e7e9eaf3a5c3244a19a8b20d6c3618c732c524a749788115288258d402149738d2220542c8937485c34bfc23384d283ff006c07441158782089415340db921200d64708e68804725cc01a80230f6e00343bd80db022a07fc5cc93eb172e2a3c56586751a9236ec6d38c27297608d418b851b0bc210f40d694830c924e5cab8901683ff1dec1e98b9916e24fac5cb8acb1b6e19d46a48dbb1b4e309c18b85e10a3a3da44d289b50d2234a42ba831105c21f4208ac035128225cc3bd800d00461edc6db826f022a286433a88532bc6369c0ff8dc98cba351a50cc9731eba00d208ac973022a1dec01187b716ea214c5a48d49184e2f5411a843d29f233dc59a4115806a250401a8973236600d43bd800d00461edc4b980db1b6e1edc137877b0cea045450c8dc89a8f140c84c4a19925258145f786931206058420e92fd052b1874389870d0cda079208aca3f15062dd442981150d2215d43e887fb1431045655f8a83125258145f78903083a3e245ad40db9b6e09bc33a869b17b61b0416c8f57022a2e5c9f58b992a42242c6308761087a520c11a851b01b6192208ad2d911ce09bc44a86751282578c14a94cb1b4e24346508b75171e2d4c08a9008852b4b6461c95e31432578c2818d5b213218f46a395e318722e3c5a986dd0dbe0a527abcdb707a63d5c5658b9727d62dc45cc8b8b121631843b08da70dba0c5c28e8f69262f26944da83111a513d5e4a08f572367369c7aec8e116513d5e61c95e31432372696c95e30a0642644708b291a8f214c0ff4a19a5b22afc5ba8b6f184e36ec6a486dd0dbe34e418b894d12ca34744ed852309ca13f4a6149b7a5fa240a4b9cd47006a205401187b7001a25cca7a8b4f00c624245b0883f12560d6c7ab8903283626dc3484973902a1edc3bd91b312e64e645a8806312122d8c41f892b06b6240ca0d87e3136f16ec5f649738ef61edc38c8dc92366242441f8a19245a20543e186930d2216442cb88e12922188496c890d087a242442f883f1942532c38c95e31872239c44a8f5d00c636948048973136e2c8ca94931716b53d7696c8b49257234446ad835105d6506c7ae4a198e3228628d9c8150d362f6c36092d923662e3437a8909121a17d441f94452be946ce38c8c392bc6286436092d929962f6c16c869b0f86239c44a8909121a328441f885f1eae53e47ae806320122d7c08ac973136e04527aed4cb169a2d1c7ae8fe723653d5e3608bdb0d8a20547ab4d47801a00d40118d47282900461dd8e671d760042a0ac8e116493d5ea22876b0c41351e3db877b1a8d372640a87b70d8224a489589030ed62864349818700fe0bd452c88b110de1c4c0d7947a9a8f250438c8d472bc630e433a8f57225a5054485876124de06b418b85e129de140c6ad8d11213207c41758bc91f823722a0ac8e1225a1c64af18c390f86239c44a85e510be2c8c36f85031ab6344484c82eb12be25345e48f65282954a661c87191ab634441758f65022953be5639016a82b25dc50281158e32140c688863d0c8a204431680670bfa35c42a6811501bd4f4e4a689db09c94c5e59a8bed07764522896c8e1163d3ec63a085b51021286640a961f255a108c1ab82c914313d5e40a86c112522f64481922d0d26))) (q (q (ReplayFast.packedGroup 6 0x1a64a238f8982c6027a718c865165238c41fa4e119ca2008c59540a98ef61c6442485130151287642488919c2252645a3434b904628741a592cd0fd217bc4484be797b6208c362946717cd0a7e01181e50d822f6c41182d90d8e394400687bb0ef629f4146829f05fe4b343f4883f0bde1a3c44883fb060e4ffc1ca8a2f28a238448348a7b16a22d345a38b310896390495e8c9d2b71394647081e49b2f1fb46cb4d9baa8a3fda4f7c671078a039c0ef8e8a88bf1864aef41e583ca00340118b9f17622ecc22f91391729271e06b933a8c9710f4728445f801a008c0f28bb3173e2e9c5d888890e321dec6cd88011546297c56f845f0922570c47688eb05d21aec89b8fef1a39117e00680230f7207945cf8bb3176220044998d9d0c95079600689ef173a008c5cd8b971092271c5c581e50f721eec3bd890912161b7c21e8fcf173621245ce890917162a3c5658a4b12624f7c68b88ef1012201c1ff845f29c63e245a74fcf971644844248a8f1596292c248866f1e864f7c59d8d170cb223bc91f8e4117aa201c975817b1fa62f227c4ce3507ed2f065c9866715f527be00680230f761ee40f289c713de2cac596853f164d27be4f78bc09eaf35f45d24bc1978235f4a774bc1975e2e442488ba31536295c56b95fa93df14f43bd89ef1eae2f045d28b8d10021b7436f8d890dd61ad435b88a7114223b418782e51e952f061e0853d04de1dec424853f14b62a7c56d8b9315f61b7436f8f8114f2386411a8bc116861c6472082491f9e25a403289d5298e13f42914f5795ae295c54d8baf17462e4457c87190dba1b7c333915715a202d44b289e71a3a181c35b910093df124402889ef29dd35a629f8b9093df19bc29e89ef0a2629e492d8d6893df1dec5d18b91016a2e8c38c8baf1536295c56b81110ef6455c56895aa938f271c00680230f761ee40f28b971736212448489ef16492aa63308af293df0f043358b9717362124248890b087a27bc55494bb0c923aec29685291cce5662554c3c1082e44ac1fb953b27320de24f7c90b035a10f41e0866b151e2b2c374867503c6014482a813f167652ec081923f082e0fdc80b89ef0ba249824e3c1e5004600343dc87bb138e2e8c5d2880115522c9c5d28ba3078223ac484906f121a1a6c21e8691086a3e22554cba5174620045278a93159e1dec47588ed15523d5c5934aa982fe228c450890b05ca20c42d78aa89eaf0f045d28ba3100223b41ff88eb0d361dec917866b15262b3c37486750e9221445ec90170d2606640d581a119ae27bc57a93f91eae2cf29fcc6610752456c08c88d9272318ec39e49ef869e078c0288141099a119ca0b425184a24e424e3c023138e2ebc00687b923fa29e235ec06b13de1af28fec51b1c71410648588dd062e07ec8fe4cdb94fa0a9a4e3c1e5004600343dc87bb138e144c484949f121a20fc21e8f892bb20eec66d94b69f1320fc33595d919b652dc3248ebb1cce011266dce1d2a76547a4e3c0230a7e295c56b86e903ca00343dc87bb0ef619d44e391571752144c05a95ad11ca14fc38c883f10ba241c54d8ad70dd219d433595d9202e06640d591c51f12336c57c83a91eae2d0266dc66b0782078c028932319b605045a080ff019e086c8208b5527f24a4c62e823529b1410660a859720813e260d58a5715ae14f41378f8915f21984a9a811915a2013c06e904a9f1319ac1e081e300a24c8c66d81411682033c790838b04362d5411a8c3985a2082a212c6b511d507960f28023001a1eec61c8b25001a008c3dd87b903ca53bc137877b084a2da428991bf175e21249e38b9315b62a7c38c853d1212310c89086df1f1210f4225844d01262eaca9d899f2bb2547c0f7824a987330e4a77cba3172e2e94a3dd4bf1b1130e63bd8c3914962b2c5478b9b173a2e2c5b093df109223ac924890b1212201c22695b298731dec2128baf16d2386411a8baf1092242c21e844b16860edc1ca44258a7e2b5c52b8a9b16ce2e442128ca118721c64484890d1f32212442f8ad7175e2b44afb41e583ca2c9c0f2800d164a07943bd802328f5537e2ab8648a8f71c6437486752bc64a345d78adb109229e470c890b29f624220f2c023126600343dc81e517462e5c5d28d890d36192e335870d0aae38e20f2c023126600343dc81e528f62e745b0864b169d51ee0f28023126600343dc91bf0a7e2d545b3864b98be1a6c32551bf975e2da4a888b568c9719acac5870d0aae192c8df8692a7d32ba45758c5f15f507960118933001a1ee43dd866b225619248b285570a52156c386871503621b0c0f290412c594e660ad80e8a257089410d94590da22feca8f50538d7e18643864cad883a119ca6483f687d318b406f40238046299c1f44a199256240c26b81dd17dd0fa60118cad16b22ecc1f4800d173e2e9c38c8a19172a196435888ef20a62cba50cc023165e008c0068b9f07d228649cc8ba70e322e7c3db8b7b0a061dec68893ef0fda44aca6f931d00fe07849785399925e56ec3de536d9a86347250cc023165e1a6c0118cad16b22ecc1f4800d173e2e9c38c8a19172a1964477905387fe4db43db83c120a54db65ca877b197a2e7c5d387192b86297c56f84071a3a2744475865915461ef458b853d2baa4fa427e8d43263308ec8288c8f0bc6148a6a1cf5f1a8624ea50cc023195a) (ReplayFast.packedGroup 6 0x22ee202923307c61fb480840b7801a02dc49288ba816f003405b88bb9fa63c2a37cc7fb150102de006891d115e248c37c80b711763fbc8db8bfd1236156c23e92610a5a4b2c00d8bfb24e253f245dc00d0df222bc45c88c5016e1ef45228fef11764102824c76507022372820cbfd12361a4c348847d07e615ec2c492809fdf003448e88e49f2355845d54a458f7a09bc006891d115e248c37c80b71b6e1dec34d92d924e23e44522891b236e10f47f78a4b15962a3c5cb8b71173a2d8459d88ef249e0e948d188eb05da1ff468e904111b63d7c1238384a083237431e836526d53fbe6868a5b153e2da45bc956d1686306c28187fb074a18f446d91ab21e9291696c8b9917562b4c54b8a5316ca2dd486995c3249e140c4778d1d12ba18f432283ff1ebe25d45fe862d03de037c8db92c129fa270c52281111b1e4e327c8cb251652343459646f99f22003437c8fd39226156c95191c110f251927c8c00d0df23c2e48992a3238221e4718857a922b120448a4eff96c248cc5a74e31837206dc70886988df302dc006891d12463bbc5d5877b173a34e45c9865916ae2da45d28adb153e296c37c8e311b6e22543498691238238440db80ef1df2034ca0b8a2902d63bfc29e87b720362c540828481071e0eb49df8f0b15f6452c1bc81cb0ba2083408c8d990c761d0277fcb9d0ef61ef45bc8d93183619241068673078a0de2777d47729da4f7cab087f724664b445af4be7961a2d845428b3a8df302dc006891d0d36248ca3b8bab0ef62e7469c8b930cb22da45d28adb153e296c7188db7112a470421e8be70a7a1edc2ad901b162a03bc08283ad2b9a4efc57d86f9039657f46cc4be7972619645ab8b9d174a2a7c52d877b0f7a2f9cab6826f0a06306c3fd86450c7a083406b88db21ea07c415c876507c6146c1ff86530c920de409886729ca354d402483449c63003403b91c09c23156c9594d8da8ee2cb26bdc1e10e25344e1e384d494e311f470e809c94bb528458d4a11a99a059205bc00d016e27ee48e919e816f2394006886b016e22e4489493796f25574b1242a18dee559a05bc937001a21ac05b82a1124a4c94a4a89fb0f6e0d6c4688a1100f62f643104a119af628424fdc00d054227ec6bd807910d61f9495b8a5c93f70a8428980b70f7a42cc006892510d657c4a0e42a193f601e4006886b0fca0a84152807b016e29c4a4a94910d2529c6a66869294bb246c00649fb854202dc49b800d13f62846a9388e110d63e4411283570fc652b42cc8a1114ba588cb0449fb801a21ac28980b70f7a42cc03f8f91054224dc47087e3295a16644fd8a11ac2a1a4a4fdca5d13f629c4b118c5e854302dc006886b054201ec03c92810fc60b445fd954085430034435952705924f4205bc937001a238443580b724e224946ae87e512324adc23a9494816f24dc938800d016e1ef4150867314220a943b58d1297cf58945bc4a1197ce01ec0c4819525ce45bc23f876b0af50a8693883c514220a945f38193032a063c1bc821b054204dc50ac0ff008128461e2927117ce01ec0c48193032a063c973961b22de11fc1508141026e1dac3238a111ddd02de49b9271001a21ac3db8a151c2236340c981950ed61f9405b8379079e47049fd92b69c231edc938800d263e363403d8189032a586c64483ce9b1b49c4a93800c942b1edc49b9271001a21ac50a87e52a4e02dc0c9819506f247041dc93ff24ea156a5f3d2712a4d2856006886b0fca1f8c16885990cde354407f855a926f4684006445f9326085214fc84d24de0c2c45141e5909a225c8248bc880473bfc2c0400d801a3944597400d80460034a0a81e4815327644d840239ca22c9c3bd802303ca394470880a9053e117c00680230f761ee40f28e5101521fb41378a5102d61c643bd8b2b1fbe2abc517893716461cfc4518f811c320b8c7a89358926f28bc557853d0ef61ba438c873f25c6228c4508a790a0a0b8c2ea9060853f1fb433a869b17b61b044118b270e922cac5578b2316520bd468a8d391fee228c53c949f184e44848a08831136a3da2054ce51004602a414f845f8e922cac6cd8b28853f008c054800d1b6e39440f287b90a7a1eec36286c1164e1d24137845f16562abc5398a79053e386222fc74925fa38c459540a981523944593429f942a2422054c0a91c22079400680230f721eec14f845f0b22363222fc51308be5764a588bed17b21a4c2ad8e351b1e49849ff94d088bf24b422f866b12064bf467a429f801a008c3dc85132bb207940548e11053e24dc4818d8d0b2252c497e86930ab6034c514429f8a26576422f866b29621a4cade94df0e1d02a60f28bdb0d821b142898e51001a008c3dc87bb0ef657640548bed1656212414f89091c3221248348a790e32578c29e826f142b17845918b1b0dbe419c5ea93d320810a7e1aa9629053e28521a5c65915e10bd6591866715c90a7e164921881533844728800d00461ee414f8b2b0152159c70c8235004607945f3800d0f72144caec86c717b61eec827834b29ad02a6011800d0f7202a42af86488153003401187bb0f72144caec8e5103ca1b0459588492c1e1b1c5ed86c51fa60bd4a5980a89fa7144caec86c10d8e2f6c362834b2c5202a27e7c325041209b2708ce51164e384400680230f7219bc8bc40a994f202a428d92510c4a)) (q (ReplayFast.packedGroup 6 0x3c3c80151479e1e451a996d4172659430605890c0a00f19a480350c3815e430a656c34f1959017e470805e9d6742a4759429f8efa0a7a6bfca371afd46ce49791b2868f02bc1a350f5805243d2a6bc5372af15346233955ea82706d4a0954458f3a352a5f5c2d117d5475e3bf80b48f1f1e3c8eb42458e4a0912a20c7832bdd1f563ea8ef4a77f1c849df532387724c8a7f1c7931fc533d64968cf492e724ac4b94a71910629c208ac35502294e663aa9398a55f20b4a225063a88248b2827c66f20c53b6e1318eda9dab0f4c76a4f3b924a413a2d3c5a71e75450605292ae9483169c8a044ed89da29027aac3031ea942de1e390b6a99b1bc425254c785c60bac69586f1114d52f605680af094d52e60e186f6848b213412287628e8721343a18762a96f212c5e4485790ae092463054b190261daaa57cdb711b952b646a8e9f0c4152664c0814ea8f7036449d5467841a0de2a13d4bd14361fa27fdd037123535a61b18b331ff62b9a074cb9317162e346b48b9481a303440c280e8a83b030c5a85419964a1fbc59453fb865609b29fccbaf10922eca9fbcb9b10922e7a9f8c0a3295d4f4e2e6883ca77b52ec5cf53998e9221045d6538d8bce4db62dd8622a6d7140c5bd533b96b254745aa532f840a010a98fd31f0c994c9600e810ea63f19246c98556a59339a459752c596ea214c5bd52bda7d62e7a93ac3631df9470648989172296478a880c6912382155e34892c50d3101de49089168043008446f8076843317bc2ce4077816e086403b87470f7249d42ab86930d2217bc8805275816e086403b883f0f76155c34885ef23c6223499c86910aea2ca45958ff71649155e2ab8076a203156c77c80d300f64b2c294859c80ef0034010891b11c201da86bcb65074a2cfa81bc0a3284d3cf6240891a8433008405b821911be1eea508c18700fd086601088df001a28444418881004223842ab8693245a1a442c887db0fc23cf4230821911ee245a10cc15502be01fc10c809a8aaf008400680b70f7223d42ab49a7893e1284184819b134d2846010800d1226246c47a88f3206e1a4c9168bd908c21f942c894b9292e2842751c5b32bb909ae5928719164d008601088e304d62cb2708c2b926d909ae00680b71c2209ac01088e321ba2c6c8a591e3215e4f94a7847bf8fe23b423a3c0a3014222322bdc66d021d09ae70880210a2602dc006857b0f7e1d1c3a59101110609aa718c927224d1d1e440859714165164348457b801a440444180210e8e3a8c3da8e110af638c448b90d71b261a6434881b523831c0432650d78ca655dc86b4ea391023a8a708c02111c6384405b93dc9aa7034c6a98699235716fc349514b8be24b22708d1010042144c0068881110638443da874b04d757642ad9261036a042408680410d3209ac3f0820a92b349c44ac4e11a202003444188810042452c2bd92710d221a4c0da8e10a29700342bd8e3112b214ecaa3950e92b316649168959054944ae392893aa203003401088e321bb219448d50b391c6515a768c7211da135fe55b91369417165c5484567a65e246a2abc557122d008601080b70f72003448b89130aaf0cbc718855b181a4b2493040218aae2e945ce8719001a00844938b6916ae02dc2b387b9174a1dec33586490c9a146c0778761107e246c21e8e31229612045a183631afd155e0068021124e02dc5058557280a36dc505906fa0de5634a834a0b97462e5c5b193a316a1155e0068021124e159c05b87b90aae220c41f877b27e219acaec855b0c92282c086851b1922366e5258acb17362d3c5b081731675155e0068021124e159c2ab891a98ff06cc0dc813e94174ae463f8a0b2465155e05b87b9001a19ac718855b0c9249842ab84811b361a6c054c0a927c5366e349870f1df2077c6c740a991d623bc9348801080a2d9a010c0b70f7609bc3bd8675127212448598db7280a00845d78ba5173a2d5c5d58841053e4f6469c87d10fa6228445185d322820ad40548342804302dc8598567004220fca0288eb0d3654549ef8d9b1f2142ce05b89390ace1ee43dd800d0ef642cc41f888321ba2e945ce914b0e321d8428991ab0a36576496393ab0b22026c36a8193032a45e459650dd816e1ee42b3800d2166220c49c87bb2256440491690dd23571a4c0da855aa33f05ec31f50dd802a005c505962311d5282e00a801721ba282a880c69b11de0ffc441883f0ef6156c9f895d924c204240da809b0d3216443f086d5032623ac8808b2522f30f0410d8378a20320049378b2b046a4fda859c0b71272159c00691012166246a895cba328f62e5a5fac59117e9440605b856700431eec006877b0042246a10cc21904160a4cb1450f9836e246a859c47308ea452a66bc3550999008649c847308ea12dc2598019002a335c04a8017141600fc010871928324ef22b3c0b70f7241842b3506f91da38043e8884116aa48cc5b350618a5a38e22b3c0b712724184a0280a501461ee43dd800d0ab614b496386490bde19bc2b3891b096e4cbc25992cb1b1e006c349826d0d360a9c475820d27c1418605b800d1102165c8308aa10b9a1a42830c597001a22043f1504f90f243e2820c01528793fbe23f953b01353f4ea5f962a816f003405b91c09e1716fc34c4a4591c62cb205bc00d016e238c03b4565883e1592462cc730ed5) (q (ReplayFast.packedGroup 6 0x42acaae8f9121662eaaaaed205148942ae3c28db7280a1d84450851b0c064b2c855955d2885301e47b965714e22e445c78c072dce238c59156e98d72256ab73cb932b4e2e2a5edc47d11ee595c538891b10f25b8247bc47d122e23dc5ed56e58a524b2ab71d2d116c15b865c68ba3174a48145d056dfa5a22e6ab44d68917495ac61b194aeaae321e460147f38fe655c25edd1872d622f6a1f0c401093e0b6c1f056dd86da3ecc5f48401093d531ea6388050e7d5b6e2008be8adb30074b6b8778ab2f4b3447c9596adaf13bc93956d596865b4eab18c5eada30e946374439899e135497f931d0606063421c56cf965a2c8cb66c6b12a195a26a5f9688ad975a1c5b98ef18f2e2e5a19dcef116c10bbe6e0833b1a560bbab64c3a506c610fc8d188dd070a46140168f5121e959a63d79668ad235a445b9879d17455b1e05080a52c763912b62c8bf063a1f92b61c11d154d182e30584d2ad83249448952e584b64b92b3bd6770d315afe3d580b6ad7b120412e839cad771e6458956b9962a200458956b7973a32445d2559d81465672b3cd67912354e4e24093928b4b169457256b59c6a1332b59cbab175e3b445d256778bda13bc93b50f9a80a23acb3b47478e8e43e2756c3c71d595ac623e9552a30f1b448c356af85e21332b56c1c11dd95aae2d985ad0de95aa65d5871b17395a9e29584f0ad4b2cac3c88b24ad471eecb50c0530ad95a7e5948b2b2d3b398c5965491a45a1a44349859102aa31cca48569b9b122dc2b4cc91b122611d449c5697a45a1a4c29d8e90ad072e8c5a8968316795a564b28faaad270ee41cb56918f0a1e2c5bb568f976a50144758ba517262de45d58baf0c063002ad2c51b0a825692b46c93923813a1e1aa8e86ad170d5c11282b09ac317d46b05689974234345cb56878efe1e2c5b844bd897a42fab42c7f714b95a0e5278acf16c605cc5d25195814a14e4b33936723295a063ce8b70acff2ebc3c88b9c85130d542668289060959f65d78b151aca2da2b3dc8871fd259e6489847312713bfea029677282238046078efeacef2ebc5d58ff7173959d658683a7167558a6b148018ace72c8c5958d4b163d374e0eb8dd2ace31e5c3cc8b06acdf09649d0566d96e22e2c78f8b0cacd7155c2ce927700f63be2b34c2590ee9599e4428ffaa32b49cc8ca963d086559960e58ae8acc73b44593558390022cea1b0c3611d9a560a875d037090a025c875514f90fe453ab30d61509de5872b2fc59924e5597643f87eaacb72d546378b40acb3058423f9650acaf11f47f456558a6a1dc2b29cbdb1d5d5946050957899f333e400b564f85e20b52b26cb6908962d0aabcd57907f9592e191831f0ee559265d88bad173e34845bd5647864a0ca43b95281843e4a02b22c2c910321f92b12d2112c49590e5bb884316e959067cb8b9e9b43058c6d08bfaac7f1dbc467563d8bde17b46ac4f0b858a0fea6d0cf0b1b4158eeb0e8097181a1dcab1cc32f111d58d64218ff6ac5f010c0228776ac3f2e3c5d4961f173158a629a8bceac4f006400b943eac4b3e6c5ba5623814a028c8ca8690ac3f195c5ba561d8eee3b343b856158bde17b43b856138ee617c43bb560d8bd21c52b05c16103724f9a962d2c516e54ede9db8c730fcd58265d38b7b2c0f2ec46ee8b9eabeb57ec57d54a3abea528aaaac7210fa5528ea518b62aa7f3b94a9f844b2aa958161ae82f105f60fd2368cbfb05960b04368809cac072d3c5a88b5916aa14fc5ab560185923b743f455fb95ea2be429f8af2aa3b54745b155f7a38a1282afac749189152965a294a51679551eaa381612a7654cc04d55478142028caa355f1976220045cf528d964e2cbc596928d164957be03d8079107957965298a9715a6259aaefca4b151e2b2c4b348398b9a20e2855cb9d175e42ac5bc55dd86a2095c1574fd39fa62e92150c6b127d2072c1504781974a2e7438c8780a53b4a741fd55db91aa232c191835cabab1fdc59455d3821a4982ae6c8ef11da3e443fb93de8f031e0460d55c986a20abaadec6490c9a364cac554e7870e3c84a7355b997162e445b78d21171d0d8604a8360a4ef1a6493b8692ab4b5694329520788ee481aad6c3a115fd56aea0c8b2aab332cec59f87ef168156561138752ab17363c34c423385fe08caac1c323055d33260828cc8a8bb172c28c4eb59d6a575a9e8c78928b944be168958327a221b400b816107f644bc8f3558781c603ec06a558390de0b3c9e84fef94e2005ca038feeaafb01ec03c8838a3171e1c8c54d35812a498469a90f6aaf3432416a55718c063ecc452556d88fe245a7bfc8071efd5536aa686faaabf070c37d554d921e125c452554b8672228a8b7c47f1fdd29c6538816322dd3fbe0b0953301423fbcaa3c5992af529c644182cf14e216643f55545a38e165c44086910d3249c49e983f30fcd550693893d2aa5f146c2b4552981923c22a93c90d121210f441f8e1caa43165cb0988c4a94b52945a1551f98e64ff2a8ed4a316c1544615882ad063e09b2a87c1a31c2553ee4b880dea7b748cc9ed54f991a637fe6ff88cca3cb11cc8f254f590264ffaa78c5c70c49538e1aa8227216d537e287807e9d3319c430f8e989933186c64c51d9849e476202fc92d00bd47fe33491fea7331e8c6e253218c524c828fcc8952731400e21091f89e1f) (ReplayFast.packedGroup 6 0x1cfa31bc2bb0fad12f648984bd013e09543bc85ed0aab23d434844bdac465134b14422984525aec5cd42298f3e42120a2d18d17361e5c5bb412f97a22e2a04ec01d2dc9008e25e82290baa0274097888300463cf479d891b29ea244c0a2843d1fa6155432c8b3904322d7a2eac659169908a604e812f1106246ca7a84bd004602744418f3d025e3cec48d843d122605147e980210642028405282290aaa4f6c3f69495286e233c2ea900119c603bc06980ff0d264c4c34d956718be35a41c38b328aab220c48d8913028a00848318321065610f479d8f3d014a2d0c5ce8b6920360d8c38c877f074a0e1c07786530c9a14ec2ae85550556365c995422991063cec48d8913028a00845ab94ed168e342c5a6832101420294a4a9437119e175480085f519c61bf407f966484330d8c1144145ad8e22e49ff412f813a220c0119678813b12f4011809d1e7621e479e891b087a04bc10c80a52c3e3f4c010832106560c1c31b814517ce5b4c5994be7813a12f4097802110f2008c48d83211e760294b0f8f3d087a0c1c7e98637065608640a2836304522d7c35888e32a1908a62028fa8828b008405080a516862da480d8363074a0e1c07786530c9a051429d855d0cde0abc1558229079518de5a68a3714f62adc5ab94ed16a62d1c598924f11d61c841d291a30fda1ff43ff88cf1296258468e85f512fe26a437e86f50386072c4b280f710aa1774adb838a8433029410c8db71fa602847778adb14b62eac5a18b9d16d20d8c1d2877f11ba37e41c380ef0ca6193428d81450a7619bc3b08afb10aa03cc97442199dde2d5a097c4bd0046027443c891b065610f479e8f3b014a587c05096d92cd649dc32981430a3614c4954812f1dde24dc3cb8b9c825f04bc7778937153e2d0c5ce8b692d52140c1b183a507c2356c46e85491bf207c413990f4825f2d345ab8b5325a22d3a04ec0a5097a008c050967b2cf20084b4691e31d9a04bc9cb921b24e6364410c80a52cd65af404e4219a4b65b5c32486730ada3654029412f897a008cb3d9679064602940508ecd107e5a34010812f175e2ea45d18b41180e1c845958c45205a2c4a097c4bd004659ec31b968d092259e4052883f2c3e0c1cb70878520d22f9c09780bb1aa6194c28d93010ece1d846548fab00761c8c895412f99ca008c05284bd2cf60284b3c8ecd064620fcb70878523c649cc6c8812f24ee31a410c412fa4e615d4b468021003e5b5cb7286530c9219cca70812d025e04c43f684cd055e1d4c4718efa99cb0c1c01184bd2cf220fcb3d968d092218dc05280a12dc21e145f38db721561d846a98c4697cf41a45238b9316722e3c1278e631a064d0c9f984092dd118de5a68b5729ca2d4a011c4bd2ae2008c441891317ce18dc2ea4be781420294397c8f3292d18de441891b12260c9cacb93fe8bab0284b2f809c86c323cc3f24181963e195c5924023897a02840528e1100463cf42408ecd243649cc9288d9103022ea45d1872111be2e8c79e883f09022ed43b0851b0ca6192408283611655060605280a1097a008c2408f3d1d9a486c9398d9124a238440c08ba10f0a237c5d08f3d107e12046db87610a36194c324810516520d8633993392d45060605280a1097a008c2408f3d1d9a486c9398d9124a215d441f837b2c3e3844010830703021c843c287630ec241a428d86530c9259ac08284d90ce614f42b6805304de4ce458d8ed10fb21fd415c824b1336267c4eb85230baa17845918a2f1eca1bd20c0cff711be2e5a011c0a5097a38448e08921060e02840118a9b14ae2e445d18b5516ce2ea45a094c50e420d8c1d2945b11ba596c1c3824701de3d7c329864d1356051493b853b028619bc1f08af9068a1cba011cf5d097a384401188df1769008e46f8022828b0074b6b4023a38224840528021060e028433a8db72d020d8448d843d06560c8401188411b0e146c67286530c9215d46a9810f1fee04bc09882af17cd008e5278acf15262e345b18b3d172e008c1b183a5234632c46988d39108a23741c2918503e213f431b86331ebe250c68e81450392100c0c04361a382248405296811b6e00840508675107e51e40118d870a36339432986490aea354c0878ff7025e04c41b08be68047293c5498b8d16c62cf45cb8363074a468c6588d8b1a6234e47fb838503e217ec27e8022a8f3545c6c3851b19ca15d47688ff728f25662b40c0a1014a2d445ed8d870a36194c6a992caacdb2d3459c843f16bd587e32a92d90c921934294966aa65b361c788cde9070d384625e80a1014a3fa4443910f087a120419596d92cd649dc329864d0286146c29886550ce6237c7888b9b15ae2a6c52b8b5516ce2ea45a08b770e36356c1b183a50f2e237469c83e507d618ac8c284031c213c46adc961f1e2246363c896809e23569c5ed81432dce3c44b6486031a4259b42a5918d008e2c341e2932cad932cd45b883630e361fbc6588d3907ca100c55f8d3109fa5b22b36cbdb2b4e050c3018d210a962cec0238363265a0fac1e287c92cd95b9e58f8d211649569e5ad8d2116c12f6e5a48d21169d12f623e84bd11ef21e448d44bd91ee11f405080a51236245c7668329127212f423e8a7111ee246c41f8bdb175e55765d48c072167238c5954c07ab4e2e6a5edcc0711ee11f45388bdb1236028441f953b2cae))))) (q (q (q (ReplayFast.packedGroup 6 0x28c01184bd2296470466a891a897b088403b80a3097a157429686532596363c5fd869911ea17bc489455d8ce656f225ec077097a13263379164897b01dc60288e1180d118648b85ef0aa9088603b90b10a722214329939b00ee14e43298c871242028c01196670442043c47a8bfa844314e43248653110a301405180ff0cde12f43e0877080ef008c00a888d00ee45bc23080210442120c086891723023254329864d11ca256449b8551072e0e741dd84c904ce06ec10281551dba1d4a110c46100ee223401180150aba25641a5888d0046005403b916f08c215744ac89370a7a22a423a891b107e50dc395822127564b1c329859901de06d4020869303de238c34d927916464034300803d16362cac5938b2d19522b9458c91d907523d7c1c4875d11b908860118015111a01dc8b784610aba22a423a9437123620fc4ac89370a7a1cac010851b11c6088434d860196562c9c59187850ec21d9c46b87230e4a00ec31e863f0056180478680d915c9088629491d30d261a4402281b502aa16443ed864d00fe1544110875292b345bc0818ccf0ca65a5c4ac853a915322342ae84610046005403b916f230210f483181b9036e194c349853b11c61a6c6678a308abb118403b888d004600542ae8475286e22a451e834b8cc20d2a51ec88d00ee48ec011801522de11842ae8475286e22a449b95d9123620fc5da925b147a146c9d592c70ca65a8ca1f8591036a1a4c34d86d5032a064c8bc8b2b1c9a2cb251ed4ef0ec25adc3b38d9711ae1c64391872500762e6c5258acb27be2bcc615947b0c7d24de339931e915345bc0818ccf0ca65a5c29d927127a60a922aec461111a008c00a807722de46040dc86530a363f4c2ae883f10d62ed43b096b70e32366a2aec077004600544469181036e1a4c34c85910daa05ac8b7906308c206e4329853b199e4c4c32686551fa614f434d851b2d3222542ae8b4f126e1dfc6cb455d804600544468077230206e4326865522de418c23086530a76333c989942b036e1a4c34d93e90d32164436a819302d610f47e9855d004222a48068d9903de34f462f901b147a086c5964d3d94fe2da45b093db1ad21c6446e880d101634f251ed3f3039608d451e84a49b33418c942943e926f50ac9f48b4d14f62adc5a38b4f16ae0a84ad78e0521a6179418c8d9888c32234011801500ee45bc722887b215610f423a81b9036606dcb4c8fd10ca6193434c86930ce6146c2c8869b0daa05ac0c98461250a4e240f78e1111c64b6449b8efb1b4228dc53d8ab7168e2d3c5ab850321a636ac7fa4efba3e61e5c9f14e1184aa45f26d0d2d900ae04dc1cf8e1116662c145b08da118dd384662f93f3173a2c546d0c5031fae3e9a454d25116bd118670894cf046a45f203bc8df004600544468077115206e4329851b13f62ed4230883f1b411186011801500ee118447a891280ef237c48d883f111a22a44fd8023002a2ed403b810d0ca6146c470839d046a1d9c5934db9974636e45cb4077911a01dc01192ad002a3bec32980ef02062384989927916362c6469d8b1c9df722a444689fb176a246c41f851b1b4323846d04ccf8206333a6d0cb2704d61d826cbcb4f19222d42454c023111a00547228ddf11ea1182446c023002a3684a1e891b122e403c77d8021111a22a46cb810d0ca619349c793dd24e25274294855124ee1d4c0af932f07395276655853b0ce6238c3a9801f25be08b29eec10d0ca650f48e994a70d221d4c277932f14594e3e01180151b2e0434329851b0c9a50f448b891b1df62234492900f107e36846db93dd0a5249dc0af8045271e4bbc3b08fd2a7bb36dc3398ce5164e5a1c3b04d9780460054a1e891b122e3bec44688b5124a3684010900f2c3e4f7496386530c9252740778103036a19cc98986930ada1a6c02393e9023a365c471950d1659365e6cb947703962e4a9eec023002a50f4807891712363bec44689251b4220fc28d93dd11c65b3a9eecfd31b6e1d843bf8b9d21f34f7c9f14efba1f2008c00a943d201e3bec9aa918d91c64f7287ccda100460054a1e900f1df64d5448d883f1e4e14c496386530aea06d4349869b21f13c9e7938baf17225b7c5d44f27a80a4634adc8f2711424814ab5543d837206dcb3b8652a01f008c48d9117111a3684807966b0ca614c4a03c8e111be301a807c0231236445c4468917002a14dc32981b5201d005600a9626a55b4ab441182c9084648645f294071c7650fa6d0c0231b42589c0b09659003e49daa03c47f280e50f2761c5971102567434c81591bb5282e2cb8c1114163b0c6ea8772a8f335e45814c2b849e30ac8ec5139a2722d328c0c91b2302245a6a9c84d1aa544e689c8b56a86f2494a695139969e44e45aa53f3ada25b52928cb931672478e1b188ba9c2349e45dc8df916460e143588e11166544ae1048264a157391443d8483013134d61bd847b238e551c69a4bf597ea1b5247cc8811226165c34892ad11f20b243f3508582ea2fa2631cbab18c62eba800cdb7176a1d8cb704fa9a16e08141364f5d90e25b0277dc91b122e21c449c4e1198be2cc26cbcb5f16d25b8c5b24d9196ca2cfc0b98b529b0f0bcc16a49d793ae265a3fac33f0fea228a6a9c24924dd342e12d93a099cb0404b494c6986c63c52603cb1f27ae140c5924be7ab4e2d925e8c7fb230a) (ReplayFast.packedGroup 6 0x21ec45d800f1fb20e3c1d28e45087a249c51b8a7b156e567c5a4879d070e40bc077864d0cda1c045748693249e03c486a8b1b27fe238c3f68b4f1a2236ac872438f801e3f64722843d123e249c5a18b6916ae2de41d283631bf234ec11a80ef1dae1934336870115f61a4c078814321aa0f849ff87ed0a3619745ab8a9f14b62b6c5b483e5165a100c4718b9d1a223f8c872429994e23fbc8b79040844326a415d415f82be0a64110914b122508860af8221122e50f400a42d7a6661a4a14cc15f0442003cab691cd122e244c00a8c0d28d617bc329866d2b150a2e3fe87ff12b9057e1c788e70442003c491892702be0a2c70088ed05ae5012145c00f12462ea414c816302c200543df855d17420a2c2968b751bba0b5c5cc415f801e249c491838f044220a40af8b6708c210cc5b144618fe22d1c0078fd92b4e238ca50415f801e248c0af846116aa1014859941088c31fc4919843316a1057e14c800f124e248c4738461002a50f40da815f12361934329883f0e024e2434884890aea08643f888ed1dfe2236471950a9053003c110829902c200540b1855d051617b4348869b071e248c47388292166510a2aec55d001d20a614585ed1c5a1a423dfc539216211ec1454751960a0ec45754601900e450a2bdc8e728850fbe8608d04871f0884007838f122e244ca1e8015181a17bca35914b0ca61a64336847b1b1d0e3e0078923123e2eac5d783ef174a21041c7455d88f646dc2f785f12aee1a421f7c00f1246247c5d783ef175515561a0823d20561292110c221097b245c197891288671fc4681958d1da10a6600786932cee55d2110c00f123e249c49180a10532120479e8fe9107e0cb490d822124e615d41c7955d071e3bfc4718b270f7e2ca2110c2990902003c79e883f1fd2247c491838f2aba003c491891f053212047f48f3d107e0ca485f83ff071e088416b9410871f003c5d58baf174a1c843c287610a361924335838e8533003c48f892712460a6421984bd043215545298ad31b2108665aa94c5043115563f896830e4241ba25ec433014202940078fd91fd2535c21e966b0c9a195433693132856086425e8ad316a62cfc9678b6484332d545b38219168112f6731950b11c62f6c2028be688672eac5ab8b4316d22ebc1b1843f074a10cc5d28785265910ce5d5800f07df3f641c7cb791a422cb44718b9c8533003c48f8923014211f4b2b953b123620fc145851b05322ea45d087850ec236dc16bc8e316510a660078923123e595c050847d2a760a2c28d891b107e0a645d187210ec242cc5da4299801e248c48f9657014211f4a9d828b0a3608845d58ba527862eba145c00f0ca615ec32442219a06398c34d83ff230d07a60eb8d1282cb21e448a4077a6ae28b2011c16124ed003e01180770442003c8a5891b07de159c2388ec308c200840b281e90ca64b1c9b38105072616242f38593086624dc145820b05ae0bc441488ce85171d4410e96a083d3452c48d84711d86118401080a3004614b42f685330bd249cc34886990aae49c46788159106a233c3a9835d05320a1c1cc4165801e01dc8a5891b07de11c411085671d86118401080a3247607a432992c726ce04141c785890bce24dc2b6805302ca1a4c34d927125aa1b5441d8193119e0a6c1bc8d8c82cb014ca0b8a2902ca433c467829b06f23bbc59641e9a296246c23885671d861184051852d0bda24dc93986910d32155c00d927125aa505c0ac88e503d22ae41dc8379026e0a2c8da4461814614e48ca8589258d0fbe03b800f229608841f78c5d17b256740ac8bf487df003c11083ef00ee452c4898461124a46321f7c077001e452c4898461124a08841f7859717b249c49e987e287df01dc007914b122611844928221280a0fbc9638575097a53bcb5994431f223b44a8a44bd80ee003c8a5891308c224941f792c70b2616243248653123612bc2598221014612f433792cb1b1e4b0c00d86930d3649c4a2a83791a3e08ba25ec6490ca619cc07f877908661dc412a87c087df088403b852d0bda14e4348869b2d1d003e11080770046003c69a847b236e245c85888770bde17c42f589390d221a6432986490d36056c08286d50ce617241f788e3004634d4a2a43efa36e20fcb519001046a3652007c22100ee003c1f78881296235ba1f7c00f044201dc1f7846b123621dc8c643ef801e088403b80b71236245c43b8938816f238c432409f8f4a1dc2007c22100ee003c440859718ba471caa28c1502b6058c1f9809f18e62f92007c22100ee028c00780b708d6246ca9d883f10ee4b2c79340b7801e19243298221247601dc051802311ca2f3c25e801b021e4b2c0988127016e162434885c50be620fc43b8f26816f479c1bc8eb52501003e0078db7044201dc011851b0a5a17c42f685330bd2246c6b786910d3211ac05b927102b60fcc25e86d50b9a233c1ae88e50436082c11a96892d0e1d92007c221247601dc0518023216214e44428c872c5211ac32986491ade12f400d937d040a043c3b888e50262049c2b2837907de003a25ec023013e2fec93882d529fa594c90c422191be0882230d14b1ff5088603b8c050442165c47c92c711c2146c2968b2303022caa110c077180a088423091c10aaa15d44708b2b16525064b314461897a01dc23d8461236d12f61108077180a)) (q (ReplayFast.packedGroup 6 0x242418d890c98cb0f1c632500f89060052803c0a5091940062818aec9ff7498c3b14ff58396199437e4fef8d723f5e3fe88ea9fa7156c3e04fbbad5618f27d4cca110ba17843b34f8991b6235c3c68d79120e516a79ec62922153cd62d192e69e4f0f7c80286f69e4b19bc7564eff8382451a77dc8ef0d36425276ac61f0f6e15c2769c35b0f6e387a669c61f0ad5005e32a80172845170e03c82c9259909ee79a8e0d04f63fac803896481ff19ac66940458cde01441e2810301fe170c0224ec38d622eca6fccdf916ae0d8c5a14d91a9f236449ad4eb9820603fc67c80409bff2f2cb2588751bfd3ad606e863e8f2b180c3ca8f849d532e1c2ab8d889c9b4afc3bb4e2d9f6a3f44081935c9c232efc29b825b0f52584c685921b2c5e122493395d29bbb15f442a87d09b43003c59b8b5d170a2e0c435916a9b332b0c0078ade8f9718a48c988eb0c7a0bb40bd85b5129601ac4bb89cf140a1f2c06f80090182490a3e5c6290c7a16d4281880f01be030405f88dd0f964c826cbc009017e4c848488d958bba160a6c8c62100fa0d726c6cca5001e31726b7c4032db535a65d986d9170d35467b88869256a1f8a69ed563168534ee13a838a9a6b27b48d64d13966647dc5a14cf187f60fd40db917099d33eec76a949a99ab3b945a14ca59da62eca62ecb7f170e1fdc5c14bf5a31e2f9e3208be596f2140c5ce4be38c3a576a5edcb3708962d725e7c6a716d12f2eb258ce894e3090428f884b0ecd28f612b8d94945323ac47785ab02e24baa4accb55169e29e45a848b590063c923dfc51d0a3e2f2a2b6cc1911463d44171827126b1155e92f8b870d3a2e4a17fc55f00ad0bceb0a859c8513538ca6f425199162efc2378c0c83d314ac285856c812b01441e3893706b64ee485b809503ae07a418082f305fe0a243378c7e83d3014404d835b078e4ee485b825504a2075c67e893700fe08c42ab932f0a56142c2b687bf03d2135c0dc8191026d1efe45a93ac8aaf0f1c070855684a301ec03e861b0462143c41a963f0ad9026e337809a81f70f1c0288fa9055d026e04d83c700a204f475680e303ae094407d86510a523542128c09b198503ee10d8251002d026e47089591452040c07f809b01f600343378a7102ce04141e380510f7e28f41a7832b054e045410d807f008214242c78ca4947b4984247852d082e0fec16482d100fe01042848ea88f7f11cc3df4a2992b219bc07d87b5020603fc3db83c700a220cc514866f14e2041404d80fb001a1ed4028801f0a5228f42b58509263a01fc112811528ea09b2538c3c701ce07747454a3da81a13c42dd85e70b3d256608180ff0cde0f1c0288a3d145214a42b593b30cde0f1c4ac8e8b03ba1c024acc3c701ce04844ac4a299452010251ec10301fe19bc1e38051147a04840ee916524c21c04284804104360942536c11500fd28f6081866f078e014474580e712b214240678a29843609443dfd16524c10036007800c81f7040c33780fb0f7e28a42969260945319bc3df834f216e086c07f8529287d03ee04d866f078e014407381210b86033c07d88a98a5215ba2e1c01f0436238c66680170a5a444a07dc0cf0a124c7403f83551151026e33783c700a21ebc49b809b24c214bc2b885eb1905026e3d783c700a24ec433780fb0372075c04d8e8b0a56039c2b8856f0b86256698e8cd700fd24de12c834f055d23e614387768c1b14bc306856c9177249462848a990520abc266839304d920a605280a1069e0abc04b84cc8f7f0f1c0288e8b0ae215bc0ee85c30e034c749d4807e8abb086c12982ac8aaf03ec0eb8e4a88c30cd42208946886717ac38a438f818205ec5f1437f81fe4e243bc42d7a74a193214cc00f169508660cf819d070d057e4708b2a81a759049de4021a6d62e7a007c15f004247c4007403f90323ae4466400f82be00846ef800f122e12f400a81b9036e193432986990cd6364a010c15f0042165c01f9101001d00fe2cb8881001e3054ac086992c623e22010c15f004202dc01f95d3071d02de4418f3c807f391424090aa8043003c48f89271246057c14c80b7004208645d74021801e249c48f8299071e155c2cc802116862ccc598803f24c2220c62f92330d361fb4349949701a629b201fc1b505ad00860078927123e0a64010838f0aae1664077837f16d22d1c5b1836308664984441891b087a025c190945b160a0e1c1cf8bb926260abc15480ff043600fa219c1b50d261a6c6c4843316390dfe1c780ef074a353c0078923124e247c14c838f01de11841d28a37156e2d443c2855d06ca49e4300924f06fe0e2c817824126b222244718d9a86ff236421e837f221115761d2800f0aae16640778387071210f411a824112362c0c44187e125724a9c08494b3287d11861d28d4f16ad0e3e007864d0ca619ac380922d0a7502de0af800f1246249c48f82991c8a21ec21e80b716aa2ebc5a091e316cd02de0af800f124e247c14c8e45087a21ec1c780b716662cc445d923324f20f86400820191c62cea05bc00f124e247c14c838f1c8a3f641f08b47157628ec5ad83631856093c4d18201100202dc5b04201968e391421e87c3294223ac34d8693028643541f58307057a421c1008d5b0867238c5b043e1871e003c7ec892307c223641b192791692238c9348d11169d0f861c78e45087a) (ReplayFast.packedGroup 6 0xc7c46653f38682225458f87a12ce527662ee82bb1352276404986e30b4d4f7648b847500294f160f1892f09ad4f0e55c81051c0639f2180c5cd060231cc41a883aa7770d4c23984d4a77311c479744c1919e130446553b396221fdc58652818b9a3d5494053ab899a55241af831d07e94e9643b91b6885b10b436544bf8cda1c5a216c42d097d4e761a993baa71f19c438b533f8882110c200933e9c9b39343b853898dee5ab437a536b925a240a900c14707c937be8f892011bde00529b3c35d119d4d7621e930881cb0394a1f535b89a2135c190835ea6930e743b9810d10e936164b289ab1b0922c645888af0e194cbe436886f0029337e3be884b19be2282996c7190e3e0932803c0a3200d4c7e3f285ef0fd14c161dd8c8ca2f711dc8bd52f382ee4012973c0a3014a122a972c1fb0efa1c6435286a90ada4b5686d93590e8115b63be88050ad94b2e5bb8b7916e214fc5b952c796ee37c45cd52bf87f60fd40db848ca56f2f3493752ad88fe11f400a52a796562b945918b1d163e4a163018ff4a5030fdcac8818900fd49ce36f969497f72feca1f51998c52197c8c7863d248e037406c9198a4cf455c47688ef23ae2034982526385a20fea90cc85f08ae242a859cb391b4a2d326bdc92f1af53cfe3918f3e9bef11d4239801497cf097c76f877297b3198457c47db8fb62fca47cc301045d232643d90b31dad1f6e298938485ef51445d8429da4322dfa14bd3890a72005420b846902ba0fda149c5c1256a2322105cb9f17161b645bf4169a152292a021c8e124ce3b7404d816901ae038c0218297287e095410d820b05ee1f7c9e986910a720b3491186550cda0a4c3148b7f1d522e1214bc53700850a4e5f38641231e1f6a021c16901c6026c47092671dba5174149887d0ef209547108042852723841e0829d0ee21de412c8293052e498c00a8c7f03ae11d426b866d12611f6e6fb8b7e853b05a404d88e124ce3b74a2e87db0fba038c1bb84f1287e0954105428d853a23e2143c46907e905a61e08379050e075c0b4828d053721f443f801482d30a1c0eb81e30782238493387010b820de41068edd25a64f4c8bc809b0fda05a40528535287e50ec2ab88eb24e505a68bc83c1002a4a0443f834f04b2597416784cf1262003c0b4938906fe0352143c3c111c2499c38085c106f23b74969809b28ba2f6414e828705361ddc09b864702812f661e09179099a2f64942928110fa1fac979939c851b1dc41468778a5034a04b2e8014a50b06dcac34bd9a2f22f64a1f5281a56e0c9c93bc469002949ce5bc8b9d2cfe3e6a933c07b00f210a407393c51079498e12c82931ba60052930c1b3289258ea92dcafd07522d12928cb4107522be291dc6530c9a14c433952198f222e128e9c71b01a543365bf8b8319622e1273cc7ad06b60aa26a8d3631c2d2f669c484f091931f6c3b8410982122e5446487ed102a2ecc76188ea941723ac5d948c990d21eb446488cb02121f8c7e892989193299c5d98109126a23243f687ad172a21a47d1909d0ee209547118b8917b254845054bd9972a388c5c48015271236748e948c98f5a0d6c385810910d2233c3b885e91fa21882385c869102e233c147c5bb0fc504263d68869051e042438588170c3a233a385c28f125204245d987ad1f4623243f68d9d12521eb40848fa311921fb440c8c7310d21dc46a8801517b21c2a6a8d2190e16055434b48c990d2233c3828617002a52446a8470b976648245c44109925e24a446488bf02121c2c73c4ef39982005273cc3510f5a21a43f19615002a06c4326410986a20d5c43490cd00fe042473c8014821321a43d6877306ae21a486693d5171201fc19991e3168a2dac1d28bb304aa3bcc3f18b590b7e163c021815d0212195438741098086042406a80d7231d43361ab87ad10d201ec866923b0fc543361a880151d3601ec3d68d50851f478c5a287ad10d24334199835b06ae0d445b583a5118201fc1478015091a185c46587ed102a2ecc7798b5924a21c4c0ef93492b7e0fda928cd9d17650a3e43487ad051e1dca460c8170c3a232a147d1e3219a0d6c1ab87ad10d20a3c14388c1102a1b2c3f287e31196240c6ea85bb25f923061998b4516d60e945d98ef316b2494440b8c7311822cbc0ea961b0e25494643487e3119616ec91d50cd8f5a21a44668e6111a6185c7d18015219a206443487eb247748647b850cd8f5a21a44698617119a1fb4639861f10262e7c40a8fa3002a2dec40c8e6123c62d143b981d5176608d412a8dd52476054c5b583a5219a3442921c53709e1433646c88ed070a0ffc866523b81420b4c90dd2ff08d2134a90cd2a7256947de0f186711d59478e12d87ad213947663538b8890eb21d44398014a3830ef46de8396a32b2c6457f918d848238128c3c92d17da13428b8c9251bbd3b662978ed8a2df1e645e4894d17d2283c405915710c223ac8b5c5af1a09452e3d68264a1ff249c87f5143acd20052889c2f106bd35d65d18b411aea2c4a884c01f00fa172c95d510187723cb2872c8711fa143564918918a183313c7904ed58ce2014476a40458a52011285bc48109064b9400a50b39baa1faa855cd0b1c22096c5df8c0d03720e62837c00f20de1f943f192b700fa4ad2837c00f103a207c95a92b70fd54106007832727fe1fac40e92b4a037))) (q (q (ReplayFast.packedGroup 6 0x235441f835b28f1429e3bf8c1911d623b417486bb1afd097612e8b30911b19ac71c864d021a3a5a12ec66b1906066c4468b550cd6320c5a8819b16b24594324864d0a3614a4086810b25720974853877f0f962d3a853cdbb16a65364997820d292e1fb43a68c19169d22365ac88950c92146c4ac87cb91c62c6a0cdd65f033619243269265123e2d5c493800f1696594444691928337597c0078b4b054256440cd8299874a59645a3419b8baa2d341508f3d0c522d5c350837b146e2adc53d863f0f96066c3008e23186e225414c86db05da05ec89c864d17d2238c0778bc924f2429ab2fc00f16961954335866f169a0a845748f3d8d3a18a451b8ab714f618fc06e8b1b11c6238431e8b4f16ae3c0c27e88eb1e7a428c406895c9907320c7ec8b1b11c6238489c4c839fb20a845a685310eee08d4641883f146e2adc53d8f731c5a4394660887515d22d640cc83a91216242422d82990db225a491d8b4b01de59ac1c484d9214559661bd83a92b262c6c04d8ae8aca7096c90583bb2171594600789231696593635380a8ac7f10f47085631889206fc252562f87560d040e58a8d1b8223a4059555f8dbe557ab13c0d90c81588e3c48bf711b235e23aec8d90eba0e22a60c6292981587e0f183bd09a9586e7518f0085331b7436b829916b157d62f295f4ac27180c6a688a7245e57d618789648f271e4c40282131f35576e60b8b4a833728dc314869d0c7e23bc0bd863d11d616d455b82ed1a3a260434380bf029a066c37b55d98c521a1c3428d97029a023c2c1533d86b624942388c952ba232fc0d8933caba311c41dd84ce989b0d6c30f87b711aa2054412882d17de31346bd55bd8f2e3b1aadcc6bb1d69569e9278fef1a3a573c8ae890aa51f4a3caccd15723ae259aac6c8512443113448541659662059448b8913090621dc95c50639c6e2d526d0c6df238a1bda5efc6df24410a86acb8b4d16622adc53d86b10cb2418cacc95a716a22c6c4718b4f0efe1c64ae18d0d11d6200440682a1075e23bc6bf8e0d01ba05dc758918f0dfa36842eb8b590c0e475c36f8bde8543565c5a68b3120c65664ad38b1b11c62d3c3588b510cb223ac40688010efe1c64ae18a37156e563431f863d01ba140c5f489e905421244ae855a79636096c32c86b111c60edc70b8b4f21721dec3d687af24d22d242818d1484a31ea4128920aab332c6c4718b4f15d219643588a37156e29ec6868b5311d649a4400880b101a478cace8b511696003c5ac83df23ae56645a395cf2b662432acccb1b11c62d3c32c86b10922026c5a488ef0f2e140c6d58d1705da35fc8e0c17b0c89418eacb8b4d16622c0c83183b1075a2ba48e08b46a0c72c0c5a695970d622cc458d959915d247044758ae911c62d3c5a686590d6228dc55b88012b3a418c5a5559d8f96463a831c8e3169e202c93487ed169a1ac44738b4721a634345a98659146e2adc53d800f0ed62d6449a83df2b9e242c55c9101020a3d0c41f832b20c6194c337853b0eda36428e0cb1b11c62d3c32c86b1146e2adc24893b916b223bc68b87ed10164bac70686d923822d2aaccd597169a1ac432c8b1b11c62d3c3cc8b31146e2adcac6863f1e0618f406e850311d620044068be913d20a84248913711dd0a860888b4d0d62239c5a382a103964692ac6c11111ce2d3435886591636238c5a78d0d16a628dc55b8a7b11ae18a4319913911de570c5a587ed101a1dac0078b5907be56345a382a10396573cad98c7712155636248936318aa44dc07780dd2b1947060078b59077a380c08291c1073220fc73e91ed2a0208243f2559796ae56464708b1aab1b05dc08c558b933e0932ac3c8412aa956060ed871282a3054406a45559726180c5d743a1874215522b6c0690ad94f6e47393da9ddf239c77752db920a4b6a66fc71919bd0e3e013838e9ff71c647fd48f18d6223c26c5c7911b15416632e9058919321ec4644ddd8e423772657c663195d0c8e19196c4a87f0574b284d5390d2376a3bec77d1aa5058e43d87e282af055ca1f415182a250fa0aec15d287d042e085943e81c30384a1f40e381c650fa075c163287d02ee05d943e803b00740754167803a059a00dc01b02cd043e00d810eaaef1a9c5844bcf979e2d72abad50b232555c610e82a705521ed402a556b837a1c3a820d04112355576309852d0ad1552672193f8a9731a74a5c50598c524162aa3c6290d4a16b431e5503924e3372a19c9092a0650ca0c6c18d0306498aaa2c1e10e2154eeb268bb2aa43534c58c55178c522d72a7ecb9316d2072c57d53dba7b653b2761cec31729453e5d993f912152a968a78aa4a9f335f436e906724e53aee75d8e67287d05660ac943ea9cb1934329866b0a7553860f193af8ce21c3a552c01510fa2a92661c66b1985284e46d8a12a10b127c2509085218518ce46b88eb0c661cf20c7c5cd09a2133c0c782fd00fd232654888c8a75b4ebc9d654dfa6c211bc3bb83931cf93f1e5c68fc71729534e58e844b165d533e29b8770a98b54745b454b3abea2bf2a58c80921d1529e440888300295286b738b2aa93b095461752fb8afa4beaa4dd2bd2b5152463648beca8f718a45c0546b8c522dfaa2ac629161150f62818b72a877028c050889281ab0354a1f54239fc22c92a0bc47509a5041e0c483f68083041c020540d865a) (ReplayFast.packedGroup 6 0x1dbcb3b93b32bd2239c7a3933b040a35648e792b90cd21e8c0e09531009203bc086810b023a1de48138235002a0a0c8c8849b0b26464c62e56799ab2533c08586529e8f0704a9888e71d821dbcb3b8205276657a43318f46acef1eb412d87749e8f194c07781051e8e4ae20e0c76f1ab257a476088e70ca603bc086810502164ae4a6789f90ef2409c3bd93b3040a08d41c88393002a01242e886690506046c08e8333037a05d426a84cd125e24941ff933b194a23bc0e085b70dda34be80d90928edf239c7608871194a21d4086883f0ca6242c3b78d2eace7012479555e9abd251e2b33c49f066a424a675cceb0e1957a676087ab0a62355c74a810d2bd1597e62a92d4acb31fdc4058a9715a6294c9a88b528cbf239c62e8db5267619b495c86a70c5218f4281865e9de35a1c7784a49924a2922449c8cd1d3e224aa5dcb970fee2e82a35ccdd19a943b63bd90ed25dd197e32f8b971b6e51ac4738c5d17321ff43ff8acb14962a3c3c588dd2332463c0fd836901ba1d8c4a587c7130e455287ec3c3263a039c87e84d09bb324bc43a8dd92cbd33b676087ed125e596429c965f0a6251e4a5d9651020633b2a5dc8e71d825994652853128f214dc29c86e90c9a195433692b929764d8462a88e4accb11d49aa54bb91ce33541d4819917321ffc5658a4b151e576c0118b4f29760d8c22a907b1b4a1794738840920b5596676086531fb21924a3c866d19da04346ab95e990ea533c0854ceda57257a476087ed125e33b44398dd899db239c66a8ec10fda597c0d88dd12cb233b4b31ccbf25a9597e43a801506a62332b2cc0ef07523b0447381b926aa3294aed80231e422d3ab28c5370a72043467c810aabd34ae44738cd51b1e59dcaedcb990ffe2b2c5258a8f11ce3174a3586a7233236b61b28dac9cf3086c73c54ff877e53faaeac5c50c413ae629b85391d7153fe0828cc6a67757545c550939cb62e6440695e49cb71ffc3fb95de895724bc30b85f3211a162425544af925e579c84684ab80fe51646bd4205a676424ca7f93b3074e335472d93c329fe4cec9d983a719aa396c849839f280a1fb48808ab926c610f423891b5194a081410484ab095e12dc1bc830501ce413c03f87bd0c22331446744ab957244048da820526c60414aed835909560de4073904f00fe1ef43088e891195576e74f8ccb0f7957563fb8b8eaa5719c485e55078fee20345699599174153fe96a933aa8f32dd43fb8b70a6772cb458a933b074e3352a0bc46d08de00529b1d36322014cee8498e5b2786424c72d8bab174a440421e8471184e329272dd4ff2766396c1d68b609cb74ecc3fb8e5aa5ab57545925093a1264ecc1d892b995ee1fdc579528f925e4c7426884cf03c2499e1ac807ea4cb18544654d5d924a21c46ae51778db23692646d003076a11946468bd722a345440da801aa2a353cc0da8166a10b541c95494769e7b14e43244d7f83b6505a67ac35725412b5637a86f70b622b52650c10b0c992176650885d22ed320e8eb928e98cf427c9334165a1720e5208bd59116362d5c3e581651692197451b8ab714f6238c5a787970a0636ac641869b0d621a9c5a5800f16b2045c3208c3b11ae18ac3168801101a1fdc3a08691005a01ac5a993590b321a4c4f681ef29e6476c329851b1bc5045e5ab8c830d4e2d2c0078b590d6253b434d8165169219744718b4f0f2e36ac28187cb146e2adc53d863519ea23b46a087ed100249a44068b53245a257468e806b17d214544a98975132a27b4af491db235a378c0238117168e4c7463380d91f0a43bc3a088dd03ea0852633c92f01ae2ba406f83c303c602ec26881370372525208bcc67075a045c0254c67a10a573c2268f6918cd33d606b86a71696003c5ac81651692238c5a785030f2e1f2c51b8ab714f60ffc4748f9b0e7a083417481f711b21c741bc895d1afe0e7c4a18491017a0364a738ae907722cc2641c165169219744718b4f0f2e2d5c6d585030f9628dc55b8a7b0c7a345432288ef11b618a4315862d101a035c7b183ff1afe2d2c4ae820d005a003c4a1837916062d640f8839f076e443459847cb82ca2d2432e8b1b11c623845a78b570a061aeca9542a190ba30d214cc869213a00fc6ea419b8f5a0d6c8fa88cf125e4a620b2c19b02ca2d443d587a70a622c6c4708e39227105960cd8755001a2d2c3bd8a37156e29ec58d88e311c22d3c5ab87190d4e464cae188eb05da2004934829905422cc40b28b590f962d1c6bf817b231e19849918ae88f97427cae7924f121a1b8cacc42a183361d540068b4b163623845ab88e3169e1a9c4758801053249a43db8b03048247f470242998d4e28dc55b8b4d0542175479e959c84bb1b8c8a84165924605920cdcc8316a214f40cd8b5904ba1f2c5a79591169a0a8451b8ab714f62d5c29f915723ae39bc5328bc9129a27b4303829917d21adc47781770baa1bf214ccb57101a345a12ecc8316a2066c5ac8a37156e29ec335825d06f60a6467a8b4719d21f2c5a787190efe1924326851b01de3814a738241048e49e41b388e116ae298492c915725a933d63e58cf4a14f078c4978c6499eb09741bd866b19062d440cd8b4f0e32429c93c926516ae33d4aed52658336097485388e711c9429e6418b51169e1dfc38c849111c22d5c99d892f0c3e455c85387ed1196)) (q (ReplayFast.packedGroup 6 0x1dec3d687ab2766081413d820b0b42003c2898ca50f9618444638ad3173234bc43a80152c5217443e684ab183a4cecb2c92d50a721f1a697c8c715a6239c0e08cd50ef63b043d587ad276608142d0800f194a1f2c1058755112a066460e845528124212463c61111ce070466a877b1d821eac3d693b3040a16840078ca50f96082c3b787f7118e066469790930dba216499d93bd125e076c71991b314a6134408183cc9a5f239c0078ca525aa294c842845506c6102483d4a5382c22f5a463c61111ce070466a877b1d821eac3d693b3040a09ec2d0800f194a1f2c3f6851304161dbc43a80152c5217443e684ab21264cec65e853925aa42143e3c41707ee0cdc9be80ea8c23239c0e08cd50ef63b043d587ad2766081413d85a1001e32943e587ed0a26082c3b78909121a369422e90850f8e1ffc3fb88592bbe05ac96a841717ae0fd40b095d7002a58a4075852700fe18442c485cf2bce4724706933a8f8f239c0e08cd50b42003c652877b1d821eb49d982050f5609ec486845d12121f2c3aa8895152e2b4c3e380150ba233fa3e3c5a111ce003c65281c119aa3694842820b02c22f5c59445a184163b044738a53118e09ec2d080150332239c62e8ec10f5651e43b7901b1212139c8498c530bc621646f18b9889cf016435688ef02e21a2434384e70bbe1f1c2c18a971f95231e13d85a1002a06644738c5d04161dec76087ad276608143d59479038233543b79355194a1b64370933b125e076c3e590930d5a4b5447783ff02ee05ec26984d1118e0f0c38a92b90caa339a3e5d11108b60d8c485908510b61f2a2d0c8e718ba082c76085a1267634bc36c8a529a5f168499d88e71d821eaca3c86630ba2082c0e08cd51c1a1bfc529d35519491bfe3b78e6f1a5d168676087ab28f224bc76086170146239c62e81c119aa535c8c885a10b7e1c3432a866d2572576c257c6290a063922105cec111ce09ec0e087ed087a1bfc6ae8469194a21d400a890d14a61fdc257820b125e185ca6b919111a2168425a85bf0e2512be76087ad11ce081413d86ff1aba070466a8ca508d200542e88a5310ea10f448687cd0ede242c42d8e5b0fda144c255933b0d6e14e4477865302f603bc50983868957185c25585ed095d294e3bd8ec10f5a4ecc47382050f5609ec37f8d5d194a11a443a8015087a24343e6890b038233543aa889515a61f2c60e47cd91ce070466a8ec10fda1b8c7378c5d267614e425547cb973251e4888823d04fe0c3c46d8283041a1cec96a8049082e4ae41e18379281e41aa37fc43d1d821eb49d988e7040a09ec0e08cd50eaa225484283630dfe2a5c56987cb18de08f43e692f719491f365cc880d087a1dbc473800f08ea317400a85d12bca102490047cb973220345299085087a239c66a876f0332123c0078c5d0292023c1b183e507d631bc1c388e9081207e407a81ab0d121a1c2738ff28dff239c66a908506c610f43b786ff194a003c23a8c5d002a17443e58149070e0f941f581ab11d21f3434447cb8fee2b2c5258a8f0ffe0d8c7a08c6f047a08e472d8f1308120f9237fc363087a2414247819920f631ac88884091cb509ee4738ec10f5a08140e08cd50eaa1dbc44a830704f610f42338473194a31ac842836322b6424c02c840920f630721b8cc6b121a1dbc76088950dbe424c02c8cbd1e8e307213dc3071d821eaca3c88e70f5a4ecc3bd849103821dbc3f690d5194a473c3e58c5d06e24cec36f827b212632f496a8117082e2f5c1fa9551059614dc075437181420294a45861d06e2535cb35859d0c9a1bfc34847cba39e239c86a8ca5060e3b043d681c10ede1fb437086d90dc6424c99d86ad06e223bc20487caa39f239c76087ad0ef6435465283070f5651e49d98491038233543b787ed121a369422e811706e24cec3318e0d04f6424a1b8c353125e522c30e82e125fe078c0f094d1079a0dc4a6e50d5a6aa3b02842cb531e8f1fdc5a74c1d952e4bda13dc663010a022c36e8c1d121209ec42c880d17311dbe40587fd173107063b78ec111ce3d1c0e08ca5001e435462e933b0d424d548db9476838307047a39085021a0e7412d93b30eda146c3b795e9021a0e7411a8397073e3b043f691cf2572440496a51cf8f4619a4024828323c2152a842d0851e8e070429c851b2bd23b0476d8015073a0e5418380ef2ca204141cf877b0f5a4ae49d98669009247fc2a5811d035216c462991cea10b3d1c0e085390a3657a476090851db600541ce8395060e03bcb288105073e1dec3d692b9276619a402491ff0a9631ac486811d0b6254d48e7c175212542160e085371e8e04341ce825b2766122405d85392bd2239c48690850046057462e80d50db2035cb40933aa10b3d1c086839d04b64ecc1cb839f18d60664b2f953128ee496447485b72ccd3d1e0e085390ede3b04473843d26c254c48e78015090611e4652967b0f5a1db49d982051e8e0cd484288e9093d59ee0e0936111ce14e48e78015090632940db810d087a14dc3b795e90a7a3b04b3d825b04c24ecc05d80d501ae5a0449a8d90ad030434326865503320dec3749055257247fc07c897d231e31ac48689f50dc959ee3b78772a39f07049b0843d0ede239c1838263090211dc65287731e8f3b043d688e7040a54c43b79259210a31ac47485b72bee424a0e0c6531d82) (q (ReplayFast.packedGroup 6 0x24bc2488611004636dc63e876f0fda187c87681a52766081411f833306b219848c986290ba6237466e8cd504820d8c14180ab25d508fe79d892f011200540ed95cb1afd0696497835b0c410456760892f092218440118db70fda239c652811527664bbcaf1885d09ce51e430f81a506b2423446a883f001a242448587631af231743e3823f0cbe0164356898912890696760811509ce51e430f802325de239c6db8ca50c2221749d985a1257224bc3f686610ba6197c3e38909034a1dd23e3c7ed035a1b8c485877598ba20fc00688ca8d131ffc6d38c27216a36ea32fc0231b6e1844af18c7d0ede424ca8393bf1731174e473816b00fe03748c78c5d0cd6414a273c02325de239c1028db7194a184442e95e32766168495c8ec1125e1ba42488c7d0ede1fb429e866900921ef4273833306b20d4c771828303e2090411f85d3119620fc484890b0ec206b484980590f7e405c4a2836b1b01174e17585f50c3a185c7c2807f002a1cec0b581992bbd139e0118db711ce1844760892f0fda235446688930c3a20fc1978d7919aa4b541da928e822b3b0449787ed06b6139c0ed81e10ba6188408a94788c43187c9504115887a3b041ad88e7194a168430887ed0a7a01544858c27107e4ff430e861700fe025c08a8b288ba73b042e9861d252e4b52308c0232975174e760835b11ce32942d092b9125e008c3f693fd11aa20fc00687b728f219a432f870d0d3623bc1ff84cf07824b52273cec1125e598c21e8ec111ce3294497802318fa1fb4486890b107e4fac8fa87f7001a2a5c5698ba118ba1b8c63383ff18a24b520d2c6290d4e1dbc484890d2036424434281a50bbe139c84945a183c60444760892f00461fb44738cd906e2003c652800d0b4201f41ac8893119a0b8441f832f210a587c5ea8cd48b4304441b894590cda1c421b8d4790cba239c0118db718fa31748c986a70c52463c46e863d02f6030428180df17322b2c4ba828a84170904a3540898c2e2922011cec10046239c0448ca510e23b0499d81c19246244a044c20b2a62239c0e08cd5074a54fc92c808882270d14252408984160704a9f876f18d6022404080832125022610581c12a7e54c44738cd5074a044c90f80888227082c0e0953f121620fc7608fd10cba51e2044c76f1d8222541059531004631f45f489e923b6262c68e89f11302239c0e08cd5187e54fc635890b26760e941b8808d0112444442d8319061e236c1b1836706ca2e64925849f094a24ec0a680ef11d2073c08986e501fe1a2ca3c84dd07471e5c2a6437191ce070466a820b2a6230fca9f8c6b00464cec1d2875518fa1dbc7608895212647140d5915b094a492c1b3836506e23f64a3c4371807634745f48999127627a412691db0f4609d42a584db0a99026691c86e48047082ca9888e7038233541d2876f06e2008c04c8ca52a7e39bc92c890b18d6424c1838319002a492c29c8de68133082ca9888e7001e070466a865918ba1a84477840d06e23b040118875074a1dbc3f683a30dae1b6c48d9093087a02640e584a50dfa0ccc19a85f5119e1eb49d940998ede239c0078c5d07461b6c10595310382335432c86a111de103436b90931d820dc4011887507fe4b0404c8539123610f480688950ee21eb49d9823d2496307cace43a386e2239c007820b2a62196462e86a103823354477840d07fe3b040118875074a1dbc37a86f70bea070c24a83a3002a174429c85f321261dc42ba87ad0d0a4ecc46d918887471dbc183929d2126050c2e9868886e3239c0e08cd5041654c437483a528ee0dc43508d8c8047239c0e08cd50cb20e8c95c810301463b0413d8ca50c223174329853700450e8e47381c119aa082c32c81992a620e943b78ec10746072c842827b194a54fc63c9259094a242c187909284f721c45fe420b84164cec32c820b2676239c76085a110e2329441f827b03823354473861118ba2f544859085087a294c96a420b91ce3b042d08871194a09ec10581c119aa076c760892f107e06643b787ed11ce2f54484890b210a116c31087130e2a235434d865506b223bca2c8c5d231e1b840bd90928c43076c49788b70c3a486a2d0c27b0332082c47381c119aa1d5476088950fda168499d892f23ea232c46693b3040a187c676861d06b251e43fb879700fe2a5c5699665194a1f2c97b843d08aa421497f8bfe8b4309ec76088e70b42599465245a18d62239c2d08c5d0dd209ec31088ef06e20ffc34bc4691d09188613d80a30416239c0e08cd51d821fb410283a906b64ae44678095253218822d0c5a111ce070466a86118db21a8470683df0dfd09ee13d80151d82082c660427b9d8221d43f6820b1bb24cec2d088e71eba329413d8c5d06a6233c2fa8acc8b433b043318fd128f109ee47387ed1d82082c6ec8875001e329413d85a10c220d6c0cd88cf1d8221d43b885390c4318842e2869086e3239c0e08cd5210a0d8c22a933b0eaa0dc2308c8e703823354842836308aa4cec3aa820506e344441b845a183821fb4760820b001e09ec84288e719aa329422a88750a621dd411a85a1040a31ba2d0c87506b659a4289c8cf0957185400a427b9d82082c13d84671de509ee3f68ec10416376443a827b07ee4bfc260861b2532171434b427b90ea533c0758cc119f1082e47381c119aa1d5476088950fda) (ReplayFast.packedGroup 6 0x197a1b8c20b28f23b0437f933b0c3e0224a988611004636dc3f688e706e24ecc10292ef0ba6217432f844f238a242c252883f23bd0dc637f933b011254c41b883af09064ae237fc611011254c4683876f14ca494cad8909286e3184404495311a0e008c6db8c7d0ede0dc43bf8b9915964fac3ff8c271b4e36cc22785d31a3a424c85a89a30bba56dc63845d38112493ca98437184de184404495311a0e008c6db876f1d822254af1885d0ba6113c1b890932572019402c840d038a36122e9c611011254c46838c7d0ede3b0444a836d24b2487c5f49093135a044e8e2811286e3174c96a80892a62008c6db861110ba341c10594790ede3b04a9f844f06e2424cad8933a8bef1adc47745d3878a4b52260c5290a5a014432a8045027a04fc07181d90436333400b4483841651e404495311d82239c1cf83a519aa4b541b8c0510aba187c3388e990ae613ac07180fd0279082e32e837111ce32942608023011254c43088483089e47144858c27121a4af436f933b04164ae482a90d70942140c2a0c8e90c79082e1b8802311ce329404495310906113c48592bd101a184461383af24b2082a241c611011254c44738371194a341c29e80231de236dc150876f249e424a1b8cec10a824cec49188e70a7a008c77880892a6218446db876f06e20ebc96e8913097a4a8c21e883f002a49643b087630332120c28f9093049233521b8c53d06e11506473800f18ba0224a988c7d1d82225433186a111de4034206959d011254c429e80231de2198c35086111b6e1dbc1d781cb1fea35b42fb86db0ba5130647385410981174ead290930b431d9418c87608a83008c6db86110a7a3bc404495312bc631f43b782a10ba6341c2a088ef05da10348498081089e1a24486820b2b664ae482a933a8a83239c47485410dd257322a0c6110a7a008c7788db7011254c415085a111d2341c2e995e32676415495c83af0a8252f480b8677889e57da260cca5001e13022e9c0892a62239c29e80231de233541d288db0c2236dc3b7953f0542349c8ad911124b2487caf245a1811254c43b786ad0cee406c486844f2125150633480892a6223a429e80231de252f46db86112bc631f476088950542242442993eb121a2034227820b190607140be8ce6898318a462e420b8c2214f40118ef11b6e0224a9883af0542578c3348c7d0ede3b0444a8ad317322fa4acc91d7135a113c0df890d1ca2129208ac61d0b921c32044cec1022a20fcb6084c1022a1794308820b11ce022499d94790cc6008c3b78ca5257a475c36f90930d6e23bc273c17b1bad04562608115004636dc308820b2d0e239c044933b28f2578c248876f0ec61d8428f8371194a139c8eb86df12161fdc406909315a632f47b489451326381c6ad44c1822a082c2608371801e0dc2260c61104165a1c4739479004636dc65282a10c22082cb4388e701124ceca3c86631c1a329427380231b6e578c63e9507022a4ae4473808926762434737843d1e5e335208ac0231b6e1844105968711ce022499d94790cc6578c63e8ec10fda16843fb85d3022a32942a089091c1a243441f95070dfe10f4b2c91c517be335437d8ecb0bea003426088cb119e0fd41ac8353098e2a7416a45418c22082cb4388e701124ceca3c86630b42045465291d70fee174c56980231b6e578c2488c7d1d821fb436c86df18ba541c00686b7038e32f447786fd02f617d42a0883f119e0d6c9d9820519cd1506af187611216150464f8944822b022410594790c225a1c99d866311ce16843fb85d3101a1dbc760800f124a31743ba86db226a421465e81152bca21dc48c843d08e233541d4824918dd1dd601180892676003c10594790cc63b2c47783ff1d8224943f686f70dea06f42fa8b29022a22ec43b87bd1195174e99d8611004636dc47382a10a3e17dc6528761001e179476586f48b43008c6db861104165a1c4738089267651e433195e318fa2e643ff84e7194a003c62e86a111de174c2d0808f0dae451a2e9cb990c22082cb4388e701124ceca3c84e7194a003c62e86a111de0ffc7608925277e215c9d98cd506b657422d0cb990c22082cb4388e701124ceca3c866309ce32940078c5d0d4223bc3ff80231b6e578c63e85a11dfe1bda2d0c8e701124cec10594790c225a1c2738ca50ede003c62e8ec1124a1b6c89a9093197a4212273cb990ffe2b2c30880231b6e31f43b782a127d635246dd8da7184e36d418b851d216a3da465e93168417022499d8611004636dc473853d04163294273877f17322a3c56592bd14ca369c61386d90dbe168495c8ebf0ba60c5c1898c710ff21f622e9c76f1d82225484989650d6e440a2d0c4e700464bbc04d92d489cf082c4738ca50a7a022499d84910c22008c6db8c7d0ede578c53284e717322b2c3ff8da71a92309c6dd86df062e42d44a68cbd13b628d44a244e781124cec473820b194a1844532853d18fa1dbc76088950fee203456984e7047e4714acc86b702ee23ba273c0890cb24cea11fd1d714ca08fc36f959912ca1adc4f38a94847f383482f86fa84173b0449292a3022b3b044928df7122d0226760892f0fda239c08a800f1e7631741058089002a3fe46bf420b8c2208fcb4388e70b424ae4a3c8ec1022a24bc199835b27660814024820b050508fe4738115001e31742d092b91d82))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x29cc6358c3f24a654a42fe42ff96462c74ad688db187e17f4077838b046a1de43b9886527ce0bfc323815b1c9e43822fecfb50ca6193458f851b0caa140c68c8de284f72c64ad68aff048209ec8ca4577965e2c7458c857722fe2c8a2bbcb2f0cea0f2458e8b192a4220fc00b81112b5a2bfc5578a730dd219b407f857716560d04428884f04ba1294892902a8aef19b494a886511be3f445928b1f00ae140c32e864101ae050409e81bd03be454463640ff964e237c5928db12329005e58c8b1d2b5a2bfc00b8b2704821e3407f95210aed03fe2fe8b2101fe2cb457f8017164e2b9458c8b1d2b5a184441f9123163a2bfc5918c0312364d7459546118f1a2c641208ae5163a2abc5178a731af21d9c72088d90e461d741c280f1087a111c49f91691ed24d1c59145fd802e2c9c58c8b1d2b5a2bfc00795210f1a2c641208577a8b623643b2827b9bd20e2a07fcaff002e2c9c58c8ae5163a56b407f80f301e203bc473878d048209ec1c288d9097b311c3b2427b963a2abc5178a73087a534c223891b107e1d9c7208c610a361efc5948651163e19ac8c040ff8f1a09041c58389087a534c46c8e431af1005e5728b19163a56b457f8aaf145e29cc2fe84bd165a005c597952125ea495c8bf825d18d649649188b2301fe03bc1c3838b11b60d9c11e895f1792261c5f4893f029a1aac2bb868a81ff2abc5178a7301fe045458f40178bfa12f45969575163a2b942fe84bd165a2c6457f95ad2cae197c077872704f62ca475380170c222ff232fc65f16521da64328e448cbf595c57f861117fa405400a4611907e21c432f427b963a2cb4b2b8aaf145e29cc3938b290c220e1c1c592592462236411a823d1d4a00540cc827b17fa4bec8568a4c8e4f595c43d8e4517fa10f400a86ff871608d48ea4611887a2c743088531163e012408e849503965a7c96e8b228c232ca421e8b2d163a1bfc48d883f10e2184459546ff8682124c59588ed10e2027c017465fa69e2caa308c79f2685174eab68014897b239c2fe867515ca2c6458e95ad15fe2abc5178a730cbe2cac1a0879f0ba612f459182f503964c242248447087e2a3430886ff0e4e05ec35192950c7d1c9e0598eed1ae2341237fc5310f3e288417682e9046a359476b883f165240646588b248c232b9458e8b2303962cac5578a2f27e64a9c6b886a32c5d12f658e879f0cea2b9458c8aaf145e29cc48f91691bbe321c25e91231652005441f820b08fe03fc58d9279270a4a5458f8d4f1bf6237482c804901e208e43938f3312761fd468e45d3963a197c5958aff0f3e17f45728b192b5a2abc5398b2f2a42174c97a8611107e21444278b2304ba024c4cb86ff163e01244e293691ad6085c11a872b0f821dca37fc53101fe44ec3bc465f8bfa2b9458c8b1d2b5a2bfc6e68b2f0ba61844330883f163a2cbca908895155e29cc635890d04ba3f4458f80490f464da432f8235063232cca30465f80922c745578a2f14e60a0c19a8f3320b518468bf8b1c8bfb2c6458e95ad1642003ca9088650bfa19340778d8f070e4f9c93c45fd95fe2c74590800f165e219458c95ad0ba620fca90875515ca2abc53986550bfa1f0c3088b1f00921e8c9b4865f16561bfc0e58947023a3fb419a80f319fd1bfe590883f001e2cbc58c8aaf14e62c8c71287e52b0a49e47648e7122a6489a32fcb1d1642003c5978aaf145e29cc1a09309109e214479891252c62405c4b283ff1a3a3cd476446119fa219ac5959309164517f632a883f1642003c5978755163256b457f8aaf145e29cc5948f7d10b621647e88b1f00921e8c48693692a6a45744a6901713b6072c7ea811f094217f4ab745d3920a120ea90890a87372ebc8b08baa86e31924b0692d685472134a5b42918d4e2cda105c32f28c904563539198805f082c04495310c22008c6db8c7d0ede3b0444a88e706e232940078c5d0ba604549d9820525de578c15182910d4e18a4330919318be18f431f88dd05da34740358981140e273c8aa84dd071e141c0fa90510fee00bc2ef88628523174c15188e706e232940078c5d18fa3b0444a829107031a9cace42a38ede0204041808521250a464738371194a3b0432c933b124612f495184830029075619988d0822b045499d865911ce0dc4652800f18ba045499d86a10ba631f43b78ec1112a075414882a30db61b5c84980832b390a4604488e706e232940078c5d022a4cec350829108f651da148c08911ce0dc4652811526764b540ea92b9078a0a44105947900a231fc76087b721d611f400a86150a5a15c2151c08911ce0dc4652800f18ba045499d86a111de51dc1ff83f702864242148c1152676075414892b883ab239c1b88ca5001e317435080892a6235b436d81d48523082c337947883ab239c1b88ca5001e317435085d3011254c41058c7d0ede3b0444a83af039635b436b909301061bf46e0905e822b082ca3c866b11ce0dc46528ec1041651e43db89230c3e37cc3f688cb10ee005467a8483001e3174314883f0c420224a988611004636dc38a81bd03aa07640d981b100fe4ae408a83af0ae615a402382910546146c46e811d07361da41c08cd48907239c1b88ca51d82248c10594790c3e1954330871503b24ae21b8c0892a62082ca3c8611004636dc76088e706e21dec00687b710ba31749d9825d2396) (ReplayFast.packedGroup 6 0x2ac3c6828304822acc77f83b5155d3bfe4d98aa70102020c02d808500b2017466a8f4b015e02ac3c6828304822acc11a80ad07323b0607795e093670204041805b010a016402e8cd51e9602bc055878d05060904559823515722aba231c0ef07390f26a468ada84772b7c557823b074e0eb41d88ec084772abc11d8ad715be0204041805b010a016402e8cd51e961e3405780ab015a0a0c11a8241156631ec55d84a5087a0e541ce83b901de2a9c96e811d0cce2b1a11dd48d15b6366456f823b15760f2456386a120250f2644a826f124e118c1d383b115660f2455344638102020c02d808500b2017466a8f4b0f1a02bc05595031dfd08eea468adb0102020c02d808500b2017466a8f4b0f1a02bc05580ad01620eb47d68d05050652f4252880104760904202821708c626cc4c84f138d3a1bf277fc28304822aca6e4c63311b933565578ecb00b601740408083010a016472795df0f3237241068cd524225792760cab3157601bc5534dc9955e016c02e80810106021402c88e32bbe33544708adb005e3b0406b95e525a230ec6e48ac69d833b2c77f8aa707623b0402d808500ba020c02c808119aa579405580ad023e238caef802f1d0a1e6438d93909dff335477f8abb1d960eb4a5e836d07fe0de447183b91d0a2acc353844b1b313bfe02d808500ba020c02c808119aa57941e188e106f22b6c47183ff1a82577a778c6a711c63a12760cec10f323a62760ccd51d823b2e4708ada9d83016c042805d0106016404095e511c6577c0178ec70c723432742c02f11d53356a468adb2be6335432e8dc99fb22afa66ac05b00ba0204041808500b22abc47195df291a2b6c6e48cd51d0a09bcaf980af015602c47538ad710d242747b8892f118208d428d803f263a01fc141854b24d607841cf87d5157e3b64a0b84d09d4f02bc05890829d4b1964358900c9d0b1e7c3d18e8515ad33565578cd51d33238c5654e859ee62afa66ad48d15b602bc058879919aa02bc55d83ad01561e646e48e848c23204c3084e85850608d484e429990d220543f287e3119a232c01f831d0bce16ec1ae801517da01fc481818917f20a626e4d48d00b601740408083010a016472795df0ef602bc0588adb1b921eac66a4dc980b601740408083010a016472795df0ef6372455f4e5b8a06153224ec0af015a10fc24e4e51821a4d7a727c8e3155d39263bc935f073138ce41883429c4b41a445182e3226d37fe5d9941f2d6d37de4768c190c6610242038a4d26b115165cf85450f222ec26f4d1a50ded1c1e0ed8707265e4ff26f3c3c32789375e32c8b949b23364435686ab12c1364647788eb081a202c4b04d8d86aa01fa6c2c6172791360642987d09a5f04dc09d867100ad22ae0f193c50c2e3a7c4698f551155346649391e51a3134964938dde9a33249c8f88e31002933fe3908719122a204c67ac6a716fd33c64918cdc99db38c4997891299ab420c56b4ccd8f5a47d2665c849114932ce5658251159d13863d1854889bf137c2704c9f80fa01e43694c9d97d216ac2da8c83a2aa190a63fcab9236a3cb263ec37918db238c1174c678cc22bf260ec0310029300e5a283a7162d15ae2fd86d70de90036337856b0ae614c40064bff89ba160a54ed60b03ae058423481ba952b2a545d88a6717663b0c6c44a95ab122e7a546c6db2971294e29185db0bc21a12526c71f22cd28d638d896112ba26a44a184dd1fee1f5c42382ba940f252c4ae8987128613748aa49c5820a0e7413189c50029273ea8d9509072d27163368d66931305dc0bd811e8d131ff4344486f90de1f9416193d4928f14fc40093cb11d524563538b828a1f1864287857282a34a7c0a848c793ba160c99048bb83960eac08e48b783b6486a443c7e50fd217bc2cd47f987ea33c495f832b0ee51f361fa847908ee00523e5d0b71c2d1f1e07180d48f431e8419e88091a951dd65c2884317051dbe34e92c68ebb2d743508b688e9747e45d34727974a2ebc4208baa8da34fe45d2465f976a580ca5293bd05ee41a45ea8a5f17662e9c9678d89049e200438c877d1d46228c4768d7926c9130e0828f2d23da332c261461190d21f922fec4fd0e8115de07280d4814f029c26645458e563b843bf8109174d0f2623883bd03c6587c26882fb06be44a448a43a1889a3dd21bfc25d12ca457484b427b8f5e322a12fc80517c103fe00b82ff163a097c59795211632005c13d837f0ca62c745918b2f16322c7c57f95212b5a2abc5178a730a3614e41d08b2b0f4a242c58e8b2f163256b441f8773046a443493c80ff126a37fc6c843a18cc61e8c1a08603288a4d2c64e88511a4a44942a2921f1ea50dfe59780ef0206242c925883f046a1dcc954837f0ef23df429c874b29b109ee33686490cda193413d8b2b0f4a3ae213dc0ef0dd22bfc58e81112b5a2abc53983411216492c2529125109e47141d0425f802e0bfc13d866d274e193432488870a6e448c8208a15165a2ca412f92a91656398c1ff92c12a150bfe3378bd284f72c8c0078b21002e04445578a2f163e198c43288df165a155c1c08d031c8a2ca207fc0170aee2c8413d866d0d82193407f86490d26040c29c853729e6005446f953d0da208cc43283f484f715dc59083c9165e2c7458c9521107e005cad68b2311be2c9413d8b2705fe0e1c0778111155e)) (q (ReplayFast.packedGroup 6 0x204041808500b2393caef83a3046a24946ae846b1e96360c9e3415780b601740408083010a016472795df2bca1c6c1d1823501f22acc4d98ab706c62b7446e86291b3102c60578ad71366016c02e80810106021402c8e4f2bbe0e8c11a80f9156602c47a593c7107e055c55d8185156e2b746378adf087a4d4a0c2c1571576016c02e80810106021402c8e4f2bbe0e8c11a80b11e964f1c41f80f91f9e02bc56b823b155609b49fd8e7308362abc1fd818522f109b602d805d0102020c04280591c9e577c1d1823501623d2c9e3883f01f23874901826c82af26cc1d18235016203e47e78ab31bf652f4659864b156d02c60578ad710d202c455d836d154e2b7a058c3a3046a03e455989b301622adc56e8c6f15be10f49aa40b184762aac3d6835b0e163dc443483a304aa0964b22807f299e4d340ab846903a64a7c0dd40af80b601740408083010a016472795df015e02c4453880107912a9e1d1823501f22acc4d980af015a246c21e84a518de2aec2358ab692e737ec55b48fb8f0a3002420cd0f11d90e8e5698aa7108237cc5638973157e03e4559823b155602ac058865d07462b2c9bf93a10a3620fc2a5879d15ae45f447d890b15bd2b4e4b98abf0cd20e8c6a34a1f8c2e0052420c973157e19744204371924e0dc247dc43d04762aac8538da915752106040808300b6021402c805d1e9637cc56380f91566210456b88fb15a62b7c0e08ab7199610f421f8a1f1575332e07c8ab31be62b1c4208ad715a62b7c0e08ab706c625cc55f878b016202ac4d98f110a952b4e4208ad71be62b1c11d8aab010a020c040805d00b2016c1b68abb125e287c21e8c2715a6242c41f91f510263354aef4a1f92e637cc563823b1556429c1ad8055055e0f0455748fb8102020c02d808500b201747a5884115ae25cc55f823b15561ecc50f484192e62afc3c589b31be62b1c05780ad20d2332c41f884115be2b4c68c891b11f62aea6f9c973157e198c66a8acb016202b437e86b111be2b6a66accd512e725cc567823b185e2aaa6bfc36d15bd31163db861f1be63b4c0d2835b10ee00540ed8d7f1eaa1c4a4b9c97315763114563836d1b3202b405886591e250db607c8ab31366112c1b64c4595763a6462241c1924607046fa88770ba53a6607c8ab3136602bc05684a51b5310f422592dd15bd351e74c8aae988b2b5c3c28abb01f22acc05780b1196610f42258adf1c8622924b9c0af016225cc55b8c4515ae1e14452883f10922b7c235891a988b0f246228aae99370d6c6a34c4584762aac1ad87b7010a020c040805d00b2016c47183c12bbe0aa43bf820d18321fb40d295f292e708ec55580ad016225cc56d8c9b15ae1edc622892f2075311611d8aab06b603e455980850106020402e805900b62abc1e08c450552577c106877f18321fb404491f5107e21ac5ea8ade993702bc0588785155e229c4008e9892e702bc04280830102017402c80b100b6326c46f95df0efe25cc56b88a5107e21244898ade92e7016c02e80810106021402c8c9b01f22acc11d8aab015a02c46268ac70cb21bf434d869d158636644b98455184e579264dc92b12422b5c64d8ade9a8f0f1c5f84c9b815e02c464d4ccb815e02c43c58cca996726cc1b64c9b90921e144524c4b82ae01fa531c3c7211526e607796c281f32abc11d8aab010a020c040805d00b2016c65980f913722aec04d8abf11c6287e1d195de937303e44d980af015a326c25240f99d3232cc66a8aa7196626cc05580850106020402e80ad00b2016c29e89b91e961dfc08f811d017a03e24dcc23b15560edc12d8e170f5e42e207cc0810106016c042805900ba08ec55580ef268a3d2c1bd8a63143e03e4625897b12fe08d44c98fc51372323c291800b09b608543a043a3815602c428183a2996732cc3308aa699674154ad149b3955e26cc5638ea51d95326e21e910093670e7c11d8aab13662acc1d483a5155e2a9c55d81e319360d6c49790a71bce10f498e861d08ea2b7c3898a498b9a36a448544758c3a24bc9dd8475002a1c4c2e68a48993708ec555809b157e2b5c3ce80850106020402e805900b6238456d88e31d4e577a4d9c9b3073e02bc0589055154e0ebc5578abb1a8e326c56b8cb31149326e6a3823b155624bc66e88e115be2b6c65f8c9a9aa321cc6a84cbf925e0d6c485843d197e4a3c26781db07fe4cbc4768089192f1ecc64b4c9b925e08ec5558cdd15be238456d835b1a8e242c21e928f099e18741ff8c9b11a1351e11d8aab107e351c56b835b1da62afc02a8ec10ef61e2c67e8ace9d8308ec5558d4715ae20fc7698abf010a020c040805d00b2016c84c88e30a06577a6a3c83f1d822b7c6598d469d83249c7754d47907e08ec55580ab01622124567825b0ef2322c28d87af0a962afa659c23b15561e443c28cb299ab2afc3cb8d46936726cc55d83af074a2a9c82a8ab2936726cc32e8abe936708ec55589b315660ea4557809b154d26ce11d8aab0cc22a9c0288d72847726cc1d88aa7075a2aec1d38ab3155e08ec040808300b6021402c805d19aa3d2c8809363087a238456d890b109257cc56b8d858cda36124d9c0810106016c042805900ba33547a5878d015e02ac0568283046a090455989b3154e3bfc55d84a5087a3b041ce4eff8102020c02d808500b2017466a8f4b015e) (ReplayFast.packedGroup 6 0x55c04d8b0d047636244758b131ee600ba11dc6b11fb22c2a0abc09b161a044458792ed0e3208ec0078b170a7e21745898157006e0164586800f162e14fc5898a2b11de23ac17687ed005e5254897819916061024acc423b80b228ac140418580b2026c4718b0d030a2c0451583c3047623841bc8c7d162a0834aeb88f905f20a0c0078b17051a2c3c97687190a7e1cfc8d18741162600bc27e8de710ba1f94585883f1cde4ada146c09b1602061447183c30476238458a83790506003c58b88f92bae0834586828d24222c443f28e9b107e21fc5ea8015050e564a146c09b0ef614c4726428380b2026c5868a2b02220a0658495771b120e0211dc8e30136035c07380e311c22c5411d918f161108ee04d88e1162a2c340078b1704765714589853f1fb22c3a136c61f279108ee58a8b0d16161ac46c48b1311d600bc3f688c510de48b400a9271153a0a920c2d31d013610ac58a83ff11de1a6c3588b0b03c618649d741578d361ac4585808783c654aa01ecf3b002900ee0178e2280731e746a6403784762a4c1368a6b006e29fc1d783a3151629cc4718a8f007a3f645414037830a09b45358661010e29bc0ab8aa304762a4c01d8037007200f45418531271629dc1d492930716046c08e8a7b14e610f406b81bd082e0f041bc828d099909b611d8a9305fe2a0c0c2803d8cba00dc01e83c8810f021c3cc81848133380c045c8752669021e11d8a93010e0e9c1d883ad14ee29ac53993c314fd021e539805907b229dc01b803b0502083414182e304762a4c0438039142e022c53f83b511c22a7c9e187db14d6046c08e80dd01ae0de41ff931d11de168c358894b2069022e0ab8aa3011629ec01b803b04762a4c01e8d6b088a2a6c485883f1fa209b4541408b80b20f6453b803700760a04106828305c6055c551823b1526022c0438039142e138488087db14d6046c08e80dd11c22a7c24e8a7f1176125c24d890d11da23bc8c985b70131127620b849c89c308ec549803b006e119423b847914fe00546b58539153621d40fe449d876a46ec97c900308ca0de41cb826123d6042a1ecc03700760a04141833304de055c551823b152600e41bd929307120e2c53d8a7311b610f42258a7f082e0f64541849d0cb21f6c54583c32361127611d8a9314f629fc29888e3151e105c50b88e107ea2a7caa8805d066e1de43bb883f0f562a6c6c488010d76389447643d9806e00f4136c65d07b213820abc00f150e18a4539849d11ea259c537826d14ee08ec54981571516439454d879f074e00ec01b80391ad60e2c53f843d215d055e53981570cb2259c537826d14ee0e9c539849d001e2a1c314803b006e1e64140863d0e7623844758a9e84db29cc11d8a930c962a0c7ec8a8b13722a3c0078a8713661eac54d8e3704d926ce11d8a9313722a3c7ec89b3151526e629890190f4e22143bb93572c39192e539849d001e2a1c314864a92cf29cc11d8a9312ce26e47ec8a8a937308ec54988e3151e259c3d789b39f1e2a5c0078a8711c249b454f49738cde19224b3c49d001e2a1c31488f59506192e32e83d90c7912760078a870d4e09b21ecc50302ad0f263cb8fda877f155c62f43a3806e00e43338f4486db0efc664426d91c22a7a11dc03b007a38140c2ca7302af238c54740f989ba272c4da85070fee160a058c0590dc21b8c904919305da1a9c3148969179227344da80f900ce10340bd81710162190c345865d09ba160c686850681f301644c18629193902c602c82ed0c5218f431f85b502f62fa489b80b10dc61b845e440b18d0e0f6448640af96ae464c5a540ad88fe0fd416483f702a601fc055891711ea11fc71d815d02a629443f18917123e21ac0da80a3015a173c6718626815b13ac32940ab85a20b240ae81530b1e01fa042c0a101461f3495f40838f6e47d2040c8011715017635c8f00804b0164012904b009d016e02c8025006e259a02cc0b1158e016c02e80810106021402c8e4f2bbe02bc3bf8acf0f2e2afc4d980ab015a14c432c86490ca619bc4dc40b180b601740408083010a016472795df015e1e4456b877f159e1e5c55f823b155602c456d80f915760d6c4978c451da6069456f883f10ea1fb40ed884081f3016c02e80810106021402c8e4f2bbe02bc3c88e9915ad02c602d805d0102020c04280591c9e577c0578797157e1e4456b861f074608ec555877f159e095412c877b01f224a46268abb02ae232c40a882b1cee02c40c289130ff1061602d805d0102020c04280591c9e577c057879115ae24a411d8aab0f2e2afc6268abb074608d407c8ab3136625ca058c0f9156626cc1ff92fd0161055e02d805d0102020c04280591c9e577c057879115ae1dfc56788711afd02c624e8ab6815f0e8c11d8aab046a26cc02d805d0102020c0428059016257940c28d49159e095412c836d1576055c07c8ab3015e10f41c580ef155e0a5c32940af87920e8c11d8aab046a016c02e80810106021402c8e4f2bbe02c4af281851a922b3c12a8259015e2b5c0ab802f1a1a09b441f887310ea2424607943f0aea19e4abd8ac284db016c02e80810106021402c8e4f2bbe343434d823b15561eb41d1825524122b0ca678bfa830b02bc56b80b102ae2b7c0c28abb196610f41368871154d09b61d189b3297a0ffc07c8fcf07e9061656f805b00ba))) (q (q (ReplayFast.packedGroup 6 0x4c744718121124e0a94b0184971cb23c82090c8e103c619bc04d83c3030a0a0a057c00d03c619bc30c870f02ae08fc00681e30c32308c337809b0222172447187bb2a5e125a006c66f047e055c04d853d11c2003409083ff263a105c21484270b4602bc3958bd3006e155c4778b8714b62e4c5ab8ba5040218a432c83631e7e237431e82690e4a02f478640af87fe04441a680af06c608ac298836307fe155c4778b8717262e74314865907c2293488280c914163b5c43d8dd514b10d36716855711de02bc5c38ba5173a0d8c111426991de0e2458a8241174908ae2ab94ef11de2e1c5ce82238c523bf2090c00d11c219bc11f815701360f0c090822306f225cc29885290a5a038c471822b0247048c326422ba5de146c03d826904560cc60eb8103027d08ae03d801b002a4a7476f811729de0d8c11594af059a1fac2e0949684d3193428d81110206454400a8f3b253a125a111c12100fa026c1118c6c8457235c69f94548447081c111812100f60034337823f02ae026c0888649199e45945e9851b003600541fd84970a3611cc115891b11ae5154a3d883f205908ae239891b0456220cb58403d924a4a8c01e4129a8864fd2090c97304d204a4470866f047e055c04d83c30a3614c4294852d0662077403f864d0242285410f837886630f0c08888e3092e1934081801508ce13442668353126108be699822e825319bc04d83c30c92333c04e864d0a5a00544718f3b08e6145c3128573025213341a69129123509a6337809b0abe07740eb807f04d21924198852d007909a604d8269066325cc298855884d3075c11f815701360f0c08887ab0f620d6413484cf099200544b984670a36125a134c35902ae075c11f809b022212e44b988af0f621eac28d852d092e00542b282c104d20cc22afc8e10cde0f0c4b985290a5a157c09d813f0282040c073801500fe0d3410f84cd09ae51d423988b91261156647187ba801b003498e866f093a1922270c07f01ce31f224ec00f047e055c04d81110a3614c447184970d2e1272006c00d11c2003c337823f02ae026c1e1811100fa1384498935b082e15bc28d85310ab104ee0718a15027515be03d8651288e3be48d544e180fa19bcb5f861b09c2105c34b849d0ad21724aa144e19c5a08fc0ab809b09c11566471849689c3186cb5f800f0cde044447184970a3615a42de9480892f016401b92ef1d8a08ac1b18bd51b4a1154064915b0bca001c784422b96a22d3c8c68b028193016401b836317aa369422a8f212222456c2f28f090126032406289a911ba384c1f582df1f390036470866f092e15bc00681210c9900360eb852d002a0d4c29485310a365afc27081dd001e19bc11f809b0786003498e807f06f24b4c10f822b022e2854977813d0ab2233c41f8bd51d89003627081dd0cde186c3268129001a16f42e494308adf5afc270866f0ade186c2b881290c9d15be0ee866f07864c7436a807f0c960de410f864f02523be450a8ee70add192e33781210c9d13860eb8973093b105c294852d002a119c94e83f5059603aa24bc1d7001e23841e1893112e614b424e8497002912760ab88e103ae003c11f81bd02221244298852d002a0c1c4718059006e2a54a6d80e92c06197c32c86df06c611543688d171ae232a465e900b1fd5125e20b94d088570c7488943e191ba23bcb544089811223aa1ecc8ef16ad0f2601b901b1c1a3c9a17cc6a717090a965c48bb317620a368cd8b9e83470f8c1f5817103450a0621e89071ece133211fc281001e08fcae283c8850308fc33888e116860f0c14088ef07fe078c04d828d193e0be49e482a485f3187c382935a851b0a0411f867103c623845a190bd05490a064708b43052208fc33881e30d3642f400783c8847f2ce44708b4301362c042488d3d047e2d041f08d16847f016459c86591466044444a8381166e003c5a28d1711de0f7c4718b3b101608fa100c6291aa9055e3378157074e0a0404d83c305f20f641008b37051a23841d38b39168610ac68b423f80b200dc1768895146614f459d8ee51ee62cf4a20823f238a4bca215c7ed11c63b9421583772bae04ec3f28103265d10ae3b587d510de333c87b428d968223845a18d3d051908060ab83a705022ce424b8b41040210aa24bc89500b2055c1d38281167219645198111070210aa1ecc157074e0f64215c8e116850f660eb81bd02ae0e9c1408b390222558c1ec842b1681080671b82008857055c1d382812ac60a321ecc03700b2196437b86fd0bae17d4519853d112a0e0459b800f2d7e2d1436f8d1711de35c4176860713ce27a44b28be9060e05ec87b86450a5a34b217cc157074e10ac5a1828107fe34f4477428182ae0e9c17c892f05020f2633888e117a6238ca5243a38c321afc38742f982ae0e9c33888e11686078c3888cd90d360a965a0828d91c6362459d42818ce223840f1809b0786003c493828d0cfe0a04388428d924e3362136c7ed1c4508ee26b82fd26b5061664f935a82af026c0ab86550cb22c2c0f188e1162a08ec85e8b1304da061458b428383c61c42136c9270e2108ee0ab86550136196458588e103c60f0c136823b162e003c61189270503327c30c931d26b508ee04d81570caa1964585826d1626238458a818597a62c3c29f88e31619055e04d815711c22c520abc18511c6) (ReplayFast.packedGroup 6 0x41fc2684d7f934a127267fc18722a127f62af958a857f012423082bf023d263e5b383a51681060e2998e20827304e40c180d48f934b8c5c6452f874626c215fc97d092d09f629786150ae106be0d781b5027d09e63f7958684ef2124b114271931e2e241d6808f089e471415f890d1216129425088e9035620fc13c838b070e08d413b824104e223645c0873f25522dfa13cc3ad1712113c9188a43249e023c15f86b907c225dc1a689d3238a128420283a3094a0ccc485883f121a06ac4748b370f9241545779535023209f402482790c7635fc5b6874511ba187c7e88b7f17021ec467f88ce8f9318d482a811915dd0afe1d6844f2462290c9278b21121a06ac8e284a1080a27d41f0897705ee268c252890b011a23ac4fe8b371b06235c46d876b20aa2bbca9a827904ea080c3e482be9b07290c1f0897700d628141a689d3074620fc44a863f1afe442c84d88dc9aff2364060896301be002c0fd81f52a6a4e6413e8b6d0a461d946bacfd1170127f61d684a525ea0e2c1c3876b04ea0d9c31f811d01bd27d635c88eb101635ba4c7c3ad249e1ba45c48a431aea1b944b389fd13ea0cd4683844d131e27545c0923112161294035883f039e1ae47e888eb16da16c43d1901c9aeb493c5c48a431212406c2398b211aea01a47f78a831add35d65218ad31adf238c5bf4d6b8a5a00526aac65d170e1e646d58503166e0eb42488a43171229845ed92f5187e2b4c927835f18d627c43b589750dca19048d4915a9a9b015c6b948b7a7fa185c30e88b700291e56427849c8cb7196c28187949a8f012c4a984969a8711a49974d3389de34ca69fc34d096134ce29995229a5b03640164d1d892e343e4ce824a83b30764948813899b32a8c17b4cd597da4daa1d5c82b1205047e0e583ab11764d0408f4ccb821647b2664cc9d0b0532de3f78b608fe707240e187f29967029443b9366993f0f149d44c9d936a12721c8c39101a91206240900e98db11cc8364c2b86822bfa611ccc110ea4a0c00a4c018f3a32bc2d48d4a97f73b245974a93942e129454984a68b53070c50b40058f0a0014424922f121100166af878517f6310c0d6842913ca12744248ed12aaa23b4475817f05be16a433c834d000a16025fdc84911460c2c6a44be9909220c44514bd3814a0eeca0b8cb695bf2b7c00a4bcda3ce4a725e4d49b172d2b7e23c957895b72e7c9e38ba695af1ffc3fe82f695ab07240e1949905ed2b4e530924f05ed2b3e163807e9597145c24b4a298d0e1a146d28a28958f138417b4ac38a06306c39e82eb14ed2afe23982f68eb31d64703874095772c3c29f8b0c80b301646fb4ab780b23642559c059214128d602c8f06806f016401b8a34940f00dc02c8a06870301641c0468980b21a22557c03700b2458a555c03700b22b521bfc03700b20dfa151c03700b20a8a553c03700b2584a552c03700b253e2551c059006e57d24a2c03700b2251254fc059006e566254ec0592b392a6e01b80592b4d276601b805913b115b602c856c952f01646b74a93806e4cfa547c03700b24b9245ac05911692a2e01b9388950f00dc02c92728f7f00dc02c87be950700dc02c916e822b00dc02c8114871f00dc02c838e94ff016401b8e1a94f700dc02c90da945301645144a7780b24d62539c0372db929be01b80591f7d29ae02c8c2a8517016414547f3806e01643f9495b80b2256a52cc0591e9d285e01b80591f65272e01b8d429367016401b935083cb00dc02c81e48d7b016435e497380b244da1a3c037068d25a601b90f492cf016401b901692cb00dc02c95ce92c3016401b95b292bf016401b92f692bb016401b930a88a7016401b8452929b00dc877494b806e01648ae4949806e01647bb417380b205ca4a3c059006e41e24a1c05925d524fe02c92e8927700dc02c927a8167016405948f980b200dc71e462f806e18ba47ac0372145231601b90c2805b00dc02c802c896300dc25848af80b23da2441c0591f5521be01b805920b91f5602c90b4882b00dc02c84148f7700dc7e0476b806e3d7a382c0591ec91a5e01b8fc48cff016401b8fa08cbf00dc02c90088c97016401b8f188c4b00dc02c8fea8bcb00dc802456f806e3bb22b4c0371e1d159601b80591e11157e01b89488ab300dc49f4517806e250a270c0371275127601b80591791125e01b805912d111ce02c803712c910a601b80591299109e01b805912bd024e01b805901250f8602c894a874701644b0406b80b201aa1afc05912b90d3602c8be885ef016468e42a580b22f32141cb0f161a14fc5894281a7b623aa134d6711e922c3211fc65d16e10616908818484570614011c02311d506165ce96a917ca1d020abc8d126e60d72094d0fb174d04863db856881631ebc55240af91d60bdc40093bc801b0bfc00681e30cde02bc1d1931d093a38e2057c3c3001a571447081e30cde026c05784170242249c058869b193e238c3dd82a527a604a4729835f099a10f4234890b002a20fca49955c816300340f1866f0162186438740b1801a23841e195c5015e105c090892707a6078c04d88e3054a53842fa8157030a242c36880b11886251c5cb40b1806e295c5898b8517462e6ca2080b0830b4bbc14089071aea2e6a0abc4170786527c4869527087a1384b5783f4815f0034470866f047e055c04d8111015e)) (q (ReplayFast.packedGroup 6 0xec41d683a715de2d7459b91bb1c862dfc590849916120ec41d38b37073e239c2ab8b7d0cb21e644ab89a10a062db4475873109fa202c017880d1d522e145778a43169632f417b89cb03de3dcc63f4499964235bc590839f09321dec3cb877f16da2e045ed8b3718bb385c7a9934497b70e941d48b5d01362bba24ccb7d0cb2239c2ab8b2114862f6c86988eb1002202c477839f07fe103424c89a100d6140c4f68de897b7239c2ab8b5d11d620045c2880b101a2df432c92d11706239c2ab8b21073e290c47783ff13421cc42818b6d01362bbc1d48b3723c64cf45c08b8923ae21746d08df7153e2a0e0bb86fc934318f432280d728ce3d8a48ace352ab5219e38c885d153d124e1ad93c4842307045c44173874a290c3c8880102e6219c123836525c630647208211070a11241518f0f081a124c1a685ad114d0c6e224849c82e71e444008b8102e6228c48a907d1b1216bc18d4915874a3d441b28a7f221a10f42498b891a8239145c141738f220e9440081730bb2229c4338a7f087a124c48a8f8a90cf362435c831b94861e4440088ed08160e946c4817f0636447c1a6899b10ce30644d0824d070a124c22488a31e12229a4d0c7911002385468285d902e50c6e3c8880111b23624476873f02fe31720b9c791148605cc1d2837b09222004714840d0816268418d958d17b629fc54188d918ba1cfa541c3a5070a456c5419173092d29fe7a88365070926864008d0324223b1c38d88470b660bdc4d189dd14821f5c0f982ba863736243c883a51c52102c2068801063623641b2873f1d46219e0b68a768637200488f886714fe28245078449069a26841c2831b1ea209327d9c8010f221c6c6e44c5d85d220043c88a4311b207d41b38a7b0e793016991800c8fef05ec4b947339a2e2df22c2ccff07e915860f88d1c8a43445c602848089d3290c17583e112ee0d344f482f713ba1cec39c872b11ce317439987f7170a29dc3b5826f0c7a190446e869b0d62497c0608f7509c20444826805316da19ac30f8f73170213a428d85210ae2334c2c2892f0ac116165ae870d124609c2274c4e91922177c2c24fad8e4a145a7d5c77f16fd35561d289f5a0aa2cda2a0c9f516410f3e32e866116da003457741f7a28a10341d28491170a0ba439588e714860bdc0fb88db0ed607c41c2910d087a2e2496e925f23023a120fbca43081a0ba42a083cf14ee0d940fb45418e7615021e7c26f14860ba4206835f164210145a5849106f62e141ff820d11ce23ac358925f0e6a190406b81c106f20f3c1bd81111f5635545b6473589fa1cd447a88dc9f5718ec9718e2d170107de0fb88dc9f4319c47a14f9d96422d7417487911f1a2db4400863306f6290c0068aef0cc256e402e82f712e60d8c46e87352c4e25327c6c8010f2218cc1068a430cba491c4768503187634441ff82e90c7a530c06b871f0e3a2c8453b802d06f205b406c8b5d07862bba7bbc40502da23ba7bac6412986037a7b4c3c701c204da7b2c7a710f602c49d0877108fe09548374f5f90ea4aa27aed64705a93d4e1c990b89e9f1e9c298810d0216142cb3084f09e931fa43f293f10bde3b327a3c21d0f524a1a7a2c869119d3cee6d083df12893cd61678014879336841e44f2f86b6133c62891f5036621d2793c6a11aed37d638c8c8f0b4234722b4ce0d0dea23ac47785690b62250a2e9d2a31bea174a3a8cae30ea13c66584800f162d3c4e124844707093c463538a430d720d32787cf0f11d90866224821909413c3e4008f0d96fe390e4718b20985b127c0cf84a694db185c30e892f252e4c7462881b303c2025c536464f8cd6193a2fcc49706ce0fbe4be80f685230904925416d875a1ac43cf8341185a0c6c721816d093e40bc25283ef11d210141a682911aca34144c589e9107e17643028f0d238a476435391b7169505b61d683411c861e7c18d8c2d0d62239c2ab869b02da40fc8628d6505ee0d342fa88e9131627a425381bd033e073c3538f0f0bf22db4335870e9e1f11cc18b8f070c09390e20694f682db10f43cf83ad06360d04616816d089e390c8ec431b900e45aa0b6c31b087a2454239816d05ed2456473884b109e21149e591d91c8a24521f7c6b1075a1e7c1a0849f11d2359468285d90b5e1294892902f0d4e290c1f7834d06be19744c589751e1a06fc10c88db06ce23d406f91b89e1b0d043cf81cf1e120c647834f09912e1764476847308160bda783c3b11f193c060f183b9082e1194268892f2755193e29887ab1aae36fc085864e9dff2bbc5a583a908aa0d8c77ed153155d3bb61d2844b21a230fa775c09313611a962bc86a50d093a861e38ea09dcf0ed430e8617282e4a3a772d2af0d9508e656e8239019122fe26688bf09a13b7e3bf921f230a3062768c6b51fad3b2e12e909f08e53b2619f94b0817b02f41c34be380fa2f8a760c7e5251623426c2cd850029007600e8a149d4f140c3cd8ec69d4b00ac01386429d37160c8aa4e99926e00520a6c0bf02de053269ac06b1a693966204864a9c9f1a746b141ed831607b271ec15d07ed38e612e901b093938961298c389c4303642704e1b9726155c6f84d699ad22eba6f9cdf3039d381e4a582f69bef314c239925c9be7109c4c64da980d627b26b4cb930aae35a46bb4d99864a44aa45dc0491175364628d8c909b07) (q (ReplayFast.packedGroup 6 0x10f42358c6f169511d614e8b85125e07446e58b88868f07445c48eff053a2e1449781d1171231145b68ea911c62dfc38c8775053a2e1449781d119da2e220e8c29d170a24bc75481d1166e3b9c1a3835b0dfe4ff4469898b0f5a1c249788b81087a07846138c7317050d1e6b78ea903a22cdc31a829d0dd2255c5b684750bee2bbc5848a430a060d1c6d586412986413406c89e713d225341a68d1105d61d0231ac635053a2e141ad88891aa216ce5c088e31f55074614e8b85125e074441f890b17aa10f45a584170e1218d42d9470986b60f04267463596121e646b745b383a220fc5ea8b4b082e3aa414e8b85121610f449786ff161218d42d981db15de0f0c26846ff878232fa2d9c29d170a074441f890b08b6242437f892f0dd216cc5b6861f0c6a076c6104635a65e21d472145b38cd201247fe896683a30a745c2892f1d52016424886e914862f6c0e8898b1bce2bbc31a83d31aaa17d430f8b6d00aa19a45368b090092423c2a5851b0b661fb445b93b5037a1c24844811c8b6723ac47685b302fe25cc1748bf89aab3aa402c8bdb053a2e14374898b1bce18d41e98aef125e124446993fd0fda23ac4768d551add390e5c08ded170535560bf8a431aaa0ba435c89729aab05fc5218c190e8a2e042d987ab0f5a25cc5b68b0917f30b94771498b87fe4c74476861d0fda4ff20e8c1d1053a2e141ad8d5500ae0d4c1ac8ea900b224bc37486170c3a005498e807f03b643f431a815317f1074614e8b851aaa2db41ad8b0906663aa402c8bdb0dfe24bc24886e9148655fc57786691dc601247838235047a09045578b81070604748ff92a9037a05d45bf871303a2084c34d898b11d635d6405834c9aab0a745c2835b16120d4c1ac8bdb125e187c3358fd10e2a2e040f081db1bda01fc00a8b830b1614b42f94bdb853a2e14444835b16121e8c3c68d7516d922263bd829d170a24bc4698e611c3e4c745b68de70f4601545368b088dff3aa414e8b8508ba24340d5890b107e066402c915b1e420e2c46c8b4b046a222437f801508ce0b3c8fd4889921620fc5c18c2717023f449548b6d0eeb2dfc0178d108dff3aa414e8b8508ba243430b957f15de02940d580591e422d2c20b838b121620fc4978f8b17020904584835b25e222dc0f08c72853b3aa402c849111122e247218b81053a3c3c59b8d5516961dd45ed843d08ce11a448680151ea606ac37f4f538dd222245c48f0f166e2f6c21e8f529f1703cc37f4f53a47e2aba6aacf0f166e3aa44448b8900b2290c22a836318d6456c4d04775912a290c5c187750fe2398c6819343114205fc17285af12e52f6e4448b891d520a7478788951aaa2db44718bda9e1f3c3c6468b4a9e1f3aa44448b8900b2390c5c08f0f1216243441f8f5312ae2db40fe8e1722022c2457780490fb654d20fed36103f93d4e4448b891d52390c5c08f0f20ce3d463748aae853b2254471829c9e1f0ed4521843d08b2546c62a89a10ba2574a721c8891712390c7544f0984823ea44b34eff970238c649390ff1c623bfc4894889911235ba77fc8850029222675484911dfe2e0ca818d25166e2e0444488011f3a23b277fc7911486398c698871b242234340bf82e91d460bdc7d9897309fa0da44e54ea991c22e1a6aacb851aaa2e04721c53f1add3556374866b1aaa0034298946d17ad355659b800d15de0ea431a49578dd20ed47ec8b811c8632344ab8b4b170a310c22b8d549c8719ac6e2d165282d255e7738fd917020ed41ca8c55191a4a3c11a810d169601f46ea8dc517061ba44ab8c271b4e31c422c85e112cd371603d932f102e4edc9fe858b063e00526aacc4310921e1421e845912120e54668c967046a3ea24abd06724322e143278b808c6b2d2c77f836322210d1e23a8635068e11c45c44347887a012402c83472a6a243231ac7a3076a0e5462a823501de37148ff820d01ae18d468d8378868f01243d1862d0c56236c2488059148610f42328c6b12162d2c4d08fc32016125c1a385171dc607c478345f7961212645b687a30bee235c55c8105046a380c3298e7d0a361d945c045f789322db423a85f70c7a140c6b745f78932015c4738d730aad1266827936288eb19644ab8b7c879f199c4c485f6849f11d498e405989322c841cf824f166e0e941d483a716ba2bbc584800d079e078c5b68cd1170a429c1ad92f111c64c745bf861d08ea1e5c02c8b8899a3093c59b83a915de2c841d28b5d001a2db43ce8e4317b738a45bf424f89322c845ed8957049e35ba4d0d06708e629aa4abc65d0cc22db46028aee849f2f6c4ab8b4b09322c844d083b11612093c5c2892f06b63b9c66e8b8900b21dec3bf88d31aa22e0202ccb0906b61264497895716962c841cf8a43197e3b4c46988d116da1eb43f68dab00b22e0265fc83f197d093e584872b148622543c888011b121ae435d824f00b218cc5c08a4d1c2e29dc23790cd1f3602c45b649a193422bba5edc49916ba0ebc6aa8aee92af2c846b78b210932255c1e9839f14862f6c57783af07522d7459b841708ca004c5c08ea9170a24bc6684ea98e321dfcae188011b12222447686bb05d225ca5edcb210932255c4d08b37074a2f6c5ae8b6d03c6105c3cb92f1170a38a64008f8d1f35268682a849892af2c241d883ad074e2bbc5ae8f01166d12661cf84991612) (ReplayFast.packedGroup 6 0x1964781804116ba290c0e88b811572440411a843d09024f1c250849f243e17440e181c9061e2afa640c04116ba2c845c483a5166e07445c084bd8e322ae4082823509792c2659084e91d5122a615e81a289d3044400c8b7d0cb201045ae8a4324be102c20688eb10160d7c4ba84e90c7a0fa432244e9964204446c4801916fa01045ae88eb09d22c241e2840b14861034405806b13da0bdc5c2865909e6140c27e8b6d1bd201443db81bd190207bc33788a902753206475880b0ed6442c1c7863e89d301045ae840b14861034405806b13da0d7c4a9805900322df432c8799050a083c27442859f4e37a4026849b050902b671d83f707ea02b405594a70fc52fe648e85d297e31e946114bd788d639122b7c56f146a1bea254c4a903452e0e17f8b6c95a724848878c8727b92b1612d91d5282e482a4fbcc8523a901060208b2093e324fc46e49498ec61d9c39185228fbb109c4fb4651a9aa0d0a2fbc317128916ce3f19299119d027604e8a14887f406c79d41e590960792207c0f11291084622d8c8081130bb44de89e713fe103c033817b02ee17dc407404191c22e1c0208b851ade006421f4041842216cc5c08041166e02245c1801916fa00f45c48e6f14ca19445a587dd107e21b4997829d17ae06d447186531b222dfa3eec03d171223840208b3700322df47378211170229943288b4b0fba02245c1849116962e1c00c8b7d1486238c5bf855722ae345c47787ed12861f8c0b5858b0b2a221a3eec41701122e0c14e8e3b22622f5c16780ab158a054c6ed465184222e044708b8700322df45218cbd0fb917de32285031bd108460448b830bee2e148b880891706010459b88e1170e2e243aa8211169617dc5c280190ca21fb439946519ee621a401887e50fc60b440cd8265052e1de22fbc8e10bed01064708041170a17de00c8b870aae36246b7404193e20dec4708b8701122e0c00c91e30bee3dcc3288673008219224f8c8e101122e0c00c89f11712325401e89f5821a529c2b349f191c22e1c5c0801916fa29945218c8d169632f473687dd877e35ba3bac7ff207900f6492912700791cce2ab88ea80830ed429c853704c2098c9a680412b4102263e188e100322e1c92f88e30111194659b83b518f62e24ae39417087a0e64485883f0ca22e0c6138b810a724e6a328cb3718f62e24ae3843d076a4be45a5941726f61ccc5c088e1170e19446b747338a723922328c01916fa290c48686df0dba32f41df443f90021cca1dfc071153d09c60c3801a84230d8c22a805900322df45218da50dbe1b748888a8712bd074664b8019170e07445a58b7d042211c47229355170648145c2421180322e1c1df8b5c83a3595c8db888502e701dc00a401996423aa41088b37003207445ae81731add084621f88e1170e08444718fd916fe09c45b64211803207445ae8b0902da340c5c18f77169608445218b810ca22e248db94a7145a346c23d90bf0fba38ec8ba46519d922124300924f12162424ac68d3f218915068e284a4887f238421f8b8103a22d7400c8b8711c62dfc0b993a30a7e2cdc5a58b89076e46dcb088abc887f3f645b688e1170e35bc138c0191c5208465fc80188227293446e849706d6145a046c5c30d95006600c8f0c804b00bc9194019970a023459b811304221ba45218541087e2bbc00c8b810c9e2db42818797004a235c38d8641170603648f1869721b22c22012c08d166e2e1400c8b810c9e2db4089821103a22d742a0924f0e56356c688877509d2478c1078b088033044c10881d116ba15040468b37249e2c84395877f0e3209c428d802516da1dd46ad8d110ca21fb4274926f03de083c41f8b090ca6043408587e30b2a00649ff9338804b1c643bf843f15de044c10881d116ba15045c28059249e290c29e8d51120a2984569885d1a0e0092138c7190efe10fc5778113042207445ae8541170a01649278a431c0a16843288b6d1aa224145308ad310ba00964b2847304e2243401295348ca3356c68881f109d110fe04689f484232c845c2808d166e1954330865d15de2db455c81050c9e08d432890e71701044e64b8b86818b0434329408d96423aa40e88b5d074a2e145908bf1018a112c9278211081631ac61f89050dd2290c138854105ee0d344f889ad0dca02340894211894223b424f88ef243e3c4446240c583a22d741d28a4311c22e1c92782110a822d2c202843f06c6353c80583e504320bdc06294989aa3187c5c4892303a22d7433582111aa12fc60e88b5d0caa19745b6861f11c22e1c5f88b890422248c6a8c70d26662d2a5f8c65d16da07445ae866115de0e94374844b121630fc41f8fd11702341c55791c503561294148924b06662c2411a83c517e1339e3348ce699ff0c3c5574ceda35e4f1a66ec7cd197f33fc1fe4c9791c22c82625c3bd139d221eaf5888697f31e743c28b6d1fb22e025edc92f1cfe33524c5c35b192d255e790915301e20a9248cc78d277e1c8442e8ded184e369c0d68944911302ac3f146ff925e3b944818d7b17dd02ae16782c9015600542c59141189507460e88b20851f171c1474635925a2fb48c384cf03c2363223ad15b155d0d1e49689030e260784528429d88ce49da0e8c29d170a24bc754805903a22e2466e8b37068e2c2423a8b810f1a090431a8919286e20fc6308b828c6b))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7646e8f3f17ee18c427090f289db2bbc779436f93f613b401e81b516c20dbc0078b690eba23ac007801907a62da43ae8a3b1016203432c88ef10f325cc2c2c17b231d13b68d0803d16bd0dbe01e836e87e72e945a1927517390dbe0da91a1001e2d7c5b08b69168e1d74a8b8a4d0cb218f489e863f00ba442c27e8407071d06d68d081b48677309454e4327832e221a0dac86b036a0dbc19d832712350cee4358813036a1f8c17c833b001e286c48d83f309da00543a981b90f4a4aca1f9c86b1236204c0da87e305f200f42f69037020a194a17ccbfd01720b3c17c801486df204c4358913123a00f43f181b5001e246ca7a836f08f611fc1f983ed002a07ac2ca85ed0b16194c36688872586065a1b7c86b123610f4489891d007a003c471855714610cee3d8800f007a19bc19d85bb0bce4ad427690a50ea6238c544433b8cde233c18e82f106ba01442b885730a5a13b217cc5950bda09c650a8652836b204ca34416d80ee2394007847b04e20cec2c28ad5157a01dc17c9405191a0edc1b7891b191206d400a91cd0be2192449c866b0e8e05b4475474797562e745d78be51a610cee007827108f602945e78cdc85f309c417c833b10f246da19dc47b001e161456a8abd06de32240da93a500290be603b88e484e309c4655827108f60e7412d807707a6003c00c9405045246dc8e6883f0e8e249cb3e88eb28221ab4355833b05f233d470a95768e8f473403b9405001e006449c8c8d1646388c596427188f60e7411a8077001e00643a3820904a609c23a3cb8900ee36dc23d8397073a08d4abc8267148a0edca028747123620fc442941107fe2c9485f93c705661f4c5d04b8980ee11ec1cb839d064a0fd41b788e48b0b55e46768584948b070423d8397076e0e7412d8077001e00648db83f10aa300bc56343f1973a2e245d2427184e20ff43a381c1236e20fc6db92ef0ec62e9401d8b8c80ef01dc85f847b19020e7419282071c8e39dc1f88cbf04b648742a843f191c6325a03bc47b19020e7403b8209064a0fc4abc4077948a11ec1fe8c81073a01dc9c9825b0e8e246c744801480ef2914640847b07fa0e74007807704e2346c05290b104cd01de3a3807717f9346e23d839d1d9a46da522ca4503820ffc0079336997f099c655c871236d15463a9864d236e194c2a888771955320623d800f190232fc1fa4c81990211ec0078ced179f0ca48db416d85f255dc0b68bce99db55e416a807922a1320623d800f19da0b2c6404ceda79e09c2640c8e31902070464bca45001e006435394569903003c52291b7239a043400a887712723234007925f28ad318e00780190aae4242442c83f08f60e7411a8ecd10ee22146318ba484e30fd413883fc971320fc676488991121f925c3c0e101a92e162148a0e97070ebc57e4b818cc218f431f80dd14f52dfe5b58f9912152df636c8b6d8d3a35da5aecd8309a92a1e36e8a869697003c00c45a9839216a259bd125094a31ac12e8df2840f081c6c34b219afe0aea584c8f506bd0cee5828a3b16ce0cec81f897295df0b3c01882932cb92b7e34e8b5e87f336649cf83f88bd717ac38745cd8b9a16fc3f34ad5841232fc72348bb8362079a332c66511752b1e7118b229547028c0508ade9487427c71c46678afe15e456345ef9ca61fa43f292bf0bde1f3224dc8472a950e461a6920c83a3485c1af401980322c8209ac24b03f2002c694405984de1e341e88f92808304147a186530a6e4e0c796839d091204d41c8815d1db500660208b5d00322df424d8aef03960ebc33381d11486494c02c844d11c22e1c63c924d12fb11cc5518e0d20520bda02cc01916fa01045ae81d124a6126c5778059121a242c6358ad512fa2e1a56ac04116ba00645be81cb075e199c0e88a4321c6102c252830f15472584212cd71084925f60208b5d00322df40e583af0cce239c25284a1061e2a8c17289ab137a279c209806702f605fc37e889b0c0e339c1a2497991e225c405e80df02f6460a05ec0c1017923c64bc847320860c641c544e991b613a2462c6590c7e284c274c62d0ac9126e00c88e316fe23845c3855709d223ba02ccb2100b23aa216dc445118a126c4c1834d05b63ffa003cc6b06c60324003856484331c74292405980822d740e8844500322df402c840521c624320e8cb2103a235ba0fbd101209e12020e8cb2111c200645be804116ba074457781cb075e19643958b211712290c5c38557249e493462f8d8911de23ac7428b4b170a0864435806b236e27b459b8de903ee140c3cb8eb11ec618f21c3c8d7220d074600c8b7d16422c240e888f11d5107460e887970efe2db417f8b8083a32c8410c801916fa19640e888d711b2441447085568433202c75441d197122c2400c8b7d00822d7464081d1192e18ac31688db02222c8452182190942487c0e18ad506be0f944be8b4b01ee0e1c59b847b22010866088804116ba290c21e9101166e086468d835f12fa145c07b8389048e07c45c08d5b1705325e00c8b7d0cb201045ae924f03921acc5c384a1094e1bf421e889f222e2e120e8cc8100322df40208b5d0cb22c240888b211712290c78188dd03a22cdc8d18365192e111c68d8c8503923f9c35994c30dfa13f42ac84b09a3720347544c978cb23c0c250921f039232161af8a7b12ea3dd20e8c01916fa) (ReplayFast.packedGroup 6 0xce5a58c7f08e200ca63fcb4b18fe00ce6268921169600cc1358c1698ff11ac7cf927911be24848f88b4b189b508c60b4c4b90ca42ba623c0971ebd05963d58164988b09840b24c11914616c44524bf7a0c20052195cab9065644025fac1df0d861c3a1a4ce33069101860328060970f1e0c5c341858f860612065c8db01952fce35b8f3895df1eb45774bcf8a6e34ca506c62917e9222605c8888800b1fc400246d3acde2832349c0792c0119d633a86d2803719d400d41678cea059a2cfc6750b3d166e33a859a80331a4c00c4bc5a9520062075c0eb003105660ac80188b27164c00c46c78d8e0062347c68f003105560aa801882b7056c00c416182c200622c6c58d00311b1636280188d871b0c00c46c18d82006235fc6bf0031165e2cb80188b13162400c45998b3200622c8c59100312e2644a8bb4940f009c5034a498d4e57623acc5c5149115b638c875880c301842b64b8780164c620c2c72b030913061e284c095df0f047974ae38cea35a256ac6a71b2d2b1e47395cc936748544d94ab78cea386a54ec4071cb122ae49788aa81331eac04c41958cc256e2083c195020d29ee7708ec48d4b18a43524a778f463c1a538c3b119cd03e62da80f8948b1e8c8474287877231fa042c2870109283668593ac93f733c499e442d925a10b2144c7b5051102563d780948f131e2453849a7805629ea014c02914ed11b623692889187505c625427d8f5609f23e5c7af0f9522163d7965290d72494622475d876a56822aec3b70ab9063e7aa818e8e6724b4626470190e63b622dec5bd22111b363da94e28d330f0438041e98f4e07a234ac69d1be102ae16880aa86032fbc1804109836a0422285c50b21491a4643a89f88ccb1a4400c45fd8d2a00622f6cef717722c741d78ae510ca4b7a2f1c6990031003e58e83af15ca2ee482a800f00322c8c5948b2d164e2ee42f18e3f165d178e0b68a88801f2ca458e83af15ca2c9c5dc800f165e041472b8b1f0f16311c6dd458b8ca617a4671853a8ab71e143b144ed83f2269a242cf57175d0fb650a8b8686df0e541da83bb01850d1610d94b485e3043465a40cb8d0a1a2c0d380ca8527156c59641ef8b061a2a0dac86b05260d140f581b5178a060a0f5d2ad123506d643591a106de12441498345036a07bc4b5800f13f61b3448d8bfd01721f943f1888907da162c17c807f03d603940cb41b5868a0bc40f7826f09da27ec8d0836f036a2254596849117722c64593800f00322b1c2428a448ab71a845914485801e006448287c3164a10342058a2f04d6202c3bf8ab706be2834242836511ea29dc2fe44858efe2374789862f07b3091c7208e050bc6218a1a2c895036a46844fd836f09da07bc1ec826f0922003c00c84850aae1dfc4b785ed0eba156c4068b4d2cda2ce455b840506c60e944d8849f1e260d122f6d1a1036a27ec1b7849109da22541ec800f003212142ab871916ae19f45a1455ba34206d44fd836f092213b444a800f003212142ab877f12de388c3508c37101a202c62f840d069a27a42ea86291ac6469c54e4557971a2e94350962a890b2e745a78ebd18bd0f66248800f0032155c442832794b62d5c5c98b9d174a1c6431486591ac618f446e8b7909fa14141b583691cae1384a7e89e71bd10bc643591b683df07bc435891a83df07bc14993fe83df13b40da886b123607bc178801503720c9c2ad87bc864f21ac0f7829306de12440078327256a01f42dd9366864f21ac14987e285e313b4149836f092206d4435852d0bda17a43de87e7119e0bc465941ef90d6246c0f78327255a0a4c1b7849110d61f8cb2283d8864f21ac48d836f09221214435891b09da27ec8d0836f036a003c44a84810ba2194c2ab832687b3179c6594327887a03bc0828bf3064e2b541ec432789224fa408b92ef092225bc62f840108062e4c5ce8ba5162a53f4ad7866507221bf20f7c86b123610f448984ed052627ec8d0836f092206d4007801911861ef419381ef01721f943f182c70e6612042c5855700fe05ac2ad81050696045c62f8ad514b62e7457d84010c5218f431f80d914f52b562488ae318be53f42504733923612166e88484864f1ef448d843d0922003c2ad86491ba203bc33781eb002a155c36685f30b2a042ca7980cf090a0c9c5d28b1505222d0a193c5950b1623bc1ff832689db0a4c435800f0e6602e40188bfd269a13b48db914b1dad2af60718e4a8e670a4c0b1886b0fca003c3998dd5064a082403e92b51ee21eb451882649513003c00c950b148b30dc5914a31a386246a399c9fb23420dbc0da89e30e66003c442c55718be045a399c00f00322e7470d8b788527003c40c8733110a377c45c8293213a375460848858e66206440b87ed13f646841b781b510d62214007801914621d745ab862907e528c64728105001e2ae46ea87eb256a194a442c73318e605ac3f689fb23420dbc24881b5001e006444a8a451462221452d8b9d174a53f457d8bc1075e3b7c2ab8e1b1ada1bf4ad786d7072129163ae8b92946321ac21e891a910f039447248858e661fb48d0836f001e00643aed2331c462d32399c7ed13f6468400787330ba622e44358c73236e2ff40b587ed13f60dbc0da800f173a2d0c3ae84ed17491d761d28a5b001e006438c877f0e7e4b8c48d843d14fe46143ae836714f5)) (q (ReplayFast.packedGroup 6 0x3c0568b1f019a00cc2f687af00ee14c45db8b19002e3ed4077810307124cc465d40cd819a003c0568b1f00ee2d2c7c78c4c819b02b458f800f0f4e00cc2f680770a6226e43bb8b19046a0e240778e94815b2d2c05680330dd2003c0668b2b10e237345968a890aa22ff4b2b87a51de503360568b2900ee00cc58e800f0eaa2d2c5b686630f3a180c51786db0dae0334a228f1f154e126c4a7849713aa0a4c9428309009615e42dc854b09ea1492149c69f06e1033636b86030f3a198c51786290d3a237437e87c50fe502b63b4800e80ef00cc37480ad169601dc1498b2d1272003c6ef945680ef003c03b887b019a2c7c6ef8f8f0a621ebc76b8bb71b320d82066c8df164a1a545a54077815a01dc0198b1d1696237c5948b2b164a5a94a0c869d0936236439f81f51a6228bc06680c114250c26331860306125112066c65909fa2a3456540ad801e37345a5869d00662c7437481b5165223645968e2318be2a243fe87ff02da141c58c407791b62d2c36b80ad165606d4594857d00ed02b606680ad164a1ba45a588df052503360568b2516961b5c46d800f1aee1a1458f857d0f4e3e3c59440ad8bf62d2c36b88db11b200cc58e8791015a2f844538d05114207d419f85df0d0a3a8c44e40ad96961cac44a86d711b6003c3f695ab02c615d403bc69d0d09003e333845311b603d45918077036a2cac0078b2500662c7426c80cd11ce1f0c593877f04d628bc5a584db015a2f8414f873d114e16b420984a5094e34ac1ea80b30d4605ec50944138b5a070c37986f1093a1a144da8bfe815b136c22980f5164601dc0da8b2b001e2c940198b1d09b203344738b270efe09ac5178b4b1006201405681c9069a0e8c4e081c30392236c24e82a30e86229420986f30de241da056c0770fda114c0198b1d09b2033425284a7087a0f541ff80ad1635136e22980f5164601dc0da8b2b001e2c940198b1d164e1dfc1358a2f16960cfc19c83410dee200c44c889f0b524f1c64881fb0df6125c68e899506ce0a9426d856c8df703d45918b4b0db6196437d46f786820ce419f8b2317c21cf40fa8215132211cc0e186db0cb25aac37b889d8d4600a242ac0bd0a2d199e07a8b2300ee06d45958b4b0cb230c2229c00f04d6114a2e9c52313a6276c2ac82450851114e46e8629169503d6066891f10ca245a066c00f164a01dc0da8b2b165a466c5a54077801e2c940198b1d1696136406680f5165a01dc017845281eb2d2c3148b27001e13645948b4b185200cc58e80cd123a03d42e98b1a81eb0f4c2909278819b2ca45938b250efe09ac5178b2b1f6e56ac9e38be103e20a7c0308ff7182637746b282150afe26444cc89a308e6138412582bb0292110c3188367017a03d406644d9806617b2224c69d23dd01de59496851659003e00788df00ed08863908855186901de0198b2d2a16464c5a5400f964e08840da8b2900662c745178b4b07a62fe4596800f00ee136458c87fd0ffe0704591829303ca23bc2068ad705160d344c0866711b618bc7898247070a112424a849d0dae1bda333cdad18520d9c33380ca8a0f1a9c3148b2303ca08048d18dad0c7a493c50344d984422cb45a5845391d607041494221964e00cc58e8a2f16562ef422988df165a227458d84d9165201dc85687212d3a23ec58c88eb081a102c2d783a30fa6126c720822089b3227458d88df165a114c0198b1d16562ef43958b27145e2d2c3e189211632492472086290d4e464c927860107fe0bdc1af89dd139a27d4432891b294e38f426c84e115aa463c321865d0a0d27d64328e3a9243227458d88df165a114c0198b1d16562ef451791b7294e492423d87c3169618a43539193249e18041ff82f7191238ec4ee814302ba1a1c34584d91b29227646f8b2d00662d2c9f291928b0b1a9c314924488a720fc86e43718d46285a184c5a90df908f671d8e3c806700f401941e58cb22c8a019cc4b164619645958033165a312c5918b4b1c46201c14988ef05da079458c8491145e15ac1b886db047a2b94184834d146a274c24e86fd112e180c44e8b1f05fe2c9c1248948861308f45728b2b00662cb46258b2316960a4c4779457197a05dc58d86fd08d6180c48d8b1f199e529a11ec033165a312c5a5829311de079458c83a90b0a312c5918b4b06e21b6c5958033052615ac5968e23100e23bc176945706122c940f28b19092228bc4a1834d08a612746378235049208f45938aff10f64e821b8cb4b18962cac0198293164615ac5968e23100e23bc17687ed28ae0c2459281e5163212445178f271c1a1bdc58f8943069a0bdc229837108e628d41d48c6f049208f45938aff1eca39121b8cb4b03320524a53902483cb312c0f2803d16550c362d290a71de90c2e0f1866d06e1079659181e5164a0c265a580331c6e2cb20f2c89506122c7c4dc8bbd164e2d2c0198b2d052623bc185858500662cb444a8b4b0526515c4fa81e4861719547a182f483cb28bc0198b2d16462d2c7118807052623bc17682f713a20d3418484710ad607948d7894886132c8c2388895092228bc5a586630c0600cc59682930dfa388c79388ef28ae15ac0de82ed100e1b6c0bb80b71c8a246c8e382f712860054593883f08e604348c5830b061a06ec184855b028623641f5403391be00cc4908da3226a49e263fc2350ab5) (ReplayFast.packedGroup 6 0x77440e82890fda0e7c28581e90a8e2c7a0f4c7a900a219c449b8f4729e200540f492910fe5151e590866d1645142e77a8bb90b4a07741cf854700a23a2c7568f47019e14ac2854547965a02b45dc85a503ba2cac1cf8b1f0c462c84591920917e90c0e14480ad012a3df44138547002a219477a8bb906b60c0c2d245479dea02b404a8b2f1cd220fcb374095963228bc77a80ad165e169414487ed04de2ee4248839f012a204c76e881b165605ac0ee8b2d0c1e2c7c3da8b6c812b2ab477a8547163e1ed404a4547963202b4597839f1772169421e84551636151c41a81dd083622fa2a3c0ad165216943f68bb916561e7401c8b2303c619b445588a10bea29f441c870e812b2c6477a80ad165e115458d85a505122ee41cf809516562db417f81d703ba151c593409580a20d6c41a809501f6077420d882896db19bc0288f251422050400a801d032220a2556c0ad285d28460818f248607075c6e98103060628440dd462580a21ed455645a38b8e188a144c0ad051110be1aa83032c650a2631285a30fda2ee41cf85a516560a240ee842f163e2c8440d8f7d00712c86301879d0dd22cb449888a706663e1a217c5a30fda10bc40d8d17165910be2d28bb9051207743128b2b165e1fb4abe842f16420ccc5b6882f85fe2c9a144c625165616942d18b2f0fda3bd45dc882f1dba2cb45948f7d000a2c9c3d48039163e014436682890c1a01fa2d1c8df165a1fb42d18b2911d6482434d85ea992b184c3388e651d15183e3ce88ed0c02325445145a396322ee477a8b2311be2cb42d281e3165e18945958a2f04de12443e188432afa22ac03f88390b46183ca708b1f0f3a340c35d8e632686325691f82e512b522ae59788431dea2ee41cf83550606373a412c42f1d4118963f68ef50f66209441a8813015a189477a8bb906b60e7c2d288ab164518965978b2902d63bd43d98bb906b6029458c84910b4a0ea45968cc101f62c7c3318a2f164e39a43c58ed111da555442b8e6f05be1892646cfa3002932262c486649903558c4774c4d80fe312e0ad8018986b1ea433694cf27420954b1647e7933217ae2cb86648adf1c3c31185e70bd61f9a0cfc66d1b7d05e621e86030cc61e5c24888311aee32bc0de8179033e133419988a7114a201440188510add20c636f86dd120e2294a6a88311dd60d22618c6d90d420f225ffc5910cc92fe62178bef29222f6a2e9c8490f0a1d8446e8d7d0c5618b42f086df0ba5151e3c285a50cde3bd40288bb9073e1ed414490a51a46146c00a834f0a8e0aba00ecdeb00392ede2cb87e296db1e148744b21873e3bd45dc85a500a21ed441482ff01f52a2664d87b706b60cb407d8873012929f649686cb0e2d20ae495835b21e220ac5f78bed1d4128c60ad85fc945b23ac5964a138a2e27aa43bc6c10cc91886a8d95d3072d1206075801886a3245c4898877090104ae494861f26e60d4431088d1065a04aa1a8c9290c3e4dcc1a8831f0257187c49488e1073a0e541e8812b271d27d600a8875204d0bee052861710e6234446582fb0f5a0d724e6d167139526e603e80790ce91e6e3cd8dc293331afc361807e932b076c43a498b925e262a4c8c353065223424c0c6bf0d86499c4978e9f11aa0a74ab9492182c2006248fc6170e25247630f8dae92231954911938491f74c7430e957e91ef13bc81941878cca00640c38ef918ea194c2778d930a72167244fc14300312276726961d0fff04343ae42f38bc600642df82f287fb005467c964707f91fce0ee8f688f8b50fcabc85371d211e0e3d98893119a0cbc7474769848e4a4a37dc31316411bde0248de88de7259461346a38d8e15f204ecf430c9a333c04e43fd81d60ff2333c6d90ad1177e2ba86648b7311941fa92f929a2133c723964e8b53242c42d856c8afb1b1403f457982ce006c071456da4a631ac24e45678caa3d0a103c0a1040e0212293c92b11c2107424d913307ee1b1c3628a7d02c201fca6e852706b2005407584cf09a614cc0f3812b0ca5154624e89b50e363024694800b09c636ec63887831a39141e7d1847704c613d61e8839489b7494c26cc94b1215129e0b083f6893724acae04453925610742099327120621ccaea4413925633321f8c7391c8225a21eac6b31d690dc60e481c3157d0a4e1f183eb152e0a4a184c3ff07cd0a4e0a4849c816f0c2405680b705250d8606c89a6816f238405b940485270c240b980ad11c20a4c470940506c2540c5a58371236e49a41ea8801056e2d9a1eac2b716c10dc6470940506c237bc44094a7122228b40868397076e099c00f94e486c337bc49c8567192a0434a53432796ce32dc5b2429382e60c245a59405173a2ebc5d282930e3220144018881236e159c5ab862920aa2bec830866116f22f9446e8d5b298629341b580290f1e00b2184c173036a00bc2908309090223dc14943099696148401e81b502da2254951892317261a7419342938902005448d810d07e105ce1498173190e1202149c1731222120429c829282e742c448d8fe902e50a4e5188778819b10144748b671b122d82056c00f00ee2c8c0568b2b1246372a056c0ad164a237c066800f112a2cb43b490ac819b02b45928b4b11be482459640ad815a01dc5918b290e5622540078fd9294102b603b8b23001e2d2c056919b165902b648f8dde80ef))) (q (q (ReplayFast.packedGroup 6 0x1994387853926d90a3e15787e2830303ec17f85a4814f029c595801d163202445968409080e3bd40568b2f01f628bc2d2826f177212441cf81810d721ac447482ff163e1e74307885112b60c0c4534181814e2cac58c8091165a3bd40568b2f08aa03ec51785a5121a3624592890b247e20fc5438c351645029e07d8bb90b4a3bd40568091165a00741ff839f06b64f1401c87ad1646196435880a7191a21946e940a7a78a2c8c1e988732892029c46740918b4a03ec17f8b1917723bd42d28039003a0ffc1138b230cb20a3c59580ad165e239c07d8755022209bc2488b1f0f3a180c048883f0ca20602048cbd529aa229420889bd138226fc4e88955135e012c1a1854d0a96024481c428f9dea2ee400e83ff073e1fca113c92d2c66240c1aa86ca81f72c640568b2f164e03ec5958fdf044e2c9422f8e18844f2c6446f8b2d1772089c147807f02d602b459780fb16563f7c5de8b27003a28bc24886011ec2250c91a8972851f2c640568b2f01f63f7c5de8b27051e15f4594428f963202b459780fb16563f7c5de8b27003a0ffc5178e411ec208444858b1b087a0df422e8e3b0ab61d9c7d484970e46146c28b80bb0a1a163c27842279dea2c640568b2f01f63f7c00e83ff00722ee41aa8227060a132c59482c9051d132e58c80ad165e03ec7ef8bbd0afa2c9a07dcb27003a0ffc01c85a51dea2ee41cf835b09961dec3c5877f163e2c940288a890d9a03ec41488cf03ba186c03f44cb963202b45978b2709962ca4964857d88be3182265cef5163202b4597801d07fe0e7c2d28bb906b64f145918895022212443e184cb03ca1fcc5968a651cde08442a3c429140a11cc3588d1705da02244078cbd0bca35c2265c7c31dea2c640568b2f003a0ffc1cf85a517720d6c9e28b23112a28bc24886590fe62cb48ab86b11a2e475c5328e6f101a11cc17b84090111117e1be890a861b1f8cb2282af8b2201fa0f4ca2f165a20040f4428f97aa2c6a023c161265e222200ec01d165a0c3459580ad165e1694410828f1646011c41f8fdf05fe06063b8851b11be0602023c047163200745968bb91dea02b45978bd516360a3c591839f1b6a117c15784bf82b61b1c00c42af855e01fa22fc41d0d8a21941fb84cd02c20d3c6448014855f2ee458c8ef5015a2cbc5ea8b1b083a0e7c22f4047803a2cb4186804711be5a92023cbb9073e3bd42d2803916320c3400e8b2d051e2c8c32c80ad165e2cac5ea8b1b083a12fc26588210a8e237c59282af24562c7c0238ca68a8f237c5dc839f1dea169401c8b23083a12fc26584b916560abca50931516510abe02882ff055e2c9c1358c7e897f02b4597890310ca13442678db503ba0d542be428f9632007459680ad165e16945dc839f03c624b440e8bb9003a2cb449685a503c60c3477a80ad073e20fc7be85470d920a3c25f4821963200745968ef5015a2cbc18685a517720e7c3288b2303c624b4336881d107e3df42a3807d051e29f240ec90b17aa10f458d841d09a1194658c8b2b1dea02b4597923f0ef61694088826f1772124432c91211cde125c049895313aa26c4025881d164e3f7c485865106fa252240ec77b1dea1ea43d78b25194e2c7a328c6030ca2462a40dc92d0d82240a00ec8ef0d3616945dc913d1646078c336870f0bea00743bd88ef0d761ae477a8b19015a2cbc1868b2b145e09bc5dc849111da48fc4008809164a256c3d48fdf1149007647786a70d3616945dc913d1646078c77a88e7061a0e7cb4f866d003a1c3c332859120e100760f186711d1647dc00e8c9516d90c3677a85a517720e7c1ad830d278a2c8c3f9913d16591fce4329148861b2c640568b2f17720c3459187f3165a2fb420e8b1b08aa243436c86c5113e384a3f9c30d227a2c8a3dac9091ac21bd2186cb19145e02b459785a517720c3449781e3087a2fe459688ed11de1a6c2db86bb123e0a7493c8b1b121a384c1f1900b121631ac0d38315157d00e62d28ef517720e7c3f6803906b610bc59687b5164638ac9e247b59dea2ee42d28039085e2cb43a2c7ed1a2d171e39e87450e3e0ba4014442f86b62fbc4958824812b078c217883280db0774363828880730254056803900da0bfc946406d80722cac03687b5165110be496842f106e171c53e47b5963202b45978095164a3aac1be82ff1c322c9a285cf6f163501b601c8ef5012a2c945dc839f14a2208403681dd0a8e2c8c28587b50d8e0a2458d47b5815a2cbc58c8bd505fe3f7a285c0ad165e23e4417428982b6498c0cb80e10b3217f201cc39f17723bd41378b19145e025408880ad165e2c942858b2316562c7c14487ed00723df403681790cc6180cb528e6f121a2a9c4a7804b1cb5142e1448ef51772078c496842f0cda142a2a3c8650c69142e365892d14fa55142e3807e85132c7c58c8a2f1dea02b4597809516562c943f6826f1772124459682891b121aec307445f921610f466b4289963e2cac77a80ad165e21445968a2f012a5a9459287ed04de2ee424888eb11da05fc14488a70fda3bd40568b2f16562cb404a88eb177212441378b252d4a28bc0f4839f060717d434d8b2303c6151c387428985ca256c1a48d450a0226b438f845f0e8907a63018039114e21446c486b70d6a256c17288ec812b3bd40568b2f012a0c0c4098fdf1656206c5dc85a51dba) (ReplayFast.packedGroup 6 0x2d845cb88a11212310c5f484b1134a1f4c3fa83110ec529ce58e86e90e9228fe485958d089e285e4508d3118a6141463646fb8f2232c478a81f50df528164f38bb8938b1b0443b8a39003217ac2cc84230592058400a80eb07ea0cbca4b498d8bfe16dc4534837874a37ea001c00314cd1a3689280b28007000c323c8e11639000e46f8003088a057ca03868d022e112c21e8647270a197459a9101163d191e21e844f089a238458f931511c205143238b248d1b000c2228117280e057c001843d089e112c41f8849109e029c48388370d1a44b241bce1d16762e5c55685370a7223840858621138a20da346c65d136a260c226844f08e6111421e87c30a064c5451c8629184a2fe47d794c3029a22d43468f7b1a21191e2818a390c5230945fc890929861b842a0c4730947285c45a88a28007237c001421982b20062001c0031215073e490801482eb0ebc1d28af320aa2cea001c15f280e5054424883f028a05d40cc825d0d8221dc00c85eb0b22188c00a91c5000641549c295bf0e1e08640e788e10589073e252942b039d08665b990270c8e23844329488839f213c42481ce800720fc5028e0f03562e140018b491e422cd2001c65d238a213c4248003094a073e10c89d313a2073a10cc89b1132378c10c8d108007000c5198001019228da0e7c94f0a82140c32e889b11320d042a68d111876012c06c869682eb21444278427131a11cc0538849107e05143748b6d094605d41d683af1ea2073c82a87e882eb11cc3748b21147e2d2455788e90c522fe454b8a7309421aa40ba863e8947109c4c684730dd230541d683af1512073c5b980410fd1073e314865d0a0641647d794c3004e22d40e78a170b8e128a60ac42913da11cc3748b21147e2dcc544862900824e145768bf90f7e2ee40bf8eb4977322d45dc4bf98c52141482b4bb98c0a285c4534b6d96da2e16470801c96db213c4288473014e0514374912d164319742818aaf0c52309482c94c3069a22d48c28f9a955b2e5c81092250ef12a9e0b8868a851f29441474a898b8628e2543c47719e529f61c288dd1d3a4cb413787c094731b0443b85910b324bf403f848102b6498a508c90918a617846f14a05833209743608877003217ac2c8815b002a2944a55807e938323641b28ea3158521865c28860937f31acac68aaf093a18a482c94c314e526f64e582f6935f18a4370864b135b1aa475a49558c0a4312474d055270922fe0d689668df7357c7558843245e06b437d48b9966a2d046908b3e915707fc06890c6913f2d845cc8b9f173648a459d47dd974e54dc4864441888241d2373c7dd0dcd1a7e34f95ae911f2e2c3cb8b6e90733f7458e483794720e72414c82916bd20be5af8c3f1671163e2c787e28cd3164402385fc8b3b2c7c3348ae4858b2c741d78ae4803701fc97e82c500360fd4803859d0cc91bee37d8c1290532e542228b4c904b07d4014480f8ff6203a16dd42b093e128416d938115f90b6e486890b18d6471418789670396072416d8ae88f7f127c25081bf0f7d20863bf8b9e80370b147858085003520769978ddb259a165416180148b3f490c2cf80a31bc120665ca8b5f1f8e312459c480f84261cfa3f9c5930cc91f263e48b8a85571ee47e782aa854f086c15347e995da0ebc5ad47e796d60eb458b42a784a6399c1cc82a703720c8424547bf838a285a223c6db09390c6e223831a831b185c73982d1031a106c86587128f2b007c7398c1500f6166a3c3c20117251d9e0f084b52a3d1b3635f8999263a0d6440c870709ad16063eb87d310b21602328c2a705521edc02a461b8b221fa2307c8bd1172133a194d639111e0ca489844a7882e129a2e2c1d706b62354a568c650b8a06dc2fe43ef83361f8a152c2a5092e0fbc94945e58b321f8a256c92b095a512424789032baa4dca2bec1d71421152e98f84ca8a1b3f3c66d44cb859251c414e868f2ad112e620e84a781f600c443e829d094e005222fce4108221c8c28b44119c821d8c3b082490f7d05263c38149028e052c1a6835f0546390428b87230a3a1d821bec66d00620b5a1a1c66d05ad0cce91f89090962242a10ec21d04aa0aa2182c21d0513095461c423d8cda067cb1641e983c6060414e81e90832335a0f4c1e3133219942c892ff051201fa0c0c5970d261f9a07dc03101721f8c2cb85990b220a7400a92ff1c79029e4288794807348fc7378795121100760538b1b01f63bd45dc801d08d20a7429c80390f5a024643a8770807307a40538b1b1772007414e8181163e08f45918663015a2cbc0488b2d01f600e42d2811109220e7c5958b21186242b4181c87d176d07a60538b1b1772007414e80fb03022c7c11e8b230cc63bd40568b2f01222cb401c85a5022209bc24881bd097212d41818b2b0f3a180c0f48b250f52585418243038f5a3a7a00ec181163e08f459186631dea02b45978091165a03ec00e83ff007216940888bb909220e7c18184cf099a374c49881bd10ea1eb4467819b0bea0c1661886fd0d361992181c181163e08f459186631dea02b40488b2d003a0ffc5dc839f06660d6c59589310f3a180c26888a7037a23a437e423d803a0ffc77a85a517720e7c24985a51772078c0c080a71636024459680fb003a0ffc01c866d055e42b40188f3d053a00546df823c855f4824475869b0c92)) (q (ReplayFast.packedGroup 6 0xc22119c8e1163a238434389af11c2237c4a08d0704ba427c24b89d5102a51bc49485f7087a4c54365890325fa187423b92ef17c63b04119883f116214f44a48671046a13d223bcd0704ba427c24b899d0c5209bc21e837b164a09ac46e84b1278e20fc05c88c10b1e042c90e44318006006c09588e1102a24a43aa886912b2478c3f2829905661eac08b8b1d000604ac47088150f86006c4948895088a36cc635830904ba2184187831915fe2c7c82a8a7715c90c2636080191206050c184442392064bf430e870c85f713fc27b8954830f1fb45f7873d02d6269a095c12b14cd055e08280588257237c095815711c22c9c594885328e504ae4708b1d02ae006c00181872d9619ac09541878036000c470818702ae0bec32a88e90257359c494861f20c2005423b84230e2e04ac5f788ff1c5d108e36589012aa50bee5948db705f62c9c96491fd0ec10bee4b786291b6e23746db8b25164e4b2458f876124de341c6d38c271f5e147445781fb018215620c3c1571b6e006c001892911c21b0443b801920aa15d4adf87130c3a108c0c389030fda2c9c17d8d8116c9108e3608929044626da1d5c77f1b750bee4708117259236ca119c7bd17c5055e00d800302ae08cc4708b1d0c9e225437483ab163636cc594885b05f50eae58d8445121620fc4fc439581ba36a2173c62904ba2fe45268c6b12161c6c42d894b11ba125c24e836b0a2e2a5c27e849f29863b1c17382f6852b140c826423382ae24a447086c1075621dc82a801911ee56fc329891f021a27d20abc8e1163a055c4708929052a10f4119905507a2141c1ca86212c0a098430b88732af22344adf92aa85f709a43148b251652508c57f8b1f1a720dfc46e85030cba3ebc4b889e72986030482680de852b18a444a86e90c9e0974485883f13f241549c28269164a2ca4a118b1f15fe2b94b0d894b0a06279c8264101873e0b1477b8cc702021a42119c7ad04b64d220abc8e112521b04411887513f2088c481842325fa0bec119861d17c654b44fa81570eda154c9c3858d0b9d088e3608c4b17dd006e47088df165e238458e8003086227c400d88e1003a1f0c44a876319d249e414a8b3b04462cf214ac2951122539c1c2875f0eb61d5c31490488ec7238458c88e1003a112c2fbc8151252242c41f96450d961d8a218c0030036238440a87c310d225643f28ce905662cbc08b92790eaa007444a83eb1122383c63581a710c2444458c429584ba0a4e888895e8037000c00d829313e217dc46f8293003633a4a318293000627c400d8db7112218a45e395008527006c6748003052a0a4c5a28bad16b218a46348f6a8527237c14a88e124f20a4c59d8eb7167d0a4e44a8891107e3f4458e83a50eaa2244635825d08622364a739111183e257c38d87cf169e2dc482c829288630e9431488dd06c62d4c5a48b4f146e567c42d850320b2356c24e94c3230a0d3214ac92911c21b0443b8019075623dc14a43ab88620eaa00dc8e1165e238400d8a17963a2c6422592c9121527c649486c110ee0064add8d93052b1924329866d1b1d006e00188e111be006c58c8b1d0896242c12e883f1fa218a414a942311b90a56314801d11b22c945948a2f163e252c32e85031ab64164a61918505ed006e00189290d82208c00c94d702b603ac14a801a935f205449486c10cd226da4acc869102a24a401896450d96240c97e861d118221363d68ec090471b04490476392060ffc97e849f0c3a0752397c3a51689000e46f80028bef2d145d68ba716b218a45704003800617dc4708687a0aa0b122fbcb850005110e33089ae864f0f4c4119307121624240b7c1ad0bed000e32380030fde19ac3438b9f1fb22e9c0b78db1192105be3438003064e25647ec8ba70ec62e7c0af87ef0cd614f441f872f0c52213438c8b5914be1ba452688dd165e0dac0b7819908862bf4880832b0915110e2218661037e2fe476f84a5094222641a0840300523062397c6c110ee00646b385eb1e8619342cc95bf02161cbc388495980061d8c3438b59168a353c3358c4e8d0f1d8c001866b0d0e36cc7ec8db112b11a1e7ec82a391c23f7a0b7c84b0c520a8c37389cb0ab21aa427e868702de190a3b1ca67064e208c00187ef02be14f437489f1147250541bd896f2b1a4c1c12e847313ce125c4ce853d0dd2285c4708629164e1c643b18e18947328e459d915f172d28e64b7958d260e097423989e7092e267450b890b089654dc38c8e190c521d8e4e5876311b9285e424894093e33f6400149c596aa295c5a0965b06c6456c4f848239472208c4e249d7894a39d425049cb88e61d0c0348a0492ab273417b48a185d2097a3b1c4b100ce25523a1c49d08e60d3445a850518150ce622683390e86449460880b28e9716442e744b183f6092a193c00309620c9c3a58b6b173e2ec45d6853d28061d8c6c584f30bea3a4c9b887af162d1d2e5d88fd90e95222e4e589e6864f222c19387ef9fb22ed2193c7ef1f2a2d945b38327168e14f43748eab20ce116450b47ef8a7a1ba445087ef28fa3f64ac747ef8fde210c51f48a196aa36cc7ec874891172d84b20888a896312c45334763974e2ec43a58bad173e1c6c3f7879117c2500c56d81f100c24dc43b08cdf042a275c85d44b191c256ac00188e11fb20f4c29e8b2b16521d245da8db714e6) (q (ReplayFast.packedGroup 6 0x58d233fd06722b6191e22a8aae8c23000c20e846912060fdc0a98a508c0f23647bc873c85f30be43f245fb888e0a8a2fbcf3f1f5a2372001c00311c202b227bd037273e007c2cd44478dae111a220c6a9080647420f7c4fd134e138419f8401185a28120a6c6290c7a13f431f8c2517f223741b1858d130a27840a681ee86c308d47e44233a346269a0a5c3d506c1016e1b1844115320f940a589fc8007238400181e511c2016c59740db8d3a141a02dc0db0006016c11988e10f86225459184f715be141a27bc7c3112a4c0c27b45078db218a46d0893b0a0e18f4342901b213e137466444f78d3a1b643148da109ed03de4bf80f689ef13dc49d458f8b1e0e940a34541aa9e20bc31488f90d3a368449d44a1aa9e20bc47c87dc8467237c11944758c223e8c50d42338c8e299c02d80db08ea128411984452b2108ce02d80db08ea128444a80030466150447085ed1636030c0318e6d24320724635826f08e626ac4eb8b250dda3b7c2e7c47312e2196453a877f0e3219fc17b961b2b5e0fa22a0c05b01b611d400188e1164e128408b91e32b69128640a804709421b1433444a1a2f64bf41fb83fb08f20b2400a807f0b2e1b1c518447581b6016c00184a125b2375c7b9858f028e0e9422585410baa0d8c32c84751719150600184a10b1e375c22585408b1f196459c454181b6000c250805b0b9e375a250c54114cd07260e48403094115b60148a591561154e38c876b12d227fc7d88ab08a83036c3e1805b112a000c47085f70bf633a458e85ed0a8249e4517889124a631ac2a9856d0b1e237458c893f070917ee06d805b11c254842e7c815121620fc2e745f7800623842f6805b01b61f0c44a87550bee33a44488e0f0bf62d7c5998b470dbe0ce22fdd2790bda2244591925312be39c458c45f781b6016c40a88690b9f179405c830d0d8e12021b8c6dd0dbe0dc22e1cb87041e356a2c7c7190eb620dc59d456d96622d3c51b83a50e32084448686dd0dbe15b476f84970e0a163446e893f2219163646d919711e9154e59e8b51074a0d8c6d286df0525150659c8b4d171a0e941b18475842211d2283c6af1f7513de34e86d91486097427ac983054718a415144e79356275a06dc8df01b512fe3fd8d2b0e7d120e316862b05ee00b44e8876b18362e1a211c0b307464e521cec7fb1a563062184c71b101d036e06d8a66854718fc0a6909082af1bd46d08df681b7055c15180da85733cdc5c742a38c8e055c151806300b6000c470830885472434470952082af000c15c86d90dc21b8c5af8b8f171618a41518b8d1f8e1dfc40c8c49185231846138d07046a07ec21e8d1d073a23840ab42b984661b7436f82a31b6e108c51d8b6516c22d8c429877f0ec23184a148317115e11dc4a2855107ba0ae43dd88dc88ef24fc459442391c22c9411982a311c21b7436f8a171b6e4b245948db306f6242c22680930852267c4d489e508462c9a218cd271675108e9e381350aa21be4188437181260dc44d889d68547191ca0a805b00060a8c4708db309060c2658d80412476141c0868875002a3f4429c8d36854708cc02d800311c217b45948659120e20fc36f86dd10b6252c2d4830908460a8ca7f944a85471c6c44a942b24760a8c086877b1845108e38d8659112a0104a158fd113f209a41514309935625c438d8659112a28bc15187970f32275c0e481cb0dda0c2459a8e2d15cd0ce6790800701de044491d4309a346037c46242a393ce34e45e8870505ee108c1b8860709ce128214cc6c517fd0756227844d0e85016e46f864711c22c944738003152a016c47085ed16462ed414c8b2b0cb225bc7c081d50dbe1b747c086591b6625bc593826b278e29e403083390e861274214842313b6180c85d84e529850a660018a950546016e46f805b0c8d0a3e2e184bf051d016e02d941480d30b3c43f8a8680b701a4119865902be000c54a879111c23e042418a2f00b60756487954d1fce113c22685fb0a81016e36f86dd0f223e042f686591216113424e947300822b9441c923b01de046408e80d901ba016c34b94c680d308cc0af8003152a20fc184829911c217b45928851109e196403488051006225caaf80a7145e108a034c851109e20fc32c90a908623f9c486844f08e607540348c01163e4e2c7e4807515fd10c632c86df120e029c218833f299a229a218d0a90e0a34542818505163e0d349c58c2b22490c260af941500062a54119830911c22c62184c851109e112c1d288e1061220144018899094a28bc1b84309874a112c3c8875514fe0c2441f8b1f0a62347c324866f002d108e1b883e78e0a1bf2184c3a510a2213c30186631e3e352caaf833f014e024c4c9899f1d66093488642998ef6322c11442338006280a0eacfe705ee1abc81841478cb22d7a095cd31148258d200dcb291cbe2c8a001c8e1165e238458e8003003604ac0a3865d04660a64184866111c220544948b271a0e1ba458d8b1f28e61114343861f107e075459b4299800604ac40a82990d96240416485ee8533205432a8929084508ce001812b11c2006c49491e305321eac58f414791c22c74001801b025610c411988df11c21f0c184825d164e341c84f8ecb093a045c2228687134a30943148b2504d62fe476f88dd152e49fc17b814707cd0c2640a8929022e11146d9883f2022) (ReplayFast.packedGroup 6 0x194c337851b0a9504ae036801b02562c6a286c66f17850c9e00d806d011a000c0958b4d018653fc5c68f6d1c32242c11a843d272d04ae8de800280372c94046806d00060c9c00d80c31636119489982b31efa304c594401b811a0c9c001806d164604ac1eb958f22422c6c00d865e87af000c1dd841d08ca289471a913317a6335c73382d48257004c8908b1b20ce39b424e801b936a2ca400d812a864f02340368003064e030c5918b1b083a1194512931509e2056c14c807e864f0234036800316461e4489083d70ab614f4562896f04de0dec28686df1636419c24b899d1fbe2c9c1358327278d156e5918ac50a96146c69b454b94f236e2286cac51fbe24221ebc003083a13c418f42a587ae3aaa036c8e100d908c61b18719243223748d1862b054901b659588e100d9055e7d391ef041e1eea036cb19011a01b4a25808d00da00740ab811124f214342a5826f224248fc8ad849d092e260c4ce82311635152e36c8da50071143659c8b4d22b613d622a800717a901b64708b2b11c201b459244b98c0620c2036c06d011a2384591801b1632448491f8e6f085227940958b2880db238458c808d02ae280c27a806d097214321fcc3f915fd143651791210ab512e652884b9000501b6001841d00d913d61e980398cb200e218fc003083a143201cc6d90071055e18f8157011a2384a2540398d3a39bc27a8038863f238418f44f18c521a748a6431f96562c640ab831f07a6555c59282291efa56ac59493d715fe508c91f87d117c21f4c184820f13b10c7e4708b2b063e02340ab834b16461b6436e8ee9285618642ad44a98d36006218fc8e1165602340ab834b164612a4001841d063e13c2285cb97109256a21fccfdf205a2c9a18fc3cd1dd250aca938909121a448441f843d063e3f242ad431f866e0c7cb5a83f889e32c8c33986c50d3635dc58f44a9811a1f0c1e988e10a150c9e25885d284633d8456e8f2106c61154254415791c213c41938b2b011a13c41e98b232ab21b74118853d02ae3df45928b291632362c09589b50665055e1a5850b16461b6434e8d5f20361a940ab44f1811a0074517854b24f208c433f84f10c221b74364855b16551b26a4e8e950162363c94f85990bc518462a58611046119fe59186d90c23536c484883f1cb9152e3e1808d00060f4c20e850b0a1b152c3088e53039f17ac0e7450b86962c8c34e86d91b42141c15189091306029a118c8e10462301a259cb4f1a222d22155c12f0f9108c6470808d00aa142c118927906960074155869b0a1a045c2788da109651436046850b0ce612da278cb91167219fc5a644c78b322f3c27844b78c9219346c98d8f0bc50aae046850b00aa08c400e82ab022e2c8c73684b396320ce65ea845506710aae33986650032364ca364231800610742a58611120612e411884b3096e0a74286931e84631ee4001841d1c764c5489982312a22131c15546118a96000c4798a51195a1844518859700291b1630c86358c92364c332454b80061b1c3628a5100fe0b242a546198006186436386c511fa01fc18184ca8c33000c25c88f30c220a6c147450b96462cac5be8b1e82bf1a5c39e408d811a057c001866115fa19745bd8c05165d023646f808c812b19745bb408d811a000c49680950a16078c1de8d73020a015c66194172c3e42049cb46139ace2fda285c15f11c20d1e3308ae4812b057c32a88e900060eec49680950e1a1b246e28634812b000c1dd86130c32025218bd59b15fd0256a0b8634811b02540af865500061bec47086f50cc218a457281e3011a49e413588dc811b000c496822708660234388409582be195404a831711c2007479e8227022e198458c823915fd0c5e04a822902be238459583170caa000c496841d0cc22b940f18b2910863aac21e871509a617d47b3409582be1954470801d012a3cf41a38227022e198432e86290e2e29340648ae705fe2cd2113c003125a0a7498a91330d961d6a04ac15f11c2007432a809524f2089c58d86610cba18a438b850b149a032459f471795e60bfc5b8450ba3a62372113c003125a1b0443b86490e1a16ec47b40958caa000c20e866115ca000c04a822688872f6432e82ff16ed057e46f815e864f2cac18bcb290a162c620afc8e1165e2384592871f0e2e1d5c311815f12de000c82a837b11c21ba42488b2704d63f7c5728d7d1c322174485832700c206b418b81170e86259c03384428eb7184479a47578c4623844b786f516564c1c2adcb27163209ac7ef855b188635f40d684768deb000c49686c110ee1bd400c85910b3244646c794e48e3f238459287170c46000c470871f20aa2b147ec87c10eae146c5728aff00e62c7a3abd6791ca2194a38fc3470c46057c98386290006238400e8a2f125a2c64432923f0eb6456c46e849d0e3e1a5c3ab8b1b083a4c5471d86cb01761844a6b475b80062384432892d24f2107498a86cb12061fb47ec86068eaf3c8407880c88c471fbc0a2434780061b0443b86f50b223f643118bed068d1c5e533941502be238438b8b2907bb210c6588d312c6a3aac6af8c131e2a07cc18982dd07ba276237dc8e1164a057c47086fb0e2f18a438b46fb91c21bec93c8f1516511bee470815f07a61e445948f7d2b5632c445182e30df51c5e36086e116511be623680148deb1b042f546e18bbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x431412542c5803a0b14a7f8ef68a4f24549bb45219cae0d2a01dcb4b036a00ea25dc00316ae004c5a144b79a2e2c2a256c35b1da624bc1dd826b0ca2459476644ab925e06943f688eb0d3656ea24dcb4b0d4e114e0da8e84808f056c6398046885f19ac30f95bb0e1e006449795be885b20fc9fe441da3de23740ca89c084af24bc1ad83bb04d619449978257143e4ff20e9c92f034a0d6c76987ed18e620fc99781d310810e563a092e305d6209211ec8690f5a371c11e431f8b8e23b2147c6650b321202111c5992485061e00188e480db106c32f405f925e0d6c1dd826b0d2100d60b089212192266200dc35b0f5a33f2001c8df11c2156c01a81870036000c40a892d00be219403694910d960d64095c70709a501b6001892d0446240a01ac03515fe061c0368b2516521c6c3cc801b0256045c0018a2f00be0c2469c828f0fda2fbc763873f02d613f410789bc851f1b04001881b044712ec5ed406d80da061e0568b2e80db01b45924087853a00540ed84d080db01b4001801b125a061c0f18087083a4ed400181e3125a19b41a1861708661bfa043c06d010e2ca20c3c37b0006006c01a83cd00bd021e1bd92791d6d01b6036801b0006078c01a8b19077a10b40438d4c80db00d457f8b2915ca006c0368b25112a006c37482230036187c38d8799000624b41848a2f163618a478a8a4d06d6061c5c0869b1206000c00d892d00be12ec38942238f324e141848a2f163e18a469c8503009246b41ca864080db2ca458c8b25000624b4111861f0e3601b41598003120a24b414787d30fda26442be428f9fb24b22111c003083a4e1458f86291d4e140c832863c8037238400d41318696003496c401b91be006a096c619173d006e00d831f169600d4096944b00060a3c6a18452825b00d4111831f1696006c001892b0186045c20e842f08a60a7429c8cc10e0219243298673025a04c426b8359117a1a8c24d44538006107429383f702b62fba224c6dd10b22422217c03525de36dc9649518882336dc5e4431f80360c7c2088413869638b496c44118036104c5978b230036104c01a80c30036225406d8a2f0006124405fc6d91212216480d8c570d3a18a41008f3b21221a146d08dad017e15fc565431f9646196400d8413165e006c2098b23063e1f0c44a80da863f2cbc9648db484472384001855b0a42104418f841d04462cbc2788b228823156c01a8003102a0c7c20e8465144a01b424d8e3b01560b3c0c490df1aa64cbc133937a863f156c290803528950a662b3834a844f1c043d585312c3a33bc6ab8bc505e5088e001892b083a1194512845302b605841de8bef03ce126c26983590d4504ae001841d0446206a01ac8e111be156c2098035165d020e3148e4e806b089c001855b010610bc095829906b600d40828de50ca6380c96f8c0d002a17a4a0d4035800600d418f890b087a149c25b431f9b6a2c8a14cc083044e04ac2ad841308220a6418f8b95173e0f5e34a8b7a863f156c095822701060a6420887c3112a0f5a14cc41100060f1c217841306b624ac18f829917da286475084d722921a8c0eb84ad103a4cbc082858b28350f5e96c80db1645020e2ad8413165e156c209812b044e0f5c208808317de20b4001835b0f6e24ac64c8bed08921a8c62584ab096f514c08b44ab8776135c71a80188107000c1ad87b7125632645f680831126240ca1d832f0c151046001835b0f6e24ac64c8bed102a020c878932f19c2338a1ebc55b08262cbc1138673025612ac224841107ae19343248d930cca178c3638ef8882304acb658db7044e25bc5918b1f16322c9c73491a31cde1042255c2270ce604ac2ad84490c9a192425b810d1b264cbc86f44498256089c5918b2511f22c9a113c55b044e000c0f1842f078e19b4216909519a9089e2ad8413044e2cba209c03d0005089e209812b0ab6089c2244453800610742dc444980060eec39996cb1b6e2c94001873306b62ca458f8b271836352410682350ca1104e095855b00061ccc11396cb1b6e4e144f88629082623743f686071649104e001862911ba2c9493c849b0d363de431e42278ab6000c399812b06b6104c11389f08827000c40a835b12560eec236826b265e005430b941a84d7076c23784d4844f000c40a826b044e4cbca0d87e30c3a185c2cd8d9319aa4c94b1b42278146089ca60412b8c26156c3d6800306b624ac09582ff0a6232645f6841310ea234cb3484aa8827338491d412b8c26000c2ad835b0f5a18442e98ad312561124217882b08a6104c94c9279107e21d42e28b2f025618665c58b3b22ee2d3a095c6291e2a04aa224c00306b61eb430886730892174c30c4449964a18a45918449163d18663d686490a6e48ec6c782f28c27000c2ad835b0f5a1ccc30885d304de3e8c6608015122218643098b248cbf0a7426946198006076c360801917b605545f746139fc22ca458f86290f2e140c58c8dad1a72309431e86a9158518461dd94ff00aa33ea2e9c003125621a440a8ccc8afb19ac309455b91c2006e05688e100362cba2a5cb411cde2d54a288455000d132ea0b8620864f132c2cb86928037237c470801b165504ae6da8b8e8037238400d408da82e273a036c00308ca44ca00dcb25003601b404683270256152c061450d820a14342be8de51ad5152ea7f81051e86) (ReplayFast.packedGroup 6 0x2c6c1ae8aff1e462c6443283bb0d362664477835907fe04aa1ddc5eb0cca364c2cc8653021a5094085435d9636204c49787b306b647d407f883f03b621945ea84d507762c620f2c92f2b7624741ac8998829f1e343c58b06820f4bfc03f82c10f9901b61ad898b125e4bfc3c1883503c2247c03640ff9026162a000cb23029e225407f8b2f0f921b6435085b3000235b4517838081ff053c1ae8107030e079406180ff2b2d07960a7835d020e061c07f96cc807f21a401f40ff81fe1e941f481e517e10d76597814f020e1f743e481870f4a5b342098cc11f4600540cc8161145e006434d88eb11de0f7c3f682ed163a2a6c1ae8b2888eb2b5c90982f6820f041c59141e582c22a8c00f82f2820f1f24248814f020e16cc000c001165d041e0c3814f03ca11d43d28cc119de0a741fe80a1020d11d60f2944a80031a8436c8c31000215a20f2c14f165e061c2d9835b0f4a181c0f284750a4f3e8c083ccc1053a00540b085e30032041c2df86d488eb2c6c65e82510a4d07961ad87a510d2204c7a281e501f611d43a9854f1a3d16ce96c82ff0695149e5178b1b16322ca47368bd50eea3b4470341e58f4a21a42d9414f965e2c8c0a781e487d3011c36383e8829f2cbc59187c9029e030c32c84910d6232a447783ff28962c9c57f856912321b643658b28829f2cbc591814f03cb19640f287c887d345ec0e78015103a11e41fb41e5830e1cac44a86b11a2e32a46d088ef07be0bb45938b1d249e341c54d8473156625c42da8d710c7a19140e583e8829f053c0f28b228837011ca9987e50fc60c342f282cf0b2e106c2fb41e5830e1ecc3e4865907a60d6c24886071a2e1ac46548da111de0f7c1ff82ed0d9607945948b19164e1c846138ed1042211dc4b984291a9231c40bd89db0f1642ec32241e588ca46f4293414f964612440a78a2f0f922c9c58d8b290d62196468b85690eea1ff436e8cbd0c96309a0a7c35b030e1ecc39588950f86204c51787c9164e2c6c0f286b11a2e181c6d08cbd11de299490c83ff080e024c2138ab31352261c2da8d710d8a18f40de88db0c5a556c0a7843d282e0fac159931e887f1b64350843f18ad1b1658c8b270f922c6c93c945308aa2b7479087c320161b122d9c8130b6505be6138da702de3522052c0a510da22da47bc46507e91716434892f06b61eb466688d30b8a31ca426d1f1255a23da1aecf7310d200c43f1835d25322132269c465237a4ddc1fa8e350856134a4fac8eb1c461a6c0e749f184b221fc23382cf223527864a58e8d08e526e6982846d2ba5066e639819a8007000c4dc49cf800628b23c3c0030f0d19d60018674890b000c24249c98006580a2abc0030aad26f6001948e936f000c5e048878006221a1f9c00307e51d1e001874682db000c0b649af8006318a4cec003156d266e0018ae29323000caf7497f800637fa0c2c003030908ae001822a8737000c1cd4205800608124b4c0032a711b4600186d08e4f000c393495980063b0a4a0c003296524ee00195489273000c8a745558006155249ac00329f924ce001953a9263000ca62492d8006282a495c003259524a60018a0c922b000c5f249118006344a487c0031a79240e0018ca49203000c9804439800610e247fc0032d5123f600196b691ef000c8c048f5800644e2479c0032d7123a6001954091cf000c9f0478180061e02472c0032cf92386001967e91bf000ca5248cd80064a32074c00301d123060018f90917b000c8df48b3800653ba458c00324e122a6001951490ef000ca0f4859800650d2421c00327b120f600194ec9077000ca02483980064fba2b1c0030ac520de00194be9067000ca3f4437800610da417c00323e520b60018df89057000c867482380062a8240ec0031d5d206e0018a5a902b000c499480f80062eaa3f7c00312611f7600189348fa7000c5a147cf80062da23e4c00316591ed600189388edb000c57d476380062eba3afc00317491d6e0018b928eaf000c5d9473380062de236ac0030da91c7e001883a8e2f000c41e470b80062e72383c00310651bfe0018b148df720346ba46078db2181a37ac40f07110926738824915b51b2e02383f7053a1b1e2cb85e28d8b091c45446c180062e9442e8497133a10a44f28bab283e38fc09a8d488d4b1dfc05a91570e322b4435291c5089e4964297c52f13ad1a963bf871910ba02d44338093081a26c44e488ee8d471a44349c40923391a46038877f0e3221748ab8a9f0c9629522c5c92f265e232c46686170b1511fe76591cb05ed02c6058847f1c891a067e487c08cff000c5ce889517564f641cd96351abe3aac18985dd0b4e06b464e43338666229230cc80724250f760018b9d175658d46af868107b915f61818c1c86bb1864465431d8fda00bc43487e50fc600fc3d5929926ea3b0201fc7e5007e233418e835c864721a43f287ab0c3e15f446783232515197e2cc87ea8c334a643f146138fda00bc7a288690e16182e78e87708c0f388c35087ed0f6917de71e801486ff09741bf45d38006097452d8a5905ee0dfe4a5922106fd171630b85b983c201b2126c34d12e6266c1b1845515ba444453f824c82ef05dc4a1429388aa456c149458b86a600522bfcbc5037515f630f87ab1195159e24e80a718a641f22adc6290bed092e4b2834d10ba314c7d4899b0e4a)) (q (ReplayFast.packedGroup 6 0x164c29980591a6d017e3e4805f092203f4019800101862a545918001145e3f7c5de8b2716322cac57f89091886090436f86dd08b6125c24e89d5207e3dfc0808949069a180c08ac6b7150623ba080c6dd0dbe212433186ef159220c424b8945048227544a440fda77246f40008a9500be2caca0e84fb1885017e01987c90922017c07e83d300022a540c3826f145e3f7c5de8b23164e2cac484865918863dfc41884b90bea1bac58f862511d623bc27991c1128503fe1a6895b066503f60008a95013f00045938b1916563d8458d405f813e017a076cb4f20c62d3204fc471078e3cb202fc001152a017c5918b2700022cac51791bd154a2c6a02fc26f0922017c286873280bf1d7c00087630f0a1d6c54a8555127220c42424017887e2d32000c001002e007408080ec802f027c0768001003a017c57f959b00020074076809f002e061a04fc0010bda2c8c03b809f000103b605680ed000200741cf80fd125e415418b835b165e1f240c387b306ba262c07f92c900aa5774743889300fe1fb40f0884081ff187c33581a501c212b43a7812081fb1a1c00e40ed800217b404fc187013e0c5c3d9835b01da2cbc3e48b2305ea181a076c001073e00740c3809f062e17b41ad80ed0f6603f402a86732bba1924326810d284103f6000801d0bda0c5c1cf835b01da0384329810d021601642c986f881db094cab840e18a5214b4a0b8010813f061c00085ed003a0e7c8de8b2f0f922c8ca2586590f660d6c303836d06b61ecc08286531e5a505c2f885330bd2233c41a815907d9021665e8e6d10cd0006056800080b314a4740401780be24bc0f183bd273a005c05188c2802f1e9443a80150ee6027c30b82610a6a232c07e883501c234ba000c187000203fc08a812b079a0164255801680b3061c00080ff00b2045409583cd0f4a3f6402a8017045a0f2c7a380a10272204c41a88271cee021441f88ad01da0ac43a7859e810b054ca67929f01aa0644042413980aa08b41e58f47014204e441f886901da14dc6e887c481db4a7c0ae80d501da062c5978dbd037508b623c8e1082731e9466094cf1b8e057494f80d501da064403d859b0a221d4c3f18206802f061c00080ff022a04ac1e687a51fb22cbc09c8cef07a208b400b87ed14ba1f22116d2a9107e22440868398802f04e41e88017021a09841cb944f01da01ec03c8511045a1d4a09ccb2f027220fc448963f121504e63b98c8b046a33a493c8385163104ae0c387a5198200545f8961d1f46005c3d2866d02550456000805901fe061c09c83e909221cac44a8a2f0f922c7c35386290cba18fc477817b070218f492388eb12860bb417d81150e522aca1e6c0a10f4a33041a14139925e1e946608875002a2fc4b0e963b19f24064a67877317960d4c7d1940d0c3a015c41a843914020f343368eb9027112ae00b83d10867043423c839681ff03fc59742e18cba0e0207fc2e101fe0f4c02c8a2f0f922c9c58e86a70c5223bc475840b081a341c84f825d05e711fc24e85b50b56260c64142e181fe01643e48a2f09220f4c000818705e62c7c1708469086612aa170c7c9030e00041798b1f145e12441e982e109572b94314919324124164244c195128510ce0ed892f0cda040cabf8711037618740c4867485c324bc33681e31b0a0d4c9da82e107fe3bea179c3e905e610ccae28052886748dc33587b10c3e24bc2b8850f0a5a19d400a83530b710bce91b866b125e262c1ad8ed30cea078421985b881ff2cbc3e482f301fe01640c3872b112a28bc2448b2685e703fc179805881ff2cbc07f80590002061c3958895145e1f245938b1b0d4e12ac1f4c92f03b6187c61040ff8f9203fc1f4869b00b2061c3958895145e2cbc5938b1b09572c7c3c588eb11de147c203840920b22aca07fcb2f0f9200041f4869b164e54340c38b1b145e1ec434d80ff1652147c3c684ab15fd147e47588ef081248643444489963a111462f92590d5607960f2923287d30fa402c81870e5622545178b2f0f922c9c58d8b1f0f16486482c92092326101c204868915650fa60008059246e55d43e442f3aaea565a02cc18700b2000417983e887fb0964ae442f38f4a33042448cef07fa058449082f30d8621a4409830c87fb1e9462383fc89131e946608fd91f4600540b089210bc61b0c4cc8ac1106a56521f4cb2f00b200043e48b1b030e1e94374828b15ca104c5f883e903322c74a859473088a33fc24f4413963649e458c845522223bf2145c66d05150fa63d28cc100be2fc4a0b8cef03b60434244857e85171924095ceb90c9901b647587d10d36177a02ccb2f164e04ac000818700da104c7348b290e422c743e48a2f0dd2493c683890b1212349c21e9521089e41544b380590bba17843e887d918e20a2c0fc8d0e80db2c9c1e98001030e12441f48b2900da246457f441b8cee259a209c813008e00643618999061a0b2441f962087d3204c0c0829d08364cbc49086bf064e2662036c98b0f6601b497f86c3106a2602095c12b165d0d7649787b306b609ac07f412b830e1cac44a812b0f92542c5178b27163a2c6c222925918be23b435c81e5a43e309c559412b80021ba40c3812b03ca2c9c58d8b1f1cd22ca4390878b0ec2147c484890b243211644b341e5925e56ec0f286c3106904ae000892f030e204c0f287c9164e) (ReplayFast.packedGroup 6 0x255a0c0c071010a2c2c7918b3882bb206c3af95970eae1c2c3ad87d30ac61dfc38c83630422315c4858c6b184e39b456e8f210126109c00389571352261c26f81a3210e1d02095c6a3171a1b640944121a2223d2a07dd3c7121608d421e836e815b2e7c5c58ebf00bf1a84333401796b2521c00b400f93922d4451b8b59169e2254352400996c628ec5b08b4716d62d7c3bf8071010900060078009058a002458e8001165603ec57f8341015a2cbcac687c9145e017ca909259205e31ac48684a5238a048202fc001001203ec57f812b001e2c74595834100be2c7c432804115ca0f44afc8a76825702b459780011656002458e87c917f651cca8589071e6103ee0078001001202b40c387a916562cbc58e958d0f9228bc07d9521121649648178c6b121a20fcb3786d31b8e4d340cc8121820201644b340fb815a2cbc00780091a1603ec41f9472822b1974330804c81f7342c5df8e0b1c21017e007805f030d03d626482d680ef1ed4426400f801e2cbc03b8b2f0f920dec0008009145e2ef45938b1d16563f7c7648c43089a1804927824a814f192428d890080ef00240008b272a424a6a025c4191cf500ce4cc8bff1899002601980090f91007622c8a548013012c0048077003a029c18b80f5030d029e0048251030d01de03b812b014e2cbc5728a2f09220482053c12b00ee0454004804b1fb24e145178b2f16322c7c572923f0f3a180407d8aff009205740538181069a1aec4c488ee8303202419e88ed05d23b8a0aed1c509f103ee00080090096061c0958fd9270a1ba408a8b2f15ca104c03b8601163e1e7458c923f145e124413780fb1212242c0ae81ad087a05ac35d80dd12ce515c47786450ba20c144f88edd07fe13cc00a84c71c7903ee004804b000220fc7be966f01f6073c40f899882bb48fc91e80fe814f029c24e8ffd121104ae03b8009092204ac17f8a2f165e2c7c30c89470c521a9c90491930cba467c4a141539b2a2922095c04b0cda078c08881150012061c0008fd90c92193429b85390206285416b812b165e2bfc58c8239163654f4157874d0afa42b209cc65d166904ae1e387a9069e087208ac009030e012c248837b04a201dc07a8ae5145e2cbc57f81150243251c30c86292326122490441158f3e28bc57281870e561ba47ec859d163e012408395351ffa1b944b389f310a209fc11b8993207e085a083d01b1212243442781a91342251207ac2511f723532061ce711ca9012e3e480330096030c07a801d1f9a0c5a07ac04b0186000454a8009145e2c8c5958b1b15fe1e7c89080f515ca041c58f860300921e8478d83cf082a1b7c0804107830e1e9c80c8531107e1ddc358890b065a23bc21e83ff00be0cda07ac00116562c8c5178009237a0bfc58c8b1f247e39bc33186030f420454080405f8a621e9c6ab8f4f0ca5012e0008a950012012c1cf801d00264e2c56290ab16360514594883b139e05a4a088b2316561ad48908a9d1d55012e137800900022a54248818704a228bc5918b2b1632012c17a8e6f224248fc23989ab11062c6c07a8b1f0c061e74566805f107e3df4b3780fb0fda27d207acb23000239bc57282f5165628bc07a88db06ca0d9c68b83d5101229ba025c001165609bc3aa811105fe2c7c33186030f3a39bc890923f08e6125c4a789d500963d32080d121093a3d641a640f5985e08d41c480ef247501669838619157d00263e48b2700b2002403b80f50002233459780051652040400e8465237a041c18b8121002226e431486a70c7a13cc0c14101963601dc02c80f5165e28bc4a38100824341541a3410180b203d40008077165e00145948fdf0f0a002400e86e920aa0c5c6be890b243210f422c801112ce16642e8922f0fda548a04fc66b01c2192202fd4d506922292004c07700b21ba42488001013e28bc07a8bbd164e2cbc7ef8005188624240d6805f0c324c1c0908b190422390424e84970c5e26d491e8009069a35e4356872311de160c5534009842211cc4f389ab093a26d424b8e410c5e1864002810106921ab445288ef0c0a05c422f868b0012160a090d3070c32310c1e9849106f646f44a28ae5048a2fa433086290d4e463c40481950c7a0364503405f964e01dc02c80f5165e00045de8fdf013e310c48481ad087a001459481870dd2017c57f8107163208447844107820e266435f9281064d017e62180051652242430081ad145e061c374849104de017c5728121163208444b38c5310ba535446b819501fd04860c089b882370b244cc41078032056c0e78bff0bd6041a04fc077164e016407a8b2f000a2ca40008bbd1fbe24245178b1b128e310c22b8459087a027c374896720aa1744629922f10ba3ea457288a50fda1c8c39295230b320044a728aff01de09d43308a6b1c42046a080c785109248fc07f407780022caa02fc3c703d101663e48b230202017c02c85a5000228bc03b8b2716322b945958b2f15fe35f41fc82410dbe1b7446b88d90de90406019826f00be01642d2800109222a547ef8bbd16462c9c58c82f515ca2cac4848c4308ba116c36e8473092e253c4ea84b91062013c4a486f10706047202cc03300b103f60b68471238e26e202cc05f00022a543f78a2f119a3f7c5918b27165636d40028aa516522c6c02c84d307fe4bfc477869b17fd016623289b90022))) (q (q (ReplayFast.packedGroup 6 0x45b208ec70b0ebe1dfc90f87ed10361ba482a896704fe0eec3b681bf034e06ac39993850d3604743c091ef0092236c2a981f307d50336000870b0ebe1d5c06686d1278e242c11a843d2b8d033682a822d0eda198444a875f0e161c643bf885d10361ba439989150f02344410687ed019a1bfc7c2878f041e16c44458608819b00041da875f06b6095c32888772c1d027e04f80cd172e2e7c5b08b4f1496520c0decc4318be496435c81e4819b027c07d80cd174e297c5ac8b6b0496317c3f6802f10021a6c3538bb120aa10bc1dd40cd813e03345278b5116c653ac0d4c40518be496435c807100c636cc33b8cd9093d033604f80fb0dd21c643bf915712de475c42e81a90d46087401781bd126250cc066841a837b1a8c3bf9157043a1fb438c8ad1037a09fc1dd869b18be23bc5828b5b0812120c8f7427f8cd6359c324864d265e14b42949497021506f600090550a7e1c6413783b70d4a2bac33081bd16b60eec2818d5b0d36191410689c711dd06f633587b70c3e359c9958bf68353027c38c877f10ba475c568896f22ae03ec374837b168e003c23f8965249e41544868aaf06be0e8c2418ae9037e06ac4ea88dd0cc204642e180c112c5027e00080fb0dd209d404f8b97173e2d3c525921903522e6c9fb89471886242421e845919a2571a0d4c001172e06a4586921914961ba444a9055125e3b9c579866104fe23ac476869b0d721aec11684070e2601ac5b881bd13da29c431d904c84ff2e5c0e99193213e18a400e86a70812101c31e85b52bbd06a690c8a4b0dd206a45cd8947188635f421e845919a233da0d4c00108da292c1da892f06b609ac128801511d6482447685d10d361ae454e85eb2801027e07d827503522d4404f8ba684eb2ed497796cb08da041e1f48bf6813f293c248837b00e2027c58782751746362483386010d764154116834d15ea55945b98567009254d40834275949e1ba444a905515ea1984129822d03a62dcc47580490a0636ac35d8d3484a7198431486a7231e293406c8b80813f027c4008ba306b6094204fc26f11d623b435c86bb013e50f42e341a981f61c643bf896f15a206a45ac824b10022ec40e990550c521a9c57e8a4d11ba0dac5c0425180023b9c49783b504d608da125c7190efe570c10e42378fda00bc99788d083531dfc4b7871901f61ba429f91570352045c3519055043a074c4798bd9128208b449580490a063d6c8d6878f041e222a116c88d0001074e000802f076a24bc0e986cd2b7506a6000877f22ae25bc38c83b501f641540d486a3013e015410e87ed005e074c3dc892b1ab6083415882ad06aa37547a4421d8efe1c6456888ed25c6102427e82f70c6627320e9c001125e0ed43f6802f0d9a0eea0d4c0010e321dfc42e83b509220dec4e4816f125e3b9c1ad8b5304d6074c997936f169103ee0d4881b0ebe565c3ab870b0eb648647368a65093a03ec3e7883303923b7c38285ce81f71d7c3ab870b0eb648645328e6d092e275424e88f90cb21c6440d80fb107e21dc36881f10dfe080c2e187ed18e61eec540816b1e060d320f8c001076a1d7c385877f097a1c64236835b03e208dc32487ed0ce61cfc9718d110f6e083485d8d09055107c6137870b0ebe1c641bd851b01c21d946fa873303e21e020d4c1a925de25bc116821d21f250b400087190502202c40691d710ba091404286a316be20a425e840506960b6a122c281169a20f45a385d512c22aaa116c00103524bbc4b78491045a2e5c5cf8b8b169e4f7c68b86590ad22a9474287ed0db22e6c101932f10da1ffa116c1a925de25bc1168ba7172a2d646eb8b1712b23ef438c95c3197a0f842418977149a237431f863d06d6052c06f422d892206a4977896f032201c411688b3171a225468b86590d6232f41ef921525a2036c3f6802f0c963314101422d80e2455c38c80fb010a1a8c41f8fc71eda080c3f68c7325c618cc0b584fd12a9080e00083b50bca332c3f187e50b2e0824a0b836e835309bc0d4821d21f21dfc14090f9100208744b7942d101a080a10ecb8d0d6258aa101c6a5168e02145af41a9800211b40d48bb52d960d6c29080e10136062ca1596cb176a1dec1018b8b27be345c74287ed0ca6043411642038efe2d445c680711a2e1ac465e8e6d07be48541a682f70e6e1ce4396849d136618f448588db0ed60c5418c8202835311b44b781a9174e2a545ca8b59173e256444a835b197a4b444758e850fda1bec504821d046f000425e86490ca619cc08687b7045b4cbc289421d8e32146c07087610b422dec7f28862835325bc2488191035203a44598d17197a39b45329219154a127410bc6fb173506a60008491032225bc1db889503522e5c5c593df2432345c32c8cbd1cda299428f88ef1d0a1fb406d849d07fe101c1a685b5084a19140de80d719720de4a0b8597284d06a60008895092206444b783b700e206a45c68d170cb21ac490a8cbd25a21fb401780db07be192c485883f0bca3aec5db941683530004038835b08da03ec3518085107e3f1c25e81a90c92194c339810d002a18540f4c5970be506a60008719076e146c070876500aa2dbc11a9616832327245a88b4d107a2d3c2ea889523ae345c53288ef1a1a02246d08472831720845d341878d462d82003c01d0d46427c59d93bd06c6115456e80071e7e) (ReplayFast.packedGroup 6 0x2272003c3170442565c00380a700021d8c471833c814f000418b81f70eda08843b1959701da1ba40038b4b0a7a029c3e786610882238c5a586290ebe1e1440d870b07e61c645fc8a4d016e23749718cdf06d607ba053c7630ebe1e1468c866b014e1d7a0fbc221000e0c5cacb876303ee033419ecb4b0c521d7c385891507e602dc60541f78002001c18b875f2b2e2d2c0fb87d306c618a447188dd0e321c2a04ac09505e90cde3539504862f033418b43338d4e202447543178442001c5a583172c990c9e5cd8b77012a12ba18bc0ed000e2d2c68c82bf8d4e3a12076c221000e2d2c15f80ed1036565c3b1875b0eda26dc18b87cf126a18a434e8a8d07aa15ac37e954715250c5e3b1875b169618a434e87870c7a15ac06c80cd00022d2c314875f10361c2c1f9899d149a13f463d8559046a274c2918e0481db000447182bf0442001c5a580ed176a25bc1a588b3241200bc3e180810d4232f461b82ed0c52463c31e85b505ee0d7c4ee8ad50ab60da41c783db09ba4c82182d597169618a418242bf857e1d6cacb8007169618a432c869d0c7a03345a58629122a0c160fb83f2857f000447182be85f71bf436d8a3485eb295c1c042bf857e0444110800716964bbc07682c505860bbc96c9209016e0bd2161c00103ee003215fc0010442001c5a582c3057d0b1605480ed0d422e445af93a317150b0e00088e304420b0cb488111000e2d2c16280ed25b2482417782f585ea02060408b9085eb25bc0038b4b0d4230dc65e84070c520e0492386950c7a0bec6bb8603069a2cec46c80c3088d0bbe5b88b771c6e2dba162cb4b08e2380c51e80152412471c01742c3800208840038b4b01360afe471964c84430884162875f000e06d440787212b2e2d2c16182b58cfa1f4a154c9230c3e1edc3388ed500a215cc2758cea84430b1415487cf000e06d440795970ebe2d2c3ad83050dfe1e3417a876d136e4efc54282b50e66088454682be856b26dc49a876d0eb61f3c44a853d103618a434e83d51ada1bf436b84472a8e0e4454b82b505dd07de0fb8000860b033416282f5136e0aa449a876d04de1d6c3e78007036a203c3af889516961c2c3bf869f073a0c14acb881b0fa626f442b81c90a5d0c16385875b2b2e2d2c05b92e30c521e1c526814a85eb000447182c5000e565c5a5870b05ae0b6e4ce873285af18a472b83f2858b033416242cd984a0e02162c49b000d0b0e4918350855b00bc47586a116be00945a642a9807a001a13fcb4f0cfa2cea127c00106b60f040f190a7049e124a12bc02f049748245a54249969e087656889728433198457a41bdab7e1c4a0d4c6e91122383c635883f10be17943f287e312ce16442cb8199002a0b341618999043201fa003c00111c6001a0c8c00103c60f0c336813e82bb028c92a85fc829f2ce4519805e80f7000449783b500f60784361928f123e505a09ec0e3027904ae0a78b730f462c3a094ca33128e2d02089c895003a0444ae284f5166a28cc17040cd91c60002033c8492479003e2f59416800f019c08980cd19d2001c5cb8b9f16c22d3c52581bc800f019c08980cd19d2001c5d38b5916d62d1438c877f080a0d8c8c9925923462b446a083e307ca13b4637400780ce044c0668ce9001e001c52781a916c5001e0338113019a003c674877f12de01c40038085013e06a4599400f99d22d4451b8b4716621dfc0078fbd052249648ac88668227019c3af95970eae1c2c0ae87d30e321ba41b188dd0c52027a066c067019a1ba40898b97173e2d3c5258b3b000e027e22a8363013e3692089c0cd0dd2019c0948ba714be2d645a287190efe092c1b1802f1002202c5d891a311ba18a40898121270a2dec0108afd00aa356c11b812b162d04a606686e900ce06445278b51043a04a40388253128e0e0210ec0012aca19840068af482532d4459e845506c604a404fd11118d6027a0c8c0cd00ce1c643bf853f22ae21740c8821d138a115446f421d8dd21dfc4b791570d46087401787ed23ae14fc0898121270a015412482370f7a162c0cc86470efe1c6459a85031ab62c04107878f1116413211bc001125e00bc1e0835b14da1b34ac0823684932b9c064824715b9064638c877f15a225bc066849100ce272459891a301f607940c888eb11da1aec4b941e590f2464a0c8c001005e1fb43bf87190dd2044c5a485031ab60484574805502562c0c20e835b14da10b41f8412b841e1e3c509904c8243000449781e3078619b4366871082270004017892f0cd6187c1f495bb0e2a08dc26286cc81f70004acf8661001a2ba2066c0010922019c09880cd172e2e7c5c58b4f14962cec9de93df243239bc5528a6506c62b74790885311de151c49f840e819b019c0668ba7152a2e5452f8b59168a1c643bf92d1112a32f490a836315a201ac17b824911ba283c1ec876a819b019c0668b51171a2cf403886b1197a39bc90a83df06c60482066c0670e321dfc53a91d715a221740c8812b010a2ce48598363013f456c4b34067813e1c2c3af877f0e321d5cacb881b01f6486442e80cd0f9e20cc45e8db310ee019c97184fd122a0474314801d0225047682a827f085e1b0c63940678e161d7c3bf8db310ee309c62180630e32217490c881b243e0474314801d1d96293446e849d12e227fc1b58559102213f40338bf91d46)) (q (ReplayFast.packedGroup 6 0x2d3c38d8ea30491005e00b812d2c9a01ca096c073002e023406488950d4e4f8c62f807114762d6c12982e08193567c5a484af169d030e61e8168802f023400b800700e6030c3e08113019221ec1ae87728193001c00b808d01861f04089807301920daa089c001076a3114a6f8c550c42042c43e94ce8187001c0468017028a01cc1378ac503da032443d8d2505de4b64353920902d623bc04083632bfe161482c82ed0ede15ac36d86950c06030caef40c980e61f0c0648349051903260038755176203245aa401780e649f400b40e5800231cc43487ad1f4633046e394cf002a03940a8401780e6124444a8007007a023400b812d0f8618a4353828102262e7c8f78b7a82271a9c31488950eaa044c14987db166a358c59d428181f62d246b18b4e825b023496c86a7241204b4405880d0c523a941c0825303c9005e0008007007a21a444a849100e60dec1da8017125e3b9c846948b0fc61f9416982f12c7a525a00bc08d25b2482400b86a711de0bb43148ea50702044412980ac81771a6c5a58815070617ac00c85a3050101ce05d808d00e602a434d8b4b102a0b1c1c141eda4d207b211cc3030d362d2c40a82391b360dbc163c0190cca4e34140c7130e1a19b4adf42398002385c9a293ff2ba507b647588ed02fe05145aa8b49169e1804090c5030b8d03261498b4080e7000405d808d028a001c09087ed132223ac34d811703da03242f5801900e63be43ae40c9800202ec0468007169604843f688eb0d365174111811703da1f0406483b5001e0e5c622810a83db00043f688eb0d3623b41ff8991008600645ff81dd81a21a62090c007169602ec0468145067a048408b80c90dd201cc00c869b02d6027c5d88d89173d01ce3748057000e2d2c0cb87db1b1e194c28d8073013e0eea0cbc001078619b40f19413032103260468145152a065c0f68111121e4f7c11c8455019223cc53f41218002001c19e8b4b017602341e08121022e077434d88ef07fe07b435f86c313321a640998355044a502c067805525c253a415841ed800202344758a950262065c04081110a9639b48908ca91341077628a830302aa0d4400c8bff05360a043f24197952a0e3c33990c102d723acac18b4082ab0c0c0aa83430cda078c00c8bff10fe0a042b7415580022d2c3f786270e964c740998ea103ba039c1a7819702aa0052099c001263a01fc34c83552816038a090cb4b098e16f428c40bb800e0484434889516961f0c3aa80bb02d61fb44768911022e48cc099416b9696001c3e1875506061f8c3f28591022e0a0400c869b11de317c488813385262daa05dc007024204cc046826903da415408b87db01761fb4639923302d62d6c5b08aeb160a36ac1e58d108177001c0908133011a07b482a87db022e21a418187e30fca17942c8828100321a6c4cc93e311de23ac62f82c7101610245ad8b0501763e9c8f7862b00590a062f2828100fe52ac1638bc500290a062f28155292e05620f6cb4b0fba0c7414041bb8002440455c8261012e038ca2741338242001c5a591e3090e1eb44348771299e3e8c6e3934d253e2f1432681bb01aa0064099870303d90e2643483ee82430234003819b04d22d2c3e1875507120ef43f68c7311d605ac0908117078e2e7c5bd8b1715fa344435c83cb98763e6c38e8d2c878f1a6c44a838f05262cd45808b3b15ce35ec28185f514890486003889516961f0c3aa8121022e2564149890e877b001c0cd826910d222545a587c30eaa1f8c3f285e50b22575c6cc87790a36045c1ce87db00e60a4c1ddcb7b162e00846e18afc85270d8c149439d80024c741e1837901c6039c5674073966a2c0459d807315cd0e3e487867321810e2600083b5067a1fb440b88eb263a1a6c007860f198218820cdc8690f5a3e8c6e38f71299e4d3494f8bc501aa178c443819a811b0334046438590f62d2c29881731cba3f244648d990fca39142e084f681e70bfc364408d81e602340038fd901520e0e87c836f85020c5e40088a8811b0334003808d02e62d2c2988317057e2d2c43d8ed706bb48246cc8ca2862f2d2c3d78f8f057d023618b927d062e03cc04680cd0e0d02360668001011a00341ae8006811b03cc18b8991000e1fb4475869b11da0ffc0468001110a0ed47ec87ef001e08ec45d8c54811b00041da85eb01190c5e00380f3062e3f6454a80cd054b3a14a0888f527be22a4ab082a522c10dae934920886d32a5402f8b4d128e2e421a4c129128e307c79043178002238c18b800706920d767ec80070fb603cca158a9511ea14c4511956316722d046d083df13410d4600080190cca03440aa85910d310d260008007062e12443ed942b067a238c07980071fb20d1e54a920900be020219ec001076a0c0c2654317800200347dc800684fb000430f867111c60f14028968b0ae6172c38f41d98002187c3d58671078a014476a93b104fa14ac18b80e303b10c5e43a932900290596000825b076e0592079c0071fb203ca113c7ab10ea376470f882b06a60d6403f80150b961832110c21312e507de0008ed3132a4bc2079c00101e62d2c0da8ef081e7000407980071ee6238c77740f38002001c053800d1ee6238c0038e85005e256441e95631e4203b40798338814f00043d583b5188a14c49c580a683df3dcc11340ed9a2e2bc2053c0011982) (q (ReplayFast.packedGroup 6 0x1f433986490c9a14cc75d810b0726086c328407d800211b40708ab9020a0db411a86530a3614cc2f880e301aa056434c807d1baa016c067cdb7011a2f7202dc5cd17fd006e000846d01c21744471835b04de0dec24887b70a1a016c353801b019e2e2c523807104a5033e742826d019d038600095d30eb9033e30a886d119d031657a8afd11f22bca02dc0010a1a03843db88e308da194c08680150ba2185402d80c5107e02345c68b8b172a0ae48eb88bf12150316000805b06b6233c2f9882b0b82164c34c81ff019d02363588e8480b721b40f4401b95ea2bf45798af1076626ec3588da123ae11ca00bc29902620002007ca2715ea2bf45788cbd0d21001e00088e3000e005c007801b011a0314399959702e61f4c1b18b4b01e21f3c41689bd0c5205cc3e9870b0ec61f3c11a83631696206c3aa88dd149a23fc38e805b1dae100c200851b1fc60d7c42a8fae81e32d2c60b870b169623fc692899c818b1974399408d802e1c2c00d876311c2565c003800f02e61f4c1b18b4b018a1bfc07887cf070a26f47988341101e20ec47388430806229c78a8f410b5a0232078c0011696005c003800d0eda18a429895970fa60d8c3858b4b1036237452688ff0e3a349443d8fc911921d6c11a8d990aea44fc63787e501e211444c885c10d2e01fc22382d910dd03165a587af1f1e3adc407401b802e001c0078173169606d447f82b52b2d003e066801700361d8c06287572b2e206c003870b20ce003c3e9856306c63dbc6d28bd515ba3c848ad8c6b107e109c0498497130e267c4d481a114fa1a0c31781f907d506861b181a303f20af416f80652a1d003e00b87572b2e006c3b180c50e661e7483380070eaa0dec0079307003a024c4cf81a10f9e4c0c6d9875b107e045482a86ff0eda0d04b3941a1802e1d5c00d8763018a003c1ee80070227044c56287c0801f001c00b801b0ec60314399879d0eae1c2cacb881b0cfe245432e800f0f9e20cc6d98063107e045437f87c106821dc4252851b0342195c4df411580020edc12d934529fe3e0c02a82a70215003e000865d076a0cf43f689911f3630ec68a820d01ae1a6c1bc931d0b22003c2fe8ef918a9031606680170eae565c0038115018a005c00d87630e161d5cacb800727161bfc8339307003a1274314881b1fb23ee43ad8787136e1db436c869d1e0a036454586970426097a062c0170eae565c00380c5022b1f4c5ea8add107e0d82062c01700361d8c38587572b2e419c470881b000e1d541bd938b0dfe03143e7883300c60d047988c6b094a44940d08093092e1274239899f12a62a5c45a8f2b0a0a341408a85af1a2903163b187570cfe0cf44c88001076a4e2c2988fd905e23ee404f8e490fde0e4c0f3826316b9006e066801a813f14c4062401b912a005c3ab95971036001c3aa870b00361f3c419822b0e661e5c6d98063107e245432e809f20b2007431482e723de530c149895f0cf61f4c18c830f062a27e424f83eb0dfe288446c85d31a21027e00380172b2e006c3e7875710661c2c11587330f2e245432e81c90dd2027c00380172b2e006c3e7875710661c2c11587330f2e245432e81c900c636cc00086e9107e1ccc82a876d00aa0a0437f87ad076e59dc70b934507fa15740dc934c85030124a9a8fc3155d07263ab870b10361d6c92981c906721f4c140880f11fe16a469c8bd106990a06000925300c636cc44a87550f86478c4af86ff066a3e94230849f094a08343b683ff0dda0ee480f422b802e006c3e787572b2e001c78b8db28037005c38588950eae565c003875506a21ccc115899d0c52006c3e983631e2a0a4a00dc70b0e661e5c48a865d0c52530c494869520b2415448a87330e16225440d876d00aa036400d86ff209a279c4f4894d02be0d341758f5a84571c2c399865d0f2e24543ab834f0dd2027c000892f076a0a04366869b0d7e08ac322931d13bd0d3e38587330cba1e5c48a87570eb639b41a7873305e204143b680550ce6006c37f8db11b850d4600b9597000e3f643ab875b1cda029c1a7c3390fa50bbe31486590db21a749078506813f027c3e9419783c619b40cb870f271a17f2096cc2506d101ce47787f70c89005e00088e300e62d2c00b82be811b18c40164073802e02341468017005e23ac353812d002e02340a29649054a1244039802f11d61a6c1774349800209bc1818bd51216034c21e8e16860705140178f972c8636ac09042ef80021ba4b248007013e034c1da82ef0f823114178810d0216598433242f180020ed41cc8c550ca611bc76d40d39172034a177c00105a7385c21e8cc503f904b600b808d025a0a3601788ed1c020a342028b5b254a2d82146cb4f0e3612ca126cb5b0f2e2d82096c017000e008c3538007011a005c096849104d201cc16380230d360934374828105190b1e0108ece851b005c046809f166a2cec28194848503000449783b51dce1c4c0ed887503fa18849478589232109360178151a7be549495288c0825b00041ad80070f5a0f0400b802f011a184409688ed07fe3a140a88249a7be1e5ca92412d8002001c3d683c104de124400b802f011a1d5403988ed07fe1024203812d02a324bc24992f10e1201540ed94491d3104b601788ed02d223ac460890f12b24f7ca928ec70a020932039c02f02d23a14476817f16a6) (ReplayFast.packedGroup 6 0x389c130810a827f029c0014025a7860002004c6ff07621db2001c0070006002467480630002238c0038175031e04e49888895027e0e945988b3d14660e0491980250fda06a209fc001000e05d45dd9313031e04e4336826f14762d8c5b0877f027e3b543db80450c9904e69898bbb034229a41d281388343000476a87b7098105d6003818f019a05d20c7c7cf074a1f4a0bac0070b1e05d41d28911190105d60039311168e28ec5b18b6116be2ccc358890d1b421b7411840638e5e2daa004c003000e002403190550ea1018e0048003000e018c3e783af20aa1db209fc1b716b5018e00088e3000e000c0049055018a063c00380030012415408b80c5112a018c0ba896f027e0e020bac007023a0ebc15b8ae8823b19845754063800e4154062826f0dd206844b7811d0fd206dc1d781751a0e2ba438c85031b56018c2228405249e0a841ca8967034e0f920dbcb4716c21c6460d8dab00e257fc15088671586192c00581f3121a069c4ae411d823a19ac98795130c91068682a8655270a192408e851b1b764c3a0c7c77f030f2bcc1d78b60827f0ebc0c38b46822f2e0c5b540c595ea0ebc5b140858f9e0eb437f401f8002001c3a882872202007c973843a80130004004800700061f3c1d7876d0ebe395c1958ab922021ccc11a848b0f16374428d8c8f019a1c2a004c001022e000c4718007010a5b2c72b8009075e031457840858d4e25bc2ab9209285a43e4ab3880d1016427c05a80850489045e0018007022e033400483af15d2090c57841178002000c72b832b220204142458653036e364c2f140038002001c1cf80030ebe045c3b683b107521bfc3e988e30e161dfc0c7813f0002238c3af87570e660d6c497826b1dce1c2c0d0880f1a9208d4328820d0f010686497932f11a21fb46fe418f8006001c08b876d07621bfc1d487d306b60e7c09f892f04d611b45fb413f8002000c3af8007022e1db41d886ff11c61c2c38c877f07521f4c3ab95970eb602d45328e6d08521b044ed81f0822f000400187572b2e1d7c003839f022e1f4c2b183a70dfe238c385812702221d5c40d875b14ca243436f8230822f415400080030ebe045c399878b0eae1d6c55c910126c608d421e8d4918ae242c407883f01e1045e06680010ebe1c2c04d92ef097a0032007cb0d07622bca001c001001e24bc003839f022e000c7748c03001a19b40f1805700f704fc0818d8506a6135c26a931d087a1d6484a40038002045c007892f000e0e7c773905502ba01ec06680030f7a48243f6820504a2232c1a9886d01c1000e000905500a619ac1f48e9719a648dc00185c9263a19d4117961882bb2c5c1d88afc80f7000406681d3045a1ef403d8ee7125e001c1cf88eb11da1a6c1ff8713031e0d4c1ac84b501c201fcae3858902ba099a0c7c8d32482133a08bc001001e2254003839f11c6045c0d0812724b618a4353818f270a032431e802b07020ea43498b3d0d222cea0c7c92f1da6069441f890b087a063cadd41a18002045c471800f000e0e7c09381a100aa08dc92d8001001e015453688e306b624bc003839f11d623b434d83ff0e261c240ed843d2892123c4858097065e19443b3820d1b6e4af46ad92c483430004093892f18ea0fa4add81a525864b4c4cc4127800223ec24941178002238c1ad800f125e001c1cf825104d609d42368bf7022e2e9c5cf80210d9d045e000800f06b6238c1289209000211b407088e306b60944497822d11d623b434d83ff0bd61c246db843d12164af468892c480bf2ba41d48b30802f30c402f83b11455003e2488007002e003c0938ee90222300c0958c31022d04ae58583a71671045e0668001024e003c0038ee9001a04ac08b896f03422e345c58181172906860008127001e001c774800d0256005c4b78111022e124465e81a3021a023400d883f0341006e9de801b1215068607881a1003e14ec32981030e8a525a0d0c1a1019d049e000800f002e045c44a800711c60724088800d024e5b2c4b783808393496c0e481d196720ea457841c9997a39b40e883a9167a28cc0e48b3a83a339b465e8af5144e2bcc0e4ca65077d049e00088e304de003c08b8111001a5b2c4b78127171a2e2c0978b9516de2ce4859871910ba455caff8231072a2b0c22a81ab048e0e32093c00111c602340008117002e003c08888e3001a5b2c65e8127034725bc5d38b9f12b22d14010871915a2468c32295c303a1049e00088e3001e0034b65801712de044408b8491021a1b740d18127107e4ef44d9890a824f000400f80f1019e14ec2c886490ca64c740939178834706842f186651162062463992ba834316646c98270819f178c0678664821b0f246d2890e81e3165c2f185eb019f06246ed401b8dba26ca007c001002e045c2488895000e006c06788e325de25bc08692ef12de02b40ac800f00be0ec458b40cf8002006c08b8007073e033c0ac88e3000203c4046886d0b2e080c2f585e3031231ca0accb0b07622bc2078d41701c2571c1929023065a332c32f808c819f000400d8ab9020a4d8c1438e57046a082409586530a36364c2f887eb11c6033a00dc001002e045c2488895000e238c00d96cb12de03c40ac80ad0d26068402f83d683432e343488b9482b325bc086c111070103c6000801711c6001c08b801b2d9611b4070835b073e))))) (q (q (q (ReplayFast.packedGroup 6 0xc1b5920900e230944008253070102362658fd90f82044c1788c451d0a042c34d87f280b700040018017011a00343e08057000e049c6019593073e016c00d81e30cda067c0c881410276040c05180af0a721dc441f8bd5025102be00080152c76592c5f383730999028e000866d032e19244cc8539043e2f9c1a1408da0aa006a03ec87d0b2e2a4202dc00100361ba400b8003000e272482a8c051806049c46f892b074e053a00dc003002e12440038a950036002477481590696007409682a50e8a0cf200dc0010222000c47a87ef152a005c2488007073e00943e092d900fa049c09580af054a0434654801b107e023445987731b32016c3f2931d0e2e0bf411d92610871023654a822903024fda03ec003004a005c3e08a950452001c1cf8f2d087a242c41f805f26c21dc202fc00100062a54003839f1e5a10f448588b3097a4fda012c0010932003200ec0092bf60ec414140178922000c003826f002e1ba403e801d24b6059402f9251019a50e401288011b121e4429e88ed0d761ae4203816920ce256c1a688a3114e27a44278604804b49440b28145287220046c488ed0d761ae42e38503011a400200ec0010006026c012807d002e0334069881b2b2e1d5c3e985630e1624543b1873306c619744868843247e31ac0518629003a41648f794c308e619ec17b83eb05be384a069c00111c6000404d826f000605140698b59173e00845d8880111da362420486b90b8d034e00080030136051403e8025002e09bc07d81ed0266030c4a380a301a65044aff830317a904ce000809b000603ec13781ed0222009400b8a57070257fc0518349282103ee00080250006110c03e80fb013604cca07865d1ede2cd2099c00100060094221809b002e19745b888012412028e000809b02661afc5ff407d8002009400188e3110a01f448a8113108501f60008003004a238c44281450002385c21e937911c62b1403e8cc5058d017e02f8006804b033400080a3002e1ba41378003000e272446f80f1013604dc0a780250ead053e5da896f2bfe05540a7960682ab2ed45d18b970c02140c400831e829f053c5ea8da508aa57fc90c93f7155e1c648ab81ab0ed22b0a09bc92b16f5028e00088e3002e000c4e4905506f609bc23680e1014617445fb81370ebe1d5c38587330da212143c0893924323fec0d68560826f58242e88bb512de24ac0a781370af6563ca0886b91539053e3538629128e47bc5cd4137800217ac2cb86c30d7e07742f140178002238c09b8003000e005c0b281d128721ac46c49250815f30c41d4814e802f000400181b1028a04dc54a826f022204c447a80170eb6158c39989150ec615547368c6b20ce351c2a640178002000c0d88017026e04c454a8491025a0a9409980af0fda38ac02140af8b222ffc3f1869b107e02ba099c001263a1464021822302aa04cc0c9818922f20fb20d8c001026e005c0018a950922001c0068165026204b407982a4826f000400b800305a62a5203ed3612735005e0008003000e005c03e88e301e3237c1d4894080fb0004471801700fa000c00080550f72157423680e10ce6389c650407d8002238c03e40cf92721d7a03ec003152a03a45da896f139239b429e837b04de11b407085d111664864214849d13b601f438587630da223f438c8e19217615843a0407d9cda32f468b89a1042d005e00088e3002d00963af85631271005e00080170006026cb488111152a272407488df08aa243436e86df12de22cc485823127ed005e000800301365a4454a8491000e0e7c79692d9087a242c368812d11c601f2001c017004a000c0678001000e2eec98980e5031e08f4471828c81cb00043d689ef03b231cc13e40cf800e009400b806319d2000c3ee8001019e001c5dd931311c6001c1cf8cc500021eb4a678dc701c6039421b8e611d060de2072c7ad0c16234c465835701ca1c7a067c00705fe4c4a048ce8511d61fb41c4408d87522cd203dc5770001005e0008025000e0e7c0488ee91806003402b8017125e078c336807a802f00044718001000e0094048812b024e3ba4006805700060e7c0888c032b2612443aa88950262043400b86df0dba32a4046801b0f8621a407880cf10c216642c88307002a075c081813701ce0ddc639839d0fc9049e37f83a70fa502460008003000e0e7c3d680cd06b60244093892f1fb2015453682b111a62354434887510560c04ac04127800e0244001839f034e1eb4093805507fa19cc79e8015247636fc94f4127804a02440018001000e3dcc2988165019a48ec3808127037206c465c81a987fe2b1a0b2c7d307521db2093c875228502460008003019a0094003839f0136049c098809102122e7c4818bad16f60084ade40918f5a02440b2419b85b61c2a048c1031d7202420b2c00101360444003839f034e033413781652b2e1d6c3e985630e161ccc48a879718ae24340cd86df101e194c5ea894b0a36253c95841a78002095473c4165800203341ad809b0f5a184c0b28c8d18b6000407180d524122f120b2c7ad198100960128003000e0e7c0b2875102eb3cb4973810518b606ea0b2c00102ca385c9a2811525ce082a012c003000e0e7c012813f8002132c43985391ab20bc40fe810b0b0e4a3a012c003000e0e7c012813f0ce605d49b0864882eb000431095c718aa) (ReplayFast.packedGroup 6 0x1aec04c802f2822026cb1240999b56140c248800307a6026440088ed1f36026e11085c6813300046d5849100060f4c5898b4101222e8c25387ed11da08847cd40918a06090438c8ff11c0a468c28e802c811304dc5bb88010cda0aba041c0010006010c0038f01001a1f0402b81e30786195432e8141066204dca6b8f3d015e04ea039c001000e010c1148003092204441e987ef00be0034098806f00e602340418088811b000c1e98a4b17164f7c5cd8d170c0623bc30081770df9022600082290922000c1e98dab0112129c3f688ed02d2345c4758f9b02fe25cc1098b0a811308a4074896f0d620092039cb7716e254946c4405f80020f0c20b8465099e10ac47b40438002000c20b809b00be1c2c3998043169611ac044899c80870004001809b00be1ccc32e8915000e1d8c385881b028a09bc1e1841709220f4c3ab8843008601cc31490591252530c06b8379041a1e047cd91dd0eaa12ec40288b5247e03fc4e8884f112e14946f140738002026c039404380021d5c001809b0e661d8c40d826f0786105c088875b133605e402180ce80bf0004001809b000e105c248811100be2d2c23580830113249c53140838d4e000c1e992d9241202546c488071012292c0f2405f8002001c04d84910222017c038c6a7012a01c432e969a80e31a9c314800307a6362431e8a4b16e213fc19981e480bf000402f800701360514001826f09220f4c0388083058e00bc742941102d21aec35c897306060ba491e96251735020e000809b000e000c02f807380861ee400083c3082e19b4019822506aa327c09182b080e3000400181e30136001c1e186550cba04dc32480431e7a14dc1a1829d065204ec165911c80bf0004003809b028a000c24883d325b201bc02f8043184a0d1a02fc00100060f4c248809b000e051403787c325b22a54137813701d225bc3588d170ad236848de88ef11be016c40084b918862e5a02dc6b107be000c1e98ba30112084423940438002105c02184a6804b23bc47582ed00060f4c405850300e5007e00086290006105c8a68108800f000400183c3082e001c00f86ff0e1620bc0128057122a017c03880010e66000c20b875b133a006c40781851a7208341bc80d71f5e1914315862d0d6600b200fc0010006001c1e184170222016c02b826900be007c038c1e3125e4ed426884691b09007e44a849100060f4c00f806f805e3a14563816927be54940bf95610e362b446a2897280bf0004001841725b2078c4978191276a040c6c2405b8002000c00383c3082e124400684652006026478092ef00b6012c71d8c7318fa45d4092405b92de000c1e9802f1d0a36dc47693df003b3a8c0bf821c800f000400183c3082e044404d849325b2001c01d801d10361d5c38587d30e661d6c48a8797133a39bc007880f08923b1c69c81850ff6278410682f706f21acc56c403b80020d6c20b8c5908d62494a64401d84de007412480912d95007696c8895003a007e166801a803b2b1c0178e851a2e4f7c35d86b9025e171a00dc00f0005005e0178d170555003e00084170d95001e8de80038002238c00f8007001e006c0018b4b030e005c19b88010039007e00d800f000e1f3c1d7876c803b092c001401b8002238c00780031696001c00d80852c9a001c007801b000606d4102824b0109006e00780031696001c00d818f0076001c00d800f003e063c00181b50039007e003800f0036063c0018b4b003e00ee4c7919b1b35007e003800f0036063c0018b4b036a0aa4156401ba0aa006a00ec00f0519006e00780031696006c00e82c50335007600d800f00062d2c0da828d0335006e000800f00062d2c3e5801b058a0c1200dc00100061f2c5a5801705ae565a00bc003036a007a007c00111c6000c00b800700363ba4a818007002e006c007800300122d2c0ac86a100763624051401b8002238c00080170006001c00d806f024d006e00b80031696001c02d95030d4e007400d8d892ce9016e001811109220074161805e803b000c00b8b4b000e06d41029208802f00044718007003a005ca1c8003169605943538d8908a6494200ec00111c6000402d809b00062d2c00e870b0e660c2c4ce401d8002026c02d81110922000c00e8e3100bf000c5a592d911ea1a9c04a92091b12201c404808114962dc43018f272bfe0bea00ec0010136016c00b80030616000c5a5832701924b64353801d241236243e18807101202045cb8b3b14962dc413f814911061c8c2b588c680b7000404d8003169606d412788e325b2007c385873301061d6a00fc2570005005e00088e30002000c986801713f62ed463d823508e228f407091c7003e1c2c3af872724dd007e0008003147a11c407091c7002e27ec5a5801d8d4e15ea00bc00100de000e003839f002e000c3a88bbb02ea001c00b8003003e2eea001c00111c600040038017003a4c4c001805b1c2e4d14973820b022a00040038017003a4c4c001805b1c2e4d14973820b04f5016e08b8931075e250200ec00111c6001c00b801d031e000c4c7805b05fe366c400828d0152482405d823880b7001c00b801d00c633a4001898f16fe0e9450e8b3c803b53fc00088e320aa000c5da805e80372d041d38b12802f033400b8003000e0e7c00d805b02ba0024774800f003a1f6c038808c81472be41d88b1280e3)) (q (ReplayFast.packedGroup 6 0x26648f394ca821b2e7c0178bad1d9e18cc38d83091b5a08ca07fc0071c5a039e00180e701f723bc74283ff0047011c011808a81cf4bbc4b7800307a61a6c04593ed005e36dc3198ea311da1cfc39e8ad10d7625cc1af8735167a032459f408b81160002064c85d0de5028e3f68323005d022e02380a280bf415400b403f80be0002011c11b07f5005e44a8111007e0324022803f04d2001c3ee88950116005c0318bbb00e60c740118ac72ac24f7c069c0892ac5005e01f80030082005a045c0070222022c5cf40178072005a01fc045000e2254088803f173e3b84045cb1716d61f9c5ca921514be25646eb892d21a623bc92786fb05ee25444f482850e76083c3b5863c807f001c3ee8045112a022c06980e70f5648243f6803f005d039e353800702224bbc47588ef05da25bc25080bb07020bbc3718147171a0396206886681a7000400180d300bf1eac02f40d380020ee426180028117001c3ee80451cae2eec031831d11da010c47593df2ac655840448799096d022638d88eb02fe000c1e990a91d8e3a8c568806b074625cc4f289a9089630fc62485a714fe216c31b406380e600bc68b881880bf022c23c8ce4808b001c088826f00c6017c40d87cf0e161d5c0698629008a1ccc48a87970cba47bca61864104ba41540c789330fa6242c63580bd13821592022c0010006034c02f870b078a01443db86710c3e27bc76a80892d1615cc03f84eb101e10d42e591e9008a04f2069c00100be1d5c00380630eb6315c21e91011265017e03188950222017c06980e514be0b845bd40e581ca5b2c353823d1d09039644a8111059a41541378895000e04e4534823f14c2039411e802f1d0a503c85486ad06fe11d2072c23f2aca25bc35240d380be018c3db861f0ce201442b984f30342445202fc05f00c62254067c11101931a9c96c833a80bf018c44a81111cae017c52f8dd70701017e44a805e81772e2c36c954e81071dfc0418b8d00f61b643e1854080bf001c353826f02220cec0a3858f0cb2291c5c582ff00bd020e0a3858f0cb2291c02f4063800e000c031870b0eae020c054880f20aa24cc61380bb0ebd02263ab80e51daa1d7c28d83aa81071d5c00387cf1036044400183d30eb6022439992530106063c49987d3121631ac4bc8c3b118a16dc90f86b301663bb2041c00101121ccc3cb8083015f12f43af40898eb61d5c00387cf0006044472b818f12661f4c737890b18d60bfc4bc8877118a011c254406380c6022405d80ae81871ae4476817f0b8e18ccb12850309fa18ec1c382e9166a2c2446e40bb8f5a0a2a057c003015219b4742869b0c6902a6000896b008e2664051c5fd039e16445e640898002018c1e280510f6e19c430f968b0ae6266421a8664810700041e2808280c709bc003811100c6022496c80a300422e7c5b58b9516f61e5c41c913d021210340d140a380e6026c1248e84813700bc00183d311da01bc742840d08164f7cab188c1074a112c53f871b24223a8c014407380060034038c001008e01c2006c003008e00341fd929d07ee10f4246890b0bc606e441f80728113018c01c802f02a23a12041c7ad18b9019e000821b1c4900e6001804722f6003401c40638006001c44a81110a7a395c0338a5f173e25645a28b6b1bae2e54031892d249e434c4778e8510161bec1af83ff008e25ec4f4858d07ee37a4885843d038618b483940678002395c3db83c500a25a2c003800300ce010c03d83fd27620b540d492be80f7015c74240438002000c02380710006011c02183fb253a0fdc24685e303721f84039c5990fbe01ec18640679cae001c1378067005e3a1468b93df0d761ae4ab188c116be29841d2844b14fe00a490840678002000c023806700e30b4493191e7102e186a033c0010006011c0038e57078a003494e83f7091a06cc2f181b90b322af202fc6a51719015e9ef877f106d010e000800323ce000c02385910bc500e6001804707ee11e4012c6c700290036000800307fe479c4778ac7102e1a6c33440078002238c00080030786001c0218067004a1c2c03886290072078c780800d00ae1ccc32e8faf01ae39aa01cc0710006001c0218067004a1d5c3b183d30eb61fbc01c805f0fa501c60008003000e010c03380250e161bfc11483c3082e01c40f18f01010600343a38733122a01cc8228fa680e71ccc3b187930dd2206c001869b00e61af40be8c3b0fda073c3368bff059e15ba039c8030bfe150c4c640718002000c003804300ce00943ab87630e161bfc40d83c3082e1d6c3f7865900be534400687d30cfe44843998e6f247e073c24e869b02ad019e00083c3082e2d2c62c846b2262575c2158379099a039c0eb8578804b000400380430006124408880731e02003403880010086000c0398f01000e08a424883d3010602640128b9f1736180403388ef11d63a143f68943094e05ec55a850a80cf010c0018007092200945cd8601173e08a404c83d30d76019ca088f97247a25ca033c0010922000c003804300e63c0435d8025167600345cf8b9b247e180458683a716e208a404c87c107a602244768973207e019c510883f18822e5a044c0010fda20242538b9704ee1e2422e95de804b000400380430452000c0398f01001a020c04c81e3004a022204cc0c314ad00961148dab0a06124400183d3004a) (q (ReplayFast.packedGroup 6 0x222494880e301a901460008003002e01443ab805f0ec63cb421e8c4301be1d7a02cc17f17362ddc35c812080a305b423d8129294e246a026cb9b1746203454f402781ae04e2000c0cd00a2013403f80011fb2009a026c04d00a3482403f404d802e022c03f80010cda000c35380270a7a01440b588ef07fe0bb402695f1258203d2026c017176a001c04c951d009a0974206805880a301fc00b802710761fb4000866d000601140504027802e1a9c314883b0f86044404a8801100e2024525823f004e23ba022c04500a2027405c8881294e4ab40d795328143005caf8807f002e1a9c04588df000620ec3f68bb50002001c088951d08960e9492c88ef05da026412e890b107e02e4050809500b348fc02c40a18cda0272045d055000101fe000866d002e001c0018b4b20aa01fc7ec86490c9a3cf429b8103002a2854a9e82cb011602443e087f880ff000c0038017000200c44758017000241545a588df176a001c40a80030cda1a6c35d866512421c4438681df271a16ec2f3811300fe005416083f5279a0c8405080af0822528c0868f18815f0a3c0578c388143011405181cc80632d2c3f6883b00660b2407385ee800300c400092088137321c95689168003000401886a711de0bb417f80cf25b218a461286010fe2009a018c0cd006223ac9ef801711521a6c018800716962a5400181150002026c47686e107fe55840e780a1059e21fc90187f9279a1a0204dd3df002e22a43c8869b00622d2c54a8003022a000413782ff0136073c47682cf10fe0ffc0a0865f01d60fea018c0171696000c00087ed107604140188161039e040c7da944d0bc6131c2c881130daa498c1f64137862e4f7a08ac0df000104163f6857d1075037e02f8003022a04142198e7c804f044431f817b00d60d7c4f2897515aa037a000c0cd000e005c3da80030002009c42682be804f1a9c00b800702222a54074951d0db21964100890d17e60bd46d09209004e113440480588003005c003800316962a54074951d0d6219642bd88ef1b420ffc47583df0fda04dc46f8115028e000413382090bdd04de08883a50896242c4bc88c4800301141378017176a001c5a580e9152a547435888ef081a395c7968137087a055448593f7097a00020a7c329000105262538000828f0cac0004141868a000209ec709000104ee57780008273327c0004133a2620002098cc590001038e0718000825b0a5c000412b8d320002094cce50001049eb458000824b45e40004123abda000208dd3450001045e70b8000822b2ae40004113a3ce000207fd003000103ee628800081f30ed400040f786f20002073c41f000103962108000817b105c00040af843e0002051c2250001024610d800081170dd400040858782000203cc3b70001017e1dc8000808b0f1400040178002238c0018017038201143ad8017036a23fc001816d0fa6203c3858b4b00be1d7c71682da80bf001c3e7881b00060f4c3bf88570c521a748d186590c7a23746d68a8d09fa16342ac89850bf5011624d8016807f493c12e920923260bb431486a71d4a000c1e9844d2a6e427c17940219332022a00bc0cd000e044402280170f9e1c2c41780850eae008439989150cba010482a89330fa631ac485803f04ba18a449494c3017a23c4a7d403f800e021437f890b107e1f4c399865d000619b401f86490c9a146c29b80ef142a15241c5807104e60614407403f8006216401f807900650106399865d0eae001c3e781110eb6494c02089330fa631ac485897909d23eba020c003008202bc0004021802e001c38580450dfe1d5c41787cf022200847d089330fa631ac02f825d1c5a1d7c68387190522109c8d180f680bf242c41f8fa10c3e19c45fa8e2d007f00043e986ff000e1f3c001875f10b20a440388c73008e179407787c68043005c003870b008a02143ab87cf1036044400183d30eb6494c01089330fa631ac4858979118a38b43598eed0d5e20dc76f80b28043000400b870b008a20bc001803f015d005e0228007112a04440018017014609a402f80e514be2e7c58b8b6b16f600845a28ecf249e19741c08dab011602443618ba718e621a418640e5800e0114051826900be005c44a800301ce1a9c47788eb1d0a0ffc3f682ed01ca21a444483f7200e0df2072c11101f225bc07240f9847e0cea072c00702220cec534956504ba0392073c00301f609a40038bbb0dd22254001869b011600bc476816902fe1ae4073875501f203fc5b08b0d16762dc4aa78b990816112c624835f00d60bdc63589d513da252c30491c503563d3469d84a481ff09a400380030d36022c01780e72c4a083433686650c920064490864d09de14e4a9e94f281f308fca0786391d8d028e00b8045000e000c1e9853d01fe044c07c8a5f173e2dac31486a721a623ac92780a310161bec5d38a7b07c2274c38c898714a6237427180ca81f314f444a8e2d009b00040038bbb02224bbc35388eb005e25bc3e1804d16c22c345cb8b3b26360974108909f089644342fc924a809b001c5dd88ef05da044440580f904ba103437d886712a254dc587895f009a3f0c48540f985da000c1e98b63166625cc3148211213e28a40bd81710dc6190c34580f90939044e7d0801681ff000400b8045000e000c02f80ff1dc22c5c5b58b45249e0434023808b0d7e) (ReplayFast.packedGroup 6 0x74002941111d605fc4b78ad10e7a3a8c1a6897305ee27740268749293e563c02085a7089e113460785671751013658b8ba717624f445d6401d809600bc904801c808301041bf8ba0803b012c017805b11d636dc0268ea300ba00744ac405d809600bc000804d11d61a6c6db842f1a222dd4962806c803b25bc01788ed003a102c4758db71182032441b405b8096124403f404d9b6e00bc5cf8b9927d601b200ecb6112de36dc017800307a623ac00e88ec809700043e1805d1282012c330802a8097000402e894100060044330896f00961d4402680330062039c16488eb0d3617bc0e7866517d60a3a025c05d002225bc00187c3008a073c34d88ef11d61fb402d804b0065016e00088eb2be20bb400180bd0922250433087ef01d2134c5ef856911be016c6c4923f157604045cb8f89032901360268001128203a454a81cb24a6493463c897d1a0e56345d1404b80960b2498f829c80bb1f0c02e80630056000435388ef11d60bb44b7811d081a01ac040804118cd0206000821880d7000455440638006011c031803301ce532a031c05d002200044b788950696018c58b8b9f174e2bf45ca8b6b12b2434c38c8d6d039656bc92784830dfa47bc2eb839080c700e4031405d80061f0c007805d008a041c3e18001270a00aa02ec001069600aa020c25d10cd0046008825700222d2c3e181b5007f1a9c01f802b8c521a9c00183d300a223bc31e840d081600ac8c788eb0b6a01ac1f089e5130e455426e8152807f00045ec86611b122bca008c26f002200fc0178db700822254002804d282223ac5f0840d08161ae401481f51b910106040803f1b6e00bc008826f00024c4c475896f11da0104046817f0c660174568873f104a2372040c03f005e000400180790866481c00a88ed07fe3a1434d86a70cca00642c980d101d6024407b404d92622daa01fc7c30022000400183d301022504330896f011601343538629231e01448c988eb208e065406c840b2be216d403583e1007e281c4f2898718d6002c74d404d81160044040896f00060134475869b039e0b3c0a0828e809b237c00089410cc2000caf880312a3a4b6c22580e9026e493c36f86dd1216072c02688970df9022e0088001010225bc4a08661000601e42199207002a174404586a70c5201448c988eb208e065417695f10b6a097417b804d2b1a11ca045c079240e10cc00a8067004a073c0ad80eb0d36060c47585c900621b52040c7c3002209bc00088950102022c989896f0d4e18a48c988eb05da02341c08051231e411c92780d90b6a2acc5c0835f23de442c39884fd03f627541b28a530eca2cf2046c001023a198457e8af30d4a2bd2045c081112a1f0c00180790866481c00a85d1011625bc00183d30d4e482447782ed0c520144823924f0b6a01ac1f08ab313ca261c88584fd0b06032a045c00300f2481c219800106962fdc9c24081912a000c008826f0002011c0548071069625bc0129313001a2e7c5d38afd16d625645ca8b4521a61c64ae1924f11de072c1af83a307fe16344d883f71e2610f44eb402580f210cc8bd802480a31a9c02888ea80231244008807f9b6e00bc00183d311d61aec35c896f11da25cc56882df172e2e7c5cc93eb2aa901de07d835b010e078463980a4802300449048003008a36740e7404588ce0b3c0994011892200043f6801100a2198402295fb15f9014631486a700060f4c477863d05da00ac2da81e4808b0d2c0d293848023000c3f6805100221f0c248826f00020f4c00795f11282237c078866112de00cc0408137008a2f7c8908d8911de201c91f8497011a250c4a9804f1311014605e80a306aa517a022c661010204dc5ef805b11dd004604280bd0866048c4dc846501fe00449bb92070306059c2e481ce80832e5c0208b9e800b2e6c5cb8b9f000a2e62020cb6108622e6200bc1b500ed001e371845d1219000600b8001000e009e06688e0800f03340008051000e005c3b187cf004e1bfc02288e51a0a20fc2ec800700021f3c00b876306821c2c0c78111000601fc04589130f6a19b448d843d08fa01049d3875e8083005c00087631502302c2d6804081171f4c3e78757126656348bf8b3680ff1f4c3e78b4b0eae24ccac68c3f094a47143788966808b000401386ff000e005c028818f0e161f4c3b1883b10062014020843d126639143af8719127635e2020c00700021f3c00b87630682206c00183d30d1a3cc2013c041004e09bc0038017000201440c7870b0fa61d8c3e7881b000618a4022805f0ebe0bfc04d87470f6a21ec3368f3d03d5017e38c8cdf1832302c46e91a309fa0d942af8559132e0c6c8c28214808b009c00080070c520104137801700a2063c38587d30ec61f3c088875712660974ac6917f260e310c4858b3701261d6c3af883f067e265c4cf8fd91d6629f2020c051002e00040138041000620ec3f6870b008a1c643af887b05f2058a022c7ed002e20ec0288001004e010402f80030c521d8c385880510061f4c40d8111234623741b28c8529862454337804480bf000400186550cba0114399404180021f4c003818f002e1d8c3e781110eae24ccac6917f1216226459b40278006005c003800100a2063c3b18b4b0eae19fc4998c430ebe242c41f805f0e1639743998041006630ec073802680bf1fb408285e50172)))) (q (q (ReplayFast.packedGroup 6 0x112c27e8edf10224b8a012c6290182031c31f892902321a6c335861f2ad5008e0018021112a1f0c137802300021db43e7866117f20ebc40d87d312660d942c68edf0d5215b2011c26f00060dec03c920700ce12c42198e05265e005428d86170ca617cc2ca810a8043008407380228027225400187c3000a00043b680070f9e0ebc3ab86610eb624d406d9253008e004c3af8025087a0fdc08980e50b22354a012c90b18ee257a009c0050eae00043b680070f9e1d6c330893518f2494c3e180db075e1c2c40d80030e3202d42398429093a26ac4ed80130dfe170c3dd83d51e060bdc6e08a8080271f3c13780251266275a003c0050eae1c2c00183d3000e203c009876311ce210c1cd96351abe3aac18982dd005707cc4ec4013800a001c407804b0e16004c497802b0c5200c437f8f151a720c2401a80410fa500d600286290dd22254000876d0cc21c2c40d836506ce2e043548fd9134e0d3486c87328063001449788ff000602f438581f702761ccc3f68d00805724bc3748895000a203c000876d0cc21c2c40d8003006a00c437f8d391fb200fc3998915030a1a6c02491ad041e18f43b589e680270014003880f09221d5c000876d0cc2206c00183d30eb602fc002870b000e203c69c875b112a012c3ab80010eda198440d800300261f4c737844913c2279c00686ff06120bdc35981c701ba3ac46f4400d8f5a149a003c04b000600143ab800d0ec600ac02880130fa6001c91f930708e612747ec8039800a18a4000876d0cc21c2c40d89151252530c06c88b502bd004e00180bd002600e2028c0450292073c940899900fa0a72015c005001a000c022804b017a1d5c3ad84f1029223a40e7400d8096000c02280bd10d200ac4978023009a01040068265025a1de2025c491000a1d5c3af80510096203c43b8053125e010424880050ebe0144025880f0eae21dc029870b000249bc42c8235010a0d6c328820d030a30643f681a480a7001438587190eae206c00183d30eb621749378da7184e05bc36f847680a30014385875f0e321d5c40d800307a61d8c24286d112721d840d685e11c3202d423b8944809700143ab804b005501364978045017a021403b404b800a000c49780410fa602f401186290e161c6446e836500021db43308bf923461f0c40d909f0422001c24e814d0ab21a6c35484fd2b760e543c787328083000c05e803908ca04f2015c8950f8600143ab80010eda19843ad80db0035002e21e8117126500160058b4b057e000400287db00162d2c3e1802a806b11a401a4031800602f400087ad027602141ad882b11565344043812b10e63982006c18d0f29002e0188e850d4e00140188e85001a50441ff800b00061a6c00080411fb2199449087c1271a0064b30804b01d600e408796152c7619340a78e471925012e40a81bc80831a6c54a88c111521b849ef40398002000c9bb88f701f20344aeb80f68063000400287db0f8600ac002800300160004006801d007200c447688eb07fe1a6c0e782cf253a1fe46c78fd2806300140018031020a010409b88ef02c214c41ff8dd107ed00e60018005003a00e4475869b00d2073a01cc0050006041404f804080230244144400b84de0034008803900963a1444f86a7000200143ed8e85001a5044017809900163f64061404b8022000401c800d000a1f6c3e1802b000a000c00086c9008223b447583ff0d36073c43f8259059e050494e8f8301d501060028001000600c408281370ce60584477864d07fe06e41fb403984de003400080050fb6026400183d30922014401c802f28223a140bf86b9001625cc7ec82e5058e016418188a28073000c00080050fb61244028801d808a05246cf81ce80230014001807904b6046c08b9207086610f400a853923aa4e6c41f890b27160b1a006c00d1d0a1a9c006802f000200143ed81691d0a23b402086e90d7205fc00183d3003a00e4008840b05ee268c1a689e90d3622547ec8665058e15d40258af3161a2e645b8904d0c7647fc538819d092a1362025c00100060f4cb12804b0e361f5c60781f31279012e57b8b11052a2dd2020c01d000200e43a8800d005e00144768e8502fe05a400183d3118225649ef800b0e363b1c076808906123a8c4b9834d12f6558c00087db03de5494097804924a6047a01cc00d000a3a1434d800300531eb433289212cc221d46e38480801705fc0178169118225649ef92110e360ba475182f70052277400581f30b0100465828b6100222d92006c00500021f0c3ed802b0082001400188692c8a007403880210fba0c74475895900720032020c001000a1f6c3e1801d0056001408491e3000602a4039401d800a000424887db00a2000400e804100a6001401788ed1d0a05fc34d81690922000c1e9804b12421ae44b982e505d2089cb128af3161a3b8c5b8403f8006000401f80191bc2363c24086530a720a7400a82cb0265012e00e80410002001401788ed1d0a124400183d300de23044ac93df014e3ba40694041800200143ed802f11da3a140bf8169000602f424883d30f5a02140d380510d7225cc16c89c302c203ac43a87711eba1dcc29a8097026500fe07c813e803b1f0c00080050fb6000c015800e80230c244b94005800a2d2c15f8011000a2d2c3e1803e8023126c002c01100060f4c025802f1b6e) (ReplayFast.packedGroup 6 0x400487db112a001408491e326263dcc126800f1c121a9c00b812f208d006e004800300363a1434d80288037004400491e30085004600880150d4e3a143538009000a000c2e2801f111d00561ad80050ef6021400080550562049c0048937034e000c05e801b13860b5410380eb026621d4b2a963a802300443538e8500273dcc0044011800602f400481f700120034001400f800a0004579879715d900260668005176a004424d8015001e0024002801117125b2c5da80010026005c0178e8524121a6c2174017800250ac00280030f8600843538381208e464c90480230b6a1cdc1768ab280270044002805700263a1200ac00500d61dfc0404013802e003c002801125de09bc5c496cb176a015c3ee88eb0fda004c02180830175004e002877b000601e42199207265e499400a400f800a5b2c9778bb50006003c435803a801f00149778bb506b6000c05e96cb0ef6003c009892f1c3e04f441f843d1216005e0c580048027001403d8010801f00040088003000a4bbc5da804d0696015c248800f0c523a9482392090e6e02b2008c0050e161dfc3af4009800a00040c3877f0189001e2da8942800b03340038001000a1db40018011075e00240b280fd0f9d00460038b4b000a1c2c000876d0cc22fe400887630c52206c00183d30046004c407816d1076239c4218d211e2a1f4c0fa84fd0e6a0d9c01b84e1005a27ac171894f009e228c4538845108e181424b869d2781004e00980070006005c2e892ad1c89005e002800700221d8c000876d0cc22d2c3858bf90026000c5eb87cf004621ec00180010eda206c1e9817317fa1f4cb2b8e45002a10f44fb87bf11b222840594013800a00443b18007169618a4385881b00061d7c00987cf002e203c0b6883b0fa64f4402f40238c5219844d64017800a1c2c00380110ec61d7c5a586290e32237400987cf002e008c374881b004a337c42580b711fa4f1c3e985e10bb609048d18a8f0d090096002800700221d8c000876d0cc200ac00987cf16962414385881b00060f4c239849d004a00e4032853d139500ae385829f0efa02dc3e94025884e1b9c3a189870d520a8a011c719169600043b6866117f218a4001881b07a6066404794a7123646dc21e87d31dbe1efc8d18365016605fc5c04017800e005c00140138e161c6400180bd08d60fd415982790002000c098814308d61db4330870b101e0114857880f16961d6c4d7869d0dae1b6c8e3814d01c21f4a008c001000a1db43308003000e06d40b68165169618a43e9880f1b5a23fc385803d03821f3c3ad89350f0e1a7425f814b208d001e002870b00060f4c3ab80070f9e004440783a100261d8c473896910860e6cb1a8d5f0fea00aa009c0050e1600444078d391036225401286ff0612004c01882f6802722540198013004600143ab80070f9e004440783a10e16252c239890b142224cc32787328063000444a8025000a1bfc00980230eda001c3e783af0cc23ccc02480308067001401286ff00261ba401180010eda001c3e783af0eae198412e844f1216243414080319fb21cca012c023000a1d5c00387cf00021db4008880f07421c2c69c88ff075e198440d800307a609bc0058c6b121a2f44012847313560bdc0e289d6804b206c0df81ab2bfa108a011c0050eae001c3e780010eda004440783a10e1634e447f86611036000c1e9875f12fe21dc6a4885d1b4e309c69388af035a2694011830920a21f5418887bb01ba154460486790c7d008e00280070f9e004447f87570ebe217440783a11b4e309c0d68093133e25fc45789b51a4e352443b84b1186604d2009c0050eae001c3e780010eda004440783a10e1634e447f83af0cc2206c3ad89350026494c22484bf00461bfc239849d13ce0bdc38286f71e65008e000876d0f9e0ebc3ab881b04de002c485890d10b60dc2009c0050e16004440788ff000e1f3c000876d075e24d425f87570eb611249298e0900060f4c3af8877016a349c04984290d8215444d489db0b860aea008c00500021db400387cf0eae1984385881b00261d8cac680230dd2004412e8629260e2fe4239849d007214f44d68a048023000c00280010eda1c2c33080070f9e0ebc0098025004600447ec80330f82039c164807d0f9a1fe2008c0030eae002c008890b107e0a3c4cc80e705922a4434783fa804b1d8c3e7875710361d7c36887191c32217449c823500c210f449981d5038a03742318118804700143ab80010eda001c3e780130ec6563400183af0cc21c2c40d875b126a3824929912108e610a44ed8023004a10f400586ff1e52196c1ff873307ee0fd471d816101d602ac14d96a70a12208a012d58d2242494c24e890b094a0cfc44d83e680471d8c3ab881b0ebe12143688a791f02128c35983d5250a1392009c00500021db400387cf075e1984385881b0006225400986e9004218a45fc80230ebe21a47b98733122a530c01286ff0f36413428d89e90ef201d41a64025800a004c00180210c52001c000876d0cc2008c3af87c30f9e22543ab8f73122a530c385873323de09741d7881b04de002c8f1895f0fa627048884023800a00043b680070f9e1c2c3308013000600845fc86290eae097444a87c3075e206c1e98719016a217476580930852125c24e88dd13fe267c4ed80230dfe170c012896d0a2e)) (q (ReplayFast.packedGroup 3 0x3606680030012357405e8007000a20bc00a81f70019001e0668007000a09a4004800f005e345c7ec800517161e64585400f800e001413480130451001e06680071696003c00281450d4e3a1400480b10005001e066800f001200140a2800700224e2c74286b1113e1e447ec8b908023003c00280010012001c0a2877b000602f4742869b0d4e248400c80d1024a03ac29587f32c39001e0078005028a0024000938b0fb6001c2a2801124121a9c82387370c4602ea008c009271603ca003c00100121f6c00183d3092200448c786a7184a464c475904702f6001a008c009003a000a007c0cd0936006c15f801b0022) (q (ReplayFast.packedGroup 2 0x1ccc4f18e95046a246c077843d2495000606680070012001438587970e663f640068009000e0014417870b0f2e1ccc005826f0eae00043b687cf075e225449a875b1ee6203c26d83a109cd0036066800d000e000c0048d5d0eae02f424888950002206c00283d3105e1c2c3cb87db0e6607dc3ad80bf01b5) (ReplayFast.packedGroup 1 0xa001c01380cd000e000c00081b502da1f4c004800d10e21f3c002870b0f2e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438093 : (runProg 6 (evenMask 217) (s2438093,get4 s2438093 0) p2438093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h42 h58 h59 h60 h61 h64 h107 h111 h122 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438093 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3811,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1483,Z2025⟩,⟨⟨(R u7 Z285 7),Z2846,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z975 u148 148),Z3954,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1578,Z2287⟩,⟨⟨Z506,(R u122 Z3203 122),Z506,Z506⟩,⟨(R u70 Z1102 70),Z4033,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1705,Z2473⟩,⟨⟨(R Z656 u142 142),Z3441,(R Z656 u142 142),(R Z656 u142 142)⟩,⟨Z1336,Z4134,Z1336,Z1336⟩,(R Z1874 u5 5),Z2650⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3900,Z878,Z878⟩,Z1513,Z2059⟩,⟨⟨(R u71 Z311 71),(R (R Z2880 u64 64) u184 184),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z993,Z3976,Z993,Z993⟩,(R (R Z1610 u64 64) u160 160),Z2332⟩,⟨⟨Z554,Z3294,Z554,Z554⟩,⟨(R u71 Z1144 71),(R Z4054 u26 26),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1758,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z695 7),Z3506,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1380,Z4153,Z1380,Z1380⟩,(R Z1903 u69 69),Z2666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2807,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z3916,Z907,Z907⟩,Z1536,(R (R (R u42 Z2141 42) u58 58) u170 170)⟩,⟨⟨(R u1 Z376 1),Z2901,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,Z3992,Z1032,Z1032⟩,Z1628,Z2358⟩,⟨⟨Z579,Z3320,Z579,Z579⟩,⟨Z1181,Z4073,Z1181,Z1181⟩,Z1806,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z746,Z3603,Z746,Z746⟩,Z1412,(R u70 Z1941 70),(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2829,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z939,Z3938,Z939,Z939⟩,Z1558,(R u60 (R u42 Z2239 42) 60)⟩,⟨⟨Z448,(R u122 (R u121 Z2979 121) 122),Z448,Z448⟩,⟨(R u6 Z1067 6),Z4014,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨Z622,Z3378,Z622,Z622⟩,⟨Z1213,Z4095,Z1213,Z1213⟩,Z1837,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z781,Z3665,Z781,Z781⟩,(R Z1449 u157 157),(R u7 Z1976 7),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2768,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3820,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,Z2035⟩,⟨⟨(R u7 Z293 7),Z2853,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z979,Z3962,Z979,Z979⟩,Z1583,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u107 Z513 107),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u7 Z1113 7),Z4039,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1720,Z2479⟩,⟨⟨(R u70 Z668 70),Z3469,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4139,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1880,Z2654⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2792,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3904,Z886,Z886⟩,Z1519,(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨Z315,Z2887,Z315,Z315⟩,⟨Z999,Z3980,Z999,Z999⟩,Z1614,(R u42 Z2336 42)⟩,⟨⟨Z558,Z3304,Z558,Z558⟩,⟨(R u71 Z1152 71),(R Z4058 u26 26),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u107 Z1774 107),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z703 7),Z3524,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u60 Z1385 60),Z4158,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u6 Z1914 6),Z2677⟩⟩,⟨⟨⟨Z161,Z2811,Z161,Z161⟩,⟨Z916,Z3924,Z916,Z916⟩,Z1540,(R (R (R u107 (R Z2217 u105 105) 107) u111 111) u123 123)⟩,⟨⟨(R u1 Z383 1),Z2905,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1039,Z4000,Z1039,Z1039⟩,Z1632,Z2369⟩,⟨⟨Z596,Z3325,Z596,Z596⟩,⟨Z1189,Z4078,Z1189,Z1189⟩,(R Z1823 u164 164),(R u122 Z2581 122)⟩,⟨⟨Z755,Z3613,Z755,Z755⟩,(R Z1423 u124 124),(R u70 Z1949 70),Z2704⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2833,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z948,Z3942,Z948,Z948⟩,Z1563,(R u60 Z2243 60)⟩,⟨⟨(R Z469 u106 106),Z3178,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u6 Z1074 6),Z4018,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1661 u161 161),Z2435⟩,⟨⟨(R Z630 u69 69),Z3385,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u57 Z1234 57),Z4100,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1846,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z789,Z3690,Z789,Z789⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z1991 71),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2777,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z852,Z3854,Z852,Z852⟩,(R Z1503 u26 26),Z2040⟩,⟨⟨(R u7 Z297 7),Z2857,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z983,Z3966,Z983,Z983⟩,Z1587,(R (R (R Z2323 u105 105) u111 111) u125 125)⟩,⟨⟨Z527,Z3246,Z527,Z527⟩,⟨(R u7 Z1122 7),Z4043,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1741 u106 106),(R Z2484 u111 111)⟩,⟨⟨(R u70 Z676 70),Z3488,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1356,Z4143,Z1356,Z1356⟩,Z1886,(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2797,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,(R Z3908 u26 26),Z896,Z896⟩,Z1528,(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2891,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,(R Z3984 u26 26),Z1003,Z1003⟩,Z1618,(R u42 Z2341 42)⟩,⟨⟨Z563,(R Z3311 u124 124),Z563,Z563⟩,⟨Z1158,Z4063,Z1158,Z1158⟩,(R u107 Z1780 107),Z2547⟩,⟨⟨(R u71 Z717 71),Z3550,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u60 Z1395 60),Z4164,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u6 Z1921 6),Z2685⟩⟩,⟨⟨⟨Z187,Z2815,Z187,Z187⟩,⟨Z925,Z3928,Z925,Z925⟩,Z1545,(R (R (R u107 Z2221 107) u111 111) u123 123)⟩,⟨⟨(R u65 Z399 65),Z2909,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z4004,Z1048,Z1048⟩,Z1636,(R Z2378 u106 106)⟩,⟨⟨Z607,Z3352,Z607,Z607⟩,⟨Z1196,Z4084,Z1196,Z1196⟩,Z1827,(R u122 Z2587 122)⟩,⟨⟨Z763,Z3642,Z763,Z763⟩,(R Z1427 u124 124),Z1958,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2837,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z3946,Z952,Z952⟩,Z1567,Z2267⟩,⟨⟨Z477,(R (R (R Z3184 u58 58) u64 64) u190 190),Z477,Z477⟩,⟨(R u70 Z1086 70),Z4024,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1687 u105 105) u113 113),Z2444⟩,⟨⟨(R u6 Z641 6),Z3412,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u122 Z1310 122),Z4106,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1850,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3750,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1462,(R u71 Z2003 71),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3896,Z872,Z872⟩,Z1509,Z2048⟩,⟨⟨(R u71 Z303 71),Z2863,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z988,Z3970,Z988,Z988⟩,Z1599,(R (R (R Z2328 u105 105) u111 111) u125 125)⟩,⟨⟨(R Z550 u140 140),(R (R Z3261 u111 111) u125 125),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u7 Z1129 7),(R Z4048 u26 26),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1745 u106 106),(R u57 Z2490 57)⟩,⟨⟨Z686,Z3498,Z686,Z686⟩,⟨(R (R Z1372 u89 89) u123 123),Z4148,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1895,(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z3912,Z900,Z900⟩,Z1532,(R u42 Z2128 42)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2896,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1022,Z3988,Z1022,Z1022⟩,Z1623,(R u42 Z2346 42)⟩,⟨⟨Z575,(R Z3316 u124 124),Z575,Z575⟩,⟨Z1172,Z4069,Z1172,Z1172⟩,(R u107 Z1789 107),Z2554⟩,⟨⟨(R u71 Z729 71),Z3560,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1404,(R Z1926 u166 166),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2820,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3932,Z931,Z931⟩,Z1550,(R u60 (R u42 Z2235 42) 60)⟩,⟨⟨(R u42 Z425 42),(R u57 Z2927 57),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1057,Z4008,Z1057,Z1057⟩,Z1640,Z2385⟩,⟨⟨Z613,Z3372,Z613,Z613⟩,⟨Z1204,Z4089,Z1204,Z1204⟩,Z1832,Z2604⟩,⟨⟨Z772,Z3649,Z772,Z772⟩,Z1431,(R u7 Z1968 7),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2841,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z963,Z3950,Z963,Z963⟩,Z1572,Z2278⟩,⟨⟨(R Z500 u43 43),Z3198,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u70 Z1095 70),Z4028,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z648 6),Z3422,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1316 u89 89),Z4111,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1860,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z804 1),Z3755,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),Z2017,Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2765,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z814 u145 145),Z3816,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1484,Z2028⟩,⟨⟨(R u7 Z286 7),Z2847,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z976 u148 148),Z3955,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1579,Z2289⟩,⟨⟨(R u107 Z507 107),(R Z3208 u125 125),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u70 Z1103 70),Z4034,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u42 Z1707 42),Z2474⟩,⟨⟨(R u70 Z661 70),Z3443,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1339,Z4135,Z1339,Z1339⟩,(R Z1875 u5 5),Z2651⟩⟩,⟨⟨⟨Z35,Z2788,Z35,Z35⟩,⟨Z880,Z3901,Z880,Z880⟩,Z1516,Z2060⟩,⟨⟨(R u71 Z312 71),(R (R Z2881 u64 64) u184 184),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z994,Z3977,Z994,Z994⟩,(R (R Z1611 u64 64) u160 160),Z2333⟩,⟨⟨Z555,Z3298,Z555,Z555⟩,⟨(R u71 Z1146 71),(R Z4055 u26 26),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1768 u43 43),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z697 7),Z3517,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1381,Z4154,Z1381,Z1381⟩,Z1905,(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z3921,Z909,Z909⟩,Z1537,(R (R (R u42 Z2142 42) u58 58) u170 170)⟩,⟨⟨(R u1 Z377 1),Z2902,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1034,Z3997,Z1034,Z1034⟩,Z1629,Z2359⟩,⟨⟨Z580,Z3321,Z580,Z580⟩,⟨Z1184,Z4075,Z1184,Z1184⟩,Z1812,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z749,Z3606,Z749,Z749⟩,Z1413,(R u70 Z1944 70),Z2700⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2830,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z942,Z3939,Z942,Z942⟩,Z1560,(R u60 Z2240 60)⟩,⟨⟨Z450,(R u122 (R u121 Z2981 121) 122),Z450,Z450⟩,⟨(R u6 Z1069 6),Z4015,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨Z625,Z3380,Z625,Z625⟩,⟨(R u57 Z1229 57),Z4096,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1839,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z784,Z3668,Z784,Z784⟩,(R (R Z1450 u61 61) u157 157),(R u7 Z1977 7),(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2770,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3823,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1496,Z2037⟩,⟨⟨(R u7 Z294 7),Z2854,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z980,Z3963,Z980,Z980⟩,Z1584,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u107 Z516 107),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u7 Z1116 7),Z4040,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1722,Z2480⟩,⟨⟨(R u70 Z670 70),Z3470,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4140,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1881,(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2793,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3905,Z889,Z889⟩,Z1520,(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2888,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z3981,Z1000,Z1000⟩,Z1615,Z2337⟩,⟨⟨Z559,Z3305,Z559,Z559⟩,⟨(R u71 Z1153 71),(R Z4059 u26 26),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1775,Z2541⟩,⟨⟨(R u7 Z704 7),Z3545,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1392,Z4160,Z1392,Z1392⟩,(R u6 Z1915 6),Z2679⟩⟩,⟨⟨⟨Z162,Z2812,Z162,Z162⟩,⟨Z919,Z3925,Z919,Z919⟩,Z1541,(R (R u107 (R Z2218 u105 105) 107) u111 111)⟩,⟨⟨(R u1 Z385 1),Z2906,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1041,Z4001,Z1041,Z1041⟩,Z1633,Z2371⟩,⟨⟨Z599,Z3327,Z599,Z599⟩,⟨Z1190,Z4081,Z1190,Z1190⟩,(R Z1824 u164 164),(R u122 Z2582 122)⟩,⟨⟨Z758,Z3633,Z758,Z758⟩,(R Z1424 u124 124),(R u70 Z1950 70),Z2706⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2834,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,Z3943,Z949,Z949⟩,Z1564,(R u107 Z2254 107)⟩,⟨⟨(R Z472 u106 106),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u6 Z1076 6),Z4019,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1670 65),Z2437⟩,⟨⟨Z633,Z3386,Z633,Z633⟩,⟨(R u57 Z1235 57),Z4101,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1847,Z2627⟩,⟨⟨Z790,Z3691,Z790,Z790⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z1994 71),(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3866,Z858,Z858⟩,(R Z1506 u26 26),Z2042⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2858,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z3967,Z984,Z984⟩,Z1589,(R (R (R Z2325 u105 105) u111 111) u125 125)⟩,⟨⟨Z532,(R (R (R Z3258 u111 111) u123 123) u125 125),Z532,Z532⟩,⟨(R u7 Z1124 7),Z4044,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1742,(R Z2485 u111 111)⟩,⟨⟨(R u70 Z677 70),Z3489,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1365,Z4145,Z1365,Z1365⟩,Z1889,Z2659⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2800,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3909,Z897,Z897⟩,Z1529,(R u42 Z2122 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2892,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z3985,Z1004,Z1004⟩,Z1620,(R u42 Z2342 42)⟩,⟨⟨Z566,(R Z3312 u124 124),Z566,Z566⟩,⟨Z1163,Z4064,Z1163,Z1163⟩,(R u107 Z1783 107),Z2548⟩,⟨⟨(R u71 Z720 71),Z3553,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1396 u26 26),Z4167,(R Z1396 u26 26),(R Z1396 u26 26)⟩,(R u6 Z1923 6),Z2686⟩⟩,⟨⟨⟨Z188,Z2817,Z188,Z188⟩,⟨Z926,Z3929,Z926,Z926⟩,Z1546,(R (R (R u107 (R Z2222 u105 105) 107) u111 111) u123 123)⟩,⟨⟨(R u65 Z405 65),Z2910,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z4005,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,(R Z2380 u106 106)⟩,⟨⟨Z609,Z3353,Z609,Z609⟩,⟨Z1198,Z4085,Z1198,Z1198⟩,Z1828,(R Z2590 u113 113)⟩,⟨⟨Z768,Z3644,Z768,Z768⟩,Z1428,(R u7 Z1962 7),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2838,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z954,(R Z3947 u26 26),Z954,Z954⟩,Z1569,(R (R Z2275 u106 106) u124 124)⟩,⟨⟨Z480,(R u122 Z3195 122),Z480,Z480⟩,⟨(R u70 Z1089 70),Z4025,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2450⟩,⟨⟨(R u6 Z642 6),Z3413,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1312,Z4107,Z1312,Z1312⟩,Z1851,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3752,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,(R Z2005 u111 111),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3897,Z873,Z873⟩,Z1510,Z2049⟩,⟨⟨(R u71 Z308 71),Z2869,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z989,Z3971,Z989,Z989⟩,Z1601,Z2329⟩,⟨⟨(R Z551 u140 140),(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u7 Z1130 7),(R Z4049 u26 26),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z688 7),Z3500,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1373 u123 123),Z4149,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1900 u69 69),Z2663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2804,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3913,Z902,Z902⟩,Z1533,(R u42 Z2135 42)⟩,⟨⟨Z368,Z2897,Z368,Z368⟩,⟨(R Z1025 u5 5),Z3989,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1625,(R u42 Z2348 42)⟩,⟨⟨Z576,Z3317,Z576,Z576⟩,⟨Z1174,Z4070,Z1174,Z1174⟩,Z1795,Z2560⟩,⟨⟨(R Z735 u111 111),Z3581,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1406,(R u70 Z1935 70),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2821,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z933,Z3935,Z933,Z933⟩,Z1552,(R u42 Z2236 42)⟩,⟨⟨(R u42 Z428 42),(R u57 Z2928 57),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u6 Z1060 6),Z4011,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1644 1),Z2386⟩,⟨⟨Z616,Z3373,Z616,Z616⟩,⟨Z1207,Z4090,Z1207,Z1207⟩,Z1833,Z2607⟩,⟨⟨Z775,Z3651,Z775,Z775⟩,Z1434,(R u7 Z1971 7),Z2729⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2843,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z965,Z3951,Z965,Z965⟩,Z1573,Z2280⟩,⟨⟨Z501,Z3200,Z501,Z501⟩,⟨(R u70 Z1097 70),Z4030,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u42 Z1698 42),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z650 6),Z3424,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1322,Z4112,Z1322,Z1322⟩,Z1863,Z2647⟩,⟨⟨(R u1 Z806 1),Z3756,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1479 u89 89) u125 125),Z2019,Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2766,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3817,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1485,Z2033⟩,⟨⟨(R u7 Z287 7),Z2849,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z977 u148 148),Z3956,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1581,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u107 Z510 107),Z3211,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1105,Z4035,Z1105,Z1105⟩,(R u42 Z1710 42),Z2475⟩,⟨⟨(R u70 Z664 70),Z3445,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4136,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R Z1876 u5 5),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2790,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3902,Z882,Z882⟩,Z1517,Z2061⟩,⟨⟨(R u71 Z313 71),(R (R Z2884 u64 64) u184 184),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z3978,Z995,Z995⟩,(R (R Z1612 u64 64) u160 160),(R u42 Z2334 42)⟩,⟨⟨Z556,Z3299,Z556,Z556⟩,⟨(R u71 Z1148 71),(R Z4056 u26 26),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1772 u43 43),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z700 7),Z3519,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u60 Z1382 60),Z4156,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u6 Z1909 6),Z2674⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,Z3922,Z911,Z911⟩,Z1538,(R (R (R u42 Z2143 42) u58 58) u170 170)⟩,⟨⟨(R u1 Z379 1),Z2903,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z3998,Z1035,Z1035⟩,Z1630,Z2363⟩,⟨⟨Z583,Z3322,Z583,Z583⟩,⟨Z1186,Z4076,Z1186,Z1186⟩,(R Z1820 u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z751,Z3610,Z751,Z751⟩,Z1415,(R u70 Z1946 70),Z2701⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2831,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,Z3940,Z945,Z945⟩,Z1561,Z2241⟩,⟨⟨Z453,(R (R u122 (R Z2998 u106 106) 122) u124 124),Z453,Z453⟩,⟨(R u6 Z1071 6),(R Z4016 u26 26),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1655 1),(R Z2404 u43 43)⟩,⟨⟨(R Z627 u69 69),Z3382,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1231 57),Z4097,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1842,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z786,Z3670,Z786,Z786⟩,(R (R Z1451 u61 61) u157 157),(R u7 Z1978 7),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2771,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3824,Z845,Z845⟩,Z1497,Z2038⟩,⟨⟨(R u7 Z295 7),Z2855,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z3964,Z981,Z981⟩,Z1585,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u107 Z519 107),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u7 Z1118 7),Z4041,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R Z2482 u111 111)⟩,⟨⟨(R u70 Z673 70),Z3472,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4141,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1883,(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2794,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3906,Z892,Z892⟩,Z1522,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2889,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z3982,Z1001,Z1001⟩,Z1616,Z2339⟩,⟨⟨Z560,Z3306,Z560,Z560⟩,⟨(R u71 Z1155 71),(R Z4061 u26 26),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u107 Z1777 107),Z2542⟩,⟨⟨(R u7 Z706 7),Z3546,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u60 Z1393 60),Z4161,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u6 Z1918 6),Z2680⟩⟩,⟨⟨⟨Z163,Z2813,Z163,Z163⟩,⟨Z921,Z3926,Z921,Z921⟩,Z1543,(R (R (R u107 (R Z2219 u105 105) 107) u111 111) u123 123)⟩,⟨⟨(R Z391 u137 137),Z2907,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1043,Z4002,Z1043,Z1043⟩,Z1634,(R Z2376 u106 106)⟩,⟨⟨(R Z601 u5 5),Z3328,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1191,Z4082,Z1191,Z1191⟩,(R Z1825 u164 164),(R u122 Z2585 122)⟩,⟨⟨Z760,Z3635,Z760,Z760⟩,(R Z1425 u124 124),(R u70 Z1951 70),Z2710⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2835,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,Z3944,Z950,Z950⟩,Z1565,(R u107 Z2256 107)⟩,⟨⟨(R Z473 u106 106),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u6 Z1077 6),Z4020,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1673 65),Z2439⟩,⟨⟨(R u6 Z635 6),Z3388,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1237 u26 26),Z4104,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1848,Z2630⟩,⟨⟨Z791,Z3696,Z791,Z791⟩,Z1456,(R u71 Z1997 71),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2781,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z866 u26 26),Z3868,(R Z866 u26 26),(R Z866 u26 26)⟩,(R Z1507 u26 26),Z2043⟩,⟨⟨(R u71 Z301 71),Z2859,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z3968,Z986,Z986⟩,Z1590,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z538,(R (R Z3259 u123 123) u125 125),Z538,Z538⟩,⟨(R u7 Z1126 7),Z4046,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1743 u106 106),(R Z2486 u111 111)⟩,⟨⟨(R u70 Z679 70),Z3491,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4146,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1890,Z2660⟩⟩,⟨⟨⟨Z88,Z2801,Z88,Z88⟩,⟨Z898,Z3910,Z898,Z898⟩,Z1530,(R u42 Z2124 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2893,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1013,Z3986,Z1013,Z1013⟩,Z1621,Z2343⟩,⟨⟨Z569,(R Z3313 u124 124),Z569,Z569⟩,⟨Z1168,Z4065,Z1168,Z1168⟩,Z1784,Z2551⟩,⟨⟨(R u71 Z723 71),Z3555,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1402,(R u6 Z1924 6),Z2689⟩⟩,⟨⟨⟨Z189,Z2818,Z189,Z189⟩,⟨Z928,Z3930,Z928,Z928⟩,Z1547,Z2223⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2911,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1053 u69 69),Z4006,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,(R Z2381 u106 106)⟩,⟨⟨Z610,Z3357,Z610,Z610⟩,⟨Z1200,Z4086,Z1200,Z1200⟩,Z1830,Z2594⟩,⟨⟨Z769,Z3645,Z769,Z769⟩,Z1429,(R u7 Z1965 7),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2839,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z957,(R Z3948 u26 26),Z957,Z957⟩,Z1570,Z2276⟩,⟨⟨Z486,(R u122 Z3196 122),Z486,Z486⟩,⟨(R u70 Z1091 70),Z4026,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1694,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3415,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u122 Z1313 122),Z4108,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1852,(R Z2643 u113 113)⟩,⟨⟨(R u1 Z800 1),Z3753,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1476 u89 89) u125 125),Z2011,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2785,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3898,Z875,Z875⟩,Z1511,Z2051⟩,⟨⟨(R u71 Z309 71),Z2871,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z990,Z3972,Z990,Z990⟩,(R Z1608 u160 160),(R u42 Z2330 42)⟩,⟨⟨(R Z552 u140 140),Z3292,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u71 Z1139 71),(R Z4050 u26 26),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z691 7),Z3501,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4151,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z1901 u69 69),(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2805,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z3914,Z903,Z903⟩,Z1534,(R (R (R u42 Z2138 42) u58 58) u170 170)⟩,⟨⟨(R u1 Z370 1),Z2898,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3990,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1626,Z2353⟩,⟨⟨Z577,Z3318,Z577,Z577⟩,⟨Z1176,Z4071,Z1176,Z1176⟩,Z1799,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z739,Z3598,Z739,Z739⟩,Z1407,(R u70 Z1938 70),(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2823,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,Z3936,Z935,Z935⟩,Z1553,(R u60 (R u42 Z2237 42) 60)⟩,⟨⟨(R u42 Z434 42),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u6 Z1063 6),Z4012,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1647 1),Z2390⟩,⟨⟨Z618,Z3375,Z618,Z618⟩,⟨Z1210,Z4093,Z1210,Z1210⟩,Z1834,Z2610⟩,⟨⟨Z777,Z3661,Z777,Z777⟩,Z1439,(R u7 Z1973 7),Z2730⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2844,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z970,Z3952,Z970,Z970⟩,Z1575,Z2281⟩,⟨⟨Z503,(R u122 Z3201 122),Z503,Z503⟩,⟨(R u70 Z1099 70),Z4031,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u42 Z1701 42),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u6 Z651 6),Z3425,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1327,Z4132,Z1327,Z1327⟩,Z1866,Z2648⟩,⟨⟨(R u1 Z808 1),Z3757,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1480 u89 89) u125 125),Z2022,Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2767,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3818,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,Z2034⟩,⟨⟨(R u7 Z292 7),Z2850,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z978,Z3961,Z978,Z978⟩,Z1582,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z512,Z3231,Z512,Z512⟩,⟨Z1110,Z4036,Z1110,Z1110⟩,Z1716,Z2476⟩,⟨⟨(R u70 Z667 70),Z3446,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4138,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1879,Z2653⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2791,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3903,Z884,Z884⟩,Z1518,Z2062⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z2885 u64 64) u184 184),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z3979,Z998,Z998⟩,(R (R Z1613 u64 64) u160 160),(R u42 Z2335 42)⟩,⟨⟨Z557,Z3300,Z557,Z557⟩,⟨(R u71 Z1150 71),(R Z4057 u26 26),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1773,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z701 7),Z3522,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u60 Z1384 60),Z4157,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u6 Z1912 6),Z2676⟩⟩,⟨⟨⟨Z141,Z2810,Z141,Z141⟩,⟨Z913,Z3923,Z913,Z913⟩,Z1539,(R u107 Z2205 107)⟩,⟨⟨(R u1 Z382 1),Z2904,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1037,Z3999,Z1037,Z1037⟩,Z1631,Z2365⟩,⟨⟨Z590,Z3323,Z590,Z590⟩,⟨Z1187,Z4077,Z1187,Z1187⟩,(R Z1821 u164 164),(R u122 Z2578 122)⟩,⟨⟨Z752,Z3611,Z752,Z752⟩,Z1418,(R u70 Z1947 70),Z2703⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2832,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3941,Z947,Z947⟩,Z1562,(R u60 Z2242 60)⟩,⟨⟨Z459,Z3158,Z459,Z459⟩,⟨(R u6 Z1073 6),Z4017,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1658 1),(R Z2407 u43 43)⟩,⟨⟨(R Z628 u69 69),Z3384,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1232 57),Z4098,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1845,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z787,Z3689,Z787,Z787⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z1988 71),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3825,Z849,Z849⟩,(R Z1502 u26 26),Z2039⟩,⟨⟨(R u7 Z296 7),Z2856,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z3965,Z982,Z982⟩,Z1586,Z2311⟩,⟨⟨Z521,(R (R (R Z3236 u59 59) u64 64) u191 191),Z521,Z521⟩,⟨(R u7 Z1120 7),Z4042,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1731,(R Z2483 u111 111)⟩,⟨⟨(R u70 Z674 70),Z3475,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1354,Z4142,Z1354,Z1354⟩,Z1884,Z2657⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2796,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,(R Z3907 u26 26),Z894,Z894⟩,Z1523,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2890,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,(R Z3983 u26 26),Z1002,Z1002⟩,Z1617,(R u42 Z2340 42)⟩,⟨⟨Z562,Z3310,Z562,Z562⟩,⟨(R u71 Z1156 71),(R Z4062 u26 26),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1778,Z2544⟩,⟨⟨(R u71 Z714 71),Z3548,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u60 Z1394 60),Z4163,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u6 Z1920 6),Z2683⟩⟩,⟨⟨⟨Z164,Z2814,Z164,Z164⟩,⟨Z924,Z3927,Z924,Z924⟩,Z1544,(R (R u107 (R Z2220 u105 105) 107) u123 123)⟩,⟨⟨(R u65 Z396 65),Z2908,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z4003,Z1045,Z1045⟩,Z1635,(R Z2377 u106 106)⟩,⟨⟨(R Z602 u5 5),Z3351,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1194,Z4083,Z1194,Z1194⟩,Z1826,Z2586⟩,⟨⟨Z761,Z3641,Z761,Z761⟩,(R Z1426 u124 124),Z1952,Z2713⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2836,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3945,Z951,Z951⟩,Z1566,(R u107 Z2258 107)⟩,⟨⟨Z474,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z474,Z474⟩,⟨(R Z1079 u150 150),Z4023,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1679 65),Z2440⟩,⟨⟨(R u6 Z638 6),Z3390,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u122 Z1308 122),Z4105,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1849,Z2639⟩,⟨⟨Z792,Z3749,Z792,Z792⟩,Z1457,(R u71 Z2000 71),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z870 u26 26),Z3895,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1508,Z2045⟩,⟨⟨(R u71 Z302 71),Z2862,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z987,Z3969,Z987,Z987⟩,Z1595,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z541,(R (R (R Z3260 u111 111) u123 123) u125 125),Z541,Z541⟩,⟨(R u7 Z1127 7),Z4047,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1744 u106 106),Z2487⟩,⟨⟨Z682,Z3495,Z682,Z682⟩,⟨(R (R Z1371 u89 89) u123 123),Z4147,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1892,(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2802,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z3911,Z899,Z899⟩,Z1531,(R u42 Z2126 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2895,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1019,Z3987,Z1019,Z1019⟩,Z1622,Z2345⟩,⟨⟨Z574,(R Z3315 u124 124),Z574,Z574⟩,⟨Z1170,Z4068,Z1170,Z1170⟩,(R u107 Z1786 107),Z2553⟩,⟨⟨(R u71 Z726 71),Z3559,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1403,(R u6 Z1925 6),Z2692⟩⟩,⟨⟨⟨Z190,Z2819,Z190,Z190⟩,⟨Z929,Z3931,Z929,Z929⟩,Z1549,(R u42 Z2234 42)⟩,⟨⟨Z421,(R u57 Z2926 57),Z421,Z421⟩,⟨(R Z1054 u69 69),Z4007,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1639,Z2384⟩,⟨⟨Z612,Z3359,Z612,Z612⟩,⟨Z1202,Z4088,Z1202,Z1202⟩,Z1831,Z2601⟩,⟨⟨Z771,Z3647,Z771,Z771⟩,Z1430,(R u7 Z1967 7),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2840,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z958,Z3949,Z958,Z958⟩,Z1571,Z2277⟩,⟨⟨(R Z496 u43 43),(R u122 Z3197 122),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u70 Z1093 70),Z4027,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u42 Z1695 42),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u6 Z647 6),Z3417,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u122 Z1315 122),Z4109,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1857,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z802 1),Z3754,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1477 u89 89) u125 125),Z2016,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3899,Z876,Z876⟩,Z1512,Z2054⟩,⟨⟨(R u71 Z310 71),Z2875,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z992,Z3975,Z992,Z992⟩,(R (R Z1609 u64 64) u160 160),Z2331⟩,⟨⟨(R Z553 u140 140),Z3293,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u71 Z1142 71),(R Z4051 u26 26),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z694 7),Z3505,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,Z4152,Z1375,Z1375⟩,(R Z1902 u69 69),(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2806,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z3915,Z905,Z905⟩,Z1535,(R (R (R u42 Z2140 42) u58 58) u170 170)⟩,⟨⟨(R u1 Z373 1),Z2900,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1028 u5 5),Z3991,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1627,Z2357⟩,⟨⟨Z578,Z3319,Z578,Z578⟩,⟨Z1178,Z4072,Z1178,Z1178⟩,Z1800,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z745,Z3602,Z745,Z745⟩,Z1409,(R u70 Z1940 70),(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2824,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3937,Z937,Z937⟩,Z1555,(R u42 Z2238 42)⟩,⟨⟨(R Z442 u26 26),(R u122 (R u121 Z2977 121) 122),(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u6 Z1065 6),Z4013,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1649 1),Z2392⟩,⟨⟨Z619,Z3376,Z619,Z619⟩,⟨Z1212,Z4094,Z1212,Z1212⟩,Z1835,Z2613⟩,⟨⟨Z778,Z3663,Z778,Z778⟩,Z1440,(R u7 Z1974 7),Z2736⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2845,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z973 u148 148),Z3953,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1576,Z2283⟩,⟨⟨(R u107 Z504 107),(R u122 Z3202 122),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u70 Z1100 70),(R Z4032 u26 26),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u42 Z1704 42),Z2472⟩,⟨⟨(R u6 Z653 6),Z3427,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1333,Z4133,Z1333,Z1333⟩,Z1869,(R u60 Z2649 60)⟩,⟨⟨(R u1 Z809 1),Z3810,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1481,Z2023,Z2762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438093 ok2438093)
