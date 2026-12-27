import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s2466176 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 508966138500743216) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 14227767313) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 14497259668)) (node (node (lf 1433735) (lf 141304358756543) (lf 1433735) (lf 1433735)) (node (lf 26940786647049) (lf 119859250413626) (lf 26940786647049) (lf 26940786647049)) (lf 4228358177) (lf 105181121531399715324264476)) (node (node (lf 3691175955) (lf 3244321) (lf 3691175955) (lf 3691175955)) (lf 7449468967) (lf 1646665) (lf 55531981545509)) (node (node (lf 981886983818403986) (lf 3187075) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307680295) (lf 6375989323) (lf 1117024664621220008))) (node (node (node (lf 1220741) (lf 9445818464107210014896) (lf 1220741) (lf 1220741)) (node (lf 29140078370853) (lf 92369177608216) (lf 29140078370853) (lf 29140078370853)) (lf 8389107757) (lf 119311307448473)) (node (node (lf 1543675923) (lf 1157564759124410608) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123428) (lf 123159530176596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570617411) (lf 8523604047)) (node (node (lf 18143619751945) (lf 3178801) (lf 18143619751945) (lf 18143619751945)) (lf 7583703087) (lf 128107668906181) (lf 129757741613220)) (node (node (lf 10805813397) (lf 16107217008) (lf 10805813397) (lf 10805813397)) (lf 31339772813353) (lf 8781650092566125297862) (lf 68726792429645))) (node (node (node (lf 9740205152083120300038) (lf 17249018041) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 125906229469349) (lf 109962437656616) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022027194524) (lf 423388948615282762)) (node (node (lf 46730922074131) (lf 3211529) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550758563) (lf 139653010145376) (lf 12550758563) (lf 12550758563)) (lf 55531042086981) (lf 53332690051153)) (node (node (lf 119309428007061) (lf 3162443) (lf 119309428007061) (lf 119309428007061)) (lf 3557187603) (lf 13893214411) (lf 7047258185)) (node (node (lf 10805829787) (lf 12482723847) (lf 10805829787) (lf 10805829787)) (lf 8120639513) (lf 132506252353743) (lf 132507057823917))) (node (node (node (lf 1417349) (lf 17181941948) (lf 1417349) (lf 1417349)) (node (lf 3691372583) (lf 131953475846196) (lf 3691372583) (lf 3691372583)) (lf 69823216672815) (lf 51133398294605)) (node (node (lf 99516339658901) (lf 3326223) (lf 99516339658901) (lf 99516339658901)) (lf 15906218155) (lf 8412670170696942895236) (lf 141302345441441)) (node (node (lf 10404368998033204142098) (lf 3211615) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270246767524986900) (lf 6241755205) (lf 62129453998121)) (node (node (lf 53328528777241) (lf 16912449543) (lf 53328528777241) (lf 53328528777241)) (lf 1116994424494424216) (lf 679955) (lf 16175194319)))) (node (node (node (node (lf 1161964990027153414) (lf 132507192074449) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 6644129827) (lf 15033171985) (lf 6644129827) (lf 6644129827)) (lf 4094124085) (lf 6376022087)) (node (node (lf 1695919) (lf 140203773386943) (lf 1695919) (lf 1695919)) (node (lf 3837174995301750325256) (lf 136351925076026) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4094042145) (lf 69825498701915)) (node (node (lf 100615582834835) (lf 3195173) (lf 100615582834835) (lf 100615582834835)) (lf 12819243183) (lf 44535120437257) (lf 486445941139456068)) (node (node (lf 1946378261) (lf 1089553) (lf 1946378261) (lf 1946378261)) (lf 279253966913945638) (lf 7449862223) (lf 16040681643))) (node (node (node (lf 73735) (lf 9445818463007429755056) (lf 73735) (lf 73735)) (node (lf 10773132750418941878306) (lf 109961363914776) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 95509714816837451367415836) (lf 136904298930329)) (node (node (lf 1812127763) (lf 1157563659344281824) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034107016) (lf 138552693194836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 140202833862875)) (node (node (lf 252219172996694024) (lf 3162419) (lf 252219172996694024) (lf 252219172996694024)) (lf 7583703081) (lf 8560262142083443769540) (lf 7449894983)) (node (node (lf 1302559) (lf 139271) (lf 1302559) (lf 1302559)) (lf 3825655833) (lf 62128917192783) (lf 13429788191944442740780))) (node (node (node (lf 7379454313395251101828) (lf 141303956185305) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526037914533249156) (lf 125355600674856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228341791) (lf 414381199000682522)) (node (node (lf 46731190542357) (lf 3326217) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 139653278580836) (lf 3020251173) (lf 3020251173)) (lf 112713432342723) (lf 53332622934096)) (node (node (lf 6789122479188201341064) (lf 3342667) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840803) (lf 13893198019) (lf 7584161833)) (node (node (lf 10671579287) (lf 14227767303) (lf 10671579287) (lf 10671579287)) (lf 136901614297269) (lf 132506252353737) (lf 139104127590573))) (node (node (node (lf 918828892453732484) (lf 2089087) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 100617059377319) (lf 102266795671606) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 68725718605853)) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12684992677) (lf 4899528771) (lf 1153045214564909216)) (node (node (lf 102815008792731) (lf 3178861) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447589) (lf 14027432139) (lf 132506789388457)) (node (node (lf 123705863954589) (lf 10200743953) (lf 123705863954589) (lf 123705863954589)) (lf 2287666513556575436826) (lf 51132995625029) (lf 17114718415)))) (node (node (node (node (lf 1204359) (lf 132507057856721) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 16107044881) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 6308905030)) (node (node (lf 270353) (lf 141304359002337) (lf 270353) (lf 270353)) (node (lf 128104984289447) (lf 119860189937736) (lf 128104984289447) (lf 128104984289447)) (lf 34088618950688) (lf 6510338079)) (node (node (lf 819742003801809030) (lf 3211559) (lf 819742003801809030) (lf 819742003801809030)) (lf 16040452267) (lf 468418346611163144) (lf 486445941139210276)) (node (node (lf 4093911069) (lf 12080685108) (lf 4093911069) (lf 4093911069)) (lf 12819308727) (lf 14966989007) (lf 15839346858))) (node (node (node (lf 1122439) (lf 6577340466) (lf 1122439) (lf 1122439)) (node (lf 95119098552483) (lf 125354526933016) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 1117012018828214424)) (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (node (lf 102816082665643) (lf 131956025983066) (lf 102816082665643) (lf 102816082665643)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 119307817394327) (lf 3309885) (lf 119307817394327) (lf 119307817394327)) (lf 132503030849705) (lf 8560262142083443769480) (lf 60480119652422)) (node (node (lf 6375612447) (lf 10200743943) (lf 6375612447) (lf 6375612447)) (lf 3825639465) (lf 62128917192777) (lf 16175177901))) (node (node (node (lf 368669) (lf 8389492828) (lf 368669) (lf 368669)) (node (lf 30239321546787) (lf 139649252048936) (lf 30239321546787) (lf 30239321546787)) (lf 8523341879) (lf 14899962010)) (node (node (lf 10182981046451145187346) (lf 3260685) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315267629) (lf 138555109113976) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 53332488618016)) (node (node (lf 7969822190145161576584) (lf 3260753) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286643) (lf 1679437) (lf 66528037642341)) (node (node (lf 14966579351) (lf 15033171975) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 8855446076609906933904) (lf 7584211023))) (node (node (node (lf 385055) (lf 8523595838) (lf 385055) (lf 385055)) (node (lf 819750800968704134) (lf 123157516910646) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551833775) (lf 68725987057741)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (lf 1433647) (lf 598087) (lf 827491)) (node (node (lf 120409073885339) (lf 3342701) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 15906513101) (lf 136905372803273)) (node (node (lf 1008894837821505680) (lf 12080021521) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 270248416591036442) (lf 50583239802948) (lf 62129856946257)))) (node (node (node (node (lf 1597587) (lf 141303419314385) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 16912449553) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860061) (lf 123709622493385)) (node (node (lf 1319057) (lf 141304224751857) (lf 1319057) (lf 1319057)) (node (lf 128105521160357) (lf 136352864600136) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 8523604059)) (node (node (lf 13745439023113) (lf 3195179) (lf 13745439023113) (lf 13745439023113)) (lf 8781505959783715651750) (lf 119310502125705) (lf 130307497435301)) (node (node (lf 6241624093) (lf 14228168788) (lf 6241624093) (lf 6241624093)) (lf 12282290327) (lf 16040714443) (lf 62129722662989))) (node (node (node (lf 1122313) (lf 17047683254) (lf 1122313) (lf 1122313)) (node (lf 125905692565667) (lf 139648178307096) (lf 125905692565667) (lf 125905692565667)) (lf 851282596235411612) (lf 51133398278219)) (node (node (lf 10403111059) (lf 3293443) (lf 10403111059) (lf 10403111059)) (node (lf 12550774955) (lf 125359358771296) (lf 12550774955) (lf 12550774955)) (lf 55531042021443) (lf 1144037465621479582)) (node (node (lf 101715631349909) (lf 3178821) (lf 101715631349909) (lf 101715631349909)) (lf 1080961229026295952) (lf 1486237360290627659) (lf 60479716769830)) (node (node (lf 4228112407) (lf 12080021511) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 114912858317001) (lf 16980484301))) (node (node (node (lf 1286289) (lf 68726725247036) (lf 1286289) (lf 1286289)) (node (lf 3691323431) (lf 116560312827956) (lf 3691323431) (lf 3691323431)) (lf 34638576148511) (lf 53332555817045)) (node (node (lf 117108257235091) (lf 3211535) (lf 117108257235091) (lf 117108257235091)) (lf 3984766962290204688420) (lf 125908377215173) (lf 141302345490641)) (node (node (lf 32437673615379) (lf 3244381) (lf 32437673615379) (lf 32437673615379)) (lf 33538661834773) (lf 7315497035) (lf 66527500738601)) (node (node (lf 2214846489) (lf 16107044871) (lf 2214846489) (lf 2214846489)) (lf 833265998702641304) (lf 5704933443) (lf 8523735119))) (node (node (node (lf 1302673) (lf 17249067247) (lf 1302673) (lf 1302673)) (node (lf 31338833174565) (lf 138550679928886) (lf 31338833174565) (lf 31338833174565)) (lf 1144019321196298398) (lf 105180088500219139439820828)) (node (node (lf 2080579607) (lf 3244315) (lf 2080579607) (lf 2080579607)) (lf 7449485359) (lf 113812943986883) (lf 811043)) (node (node (lf 120409073868947) (lf 3285391) (lf 120409073868947) (lf 120409073868947)) (lf 103366241058964) (lf 5436465227) (lf 1117024664621449416)) (node (node (lf 2617548835) (lf 12482723857) (lf 2617548835) (lf 2617548835)) (lf 103916399583387) (lf 50583239688212) (lf 508967238281003088))))) (node (node (node (node (node (lf 286739) (lf 141303419363565) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 14228267092) (lf 3422871587) (lf 3422871587)) (lf 103366643761306) (lf 118761551593620)) (node (node (lf 1695879) (lf 17114718431) (lf 1695879) (lf 1695879)) (node (lf 57727649128485) (lf 123157785346106) (lf 57727649128485) (lf 57727649128485)) (lf 4228325409) (lf 1826911)) (node (node (lf 3691241495) (lf 3277089) (lf 3691241495) (lf 3691241495)) (lf 7449600047) (lf 44535120453701) (lf 59930430971973)) (node (node (lf 981886983952621714) (lf 3219847) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307680279) (lf 7449731147) (lf 16040960203))) (node (node (node (lf 1351813) (lf 8892402629997261095088) (lf 1351813) (lf 1351813)) (node (lf 55528357437477) (lf 98966247473176) (lf 55528357437477) (lf 55528357437477)) (lf 8389107741) (lf 136903762026649)) (node (node (lf 1812111379) (lf 1157564759124410592) (lf 1812111379) (lf 1812111379)) (node (lf 8560081976655523119240) (lf 125358553464916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644359235) (lf 8523603999)) (node (node (lf 31338296188949) (lf 3211569) (lf 31338296188949) (lf 31338296188949)) (lf 3288703017) (lf 119310502109321) (lf 1062977070777794724)) (node (node (lf 12684894365) (lf 16644087928) (lf 12684894365) (lf 12684894365)) (lf 31339772813337) (lf 1712209) (lf 68726792429613))) (node (node (node (lf 110512261243017) (lf 16712016089) (lf 110512261243017) (lf 110512261243017)) (node (lf 125906229502117) (lf 116559507521576) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 3468402267056396386330)) (node (node (lf 46731190509587) (lf 3227913) (lf 46731190509587) (lf 46731190509587)) (node (lf 837765199746654370) (lf 131956697071716) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953868503918762827842) (lf 53332690051105)) (node (node (lf 101715631349897) (lf 3195211) (lf 101715631349897) (lf 101715631349897)) (lf 3959873587) (lf 120410282221763) (lf 7047258153)) (node (node (lf 10805829783) (lf 12483354682) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 123709085556937) (lf 139104396091597))) (node (node (node (lf 1417373) (lf 140754468831420) (lf 1417373) (lf 1417373)) (node (lf 88858040197222780681601030) (lf 136351522422836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672799) (lf 68725718605909)) (node (node (lf 117108525703317) (lf 3178773) (lf 117108525703317) (lf 117108525703317)) (lf 11879686309) (lf 8412670172895966150788) (lf 141302345375905)) (node (node (lf 10404369013426501156891) (lf 3244383) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 252230719546621972) (lf 7315497029) (lf 66527500509225)) (node (node (lf 6509830173) (lf 16912539772) (lf 6509830173) (lf 6509830173)) (lf 1531963) (lf 6107586627) (lf 16175194287)))) (node (node (node (node (lf 1204357) (lf 132507192074417) (lf 1204357) (lf 1204357)) (node (lf 3615787041520735256611) (lf 15033573472) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4094124077) (lf 6376022039)) (node (node (lf 927837191354318982) (lf 1153061708313116862) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3837174995301750308872) (lf 138550948364346) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 34088887451696) (lf 53332690034719)) (node (node (lf 100615985504407) (lf 3227941) (lf 100615985504407) (lf 100615985504407)) (lf 16040468655) (lf 468418346611163204) (lf 486445941139456036)) (node (node (lf 4093878299) (lf 1187973) (lf 4093878299) (lf 4093878299)) (lf 279253966913945622) (lf 4058707078566841499718) (lf 15973843146))) (node (node (node (lf 188423) (lf 811091) (lf 188423) (lf 188423)) (node (lf 10773348923201055662114) (lf 116558433779736) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103916399665325) (lf 136903761928345)) (node (node (lf 3422740499) (lf 3162371) (lf 3422740499) (lf 3422740499)) (node (lf 1400875) (lf 139652204838996) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 252219172996677640) (lf 3309875) (lf 252219172996677640) (lf 252219172996677640)) (lf 91882494582086001678942224) (lf 7969930299079227113608) (lf 7449894951)) (node (node (lf 2214846491) (lf 1187847) (lf 2214846491) (lf 2214846491)) (lf 8120639543) (lf 53331750395977) (lf 16175177957))) (node (node (node (lf 237585) (lf 1153058409375531192) (lf 237585) (lf 237585)) (node (lf 8412526040113556504708) (lf 131952670539816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341883) (lf 423388398255423514)) (node (node (lf 46732801155093) (lf 3178765) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 136355548954736) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 53332622934048)) (node (node (lf 7969714099905612644488) (lf 3178833) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 14698537163) (lf 8121032777)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 101717107875993) (lf 8265082710607389065360) (lf 9298240007367613317292))) (node (node (node (lf 253969) (lf 69826438225983) (lf 253969) (lf 253969)) (node (lf 100617059360931) (lf 109963377180726) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 53332555767885)) (node (node (lf 7822122132367603810436) (lf 3326229) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 15906218149) (lf 4899528771) (lf 1153045214564843680)) (node (node (lf 120407194837147) (lf 3195245) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447573) (lf 13758980293) (lf 136904835899593)) (node (node (lf 123705863954585) (lf 10201735192) (lf 123705863954585) (lf 123705863954585)) (lf 279256166205636650) (lf 51132995624981) (lf 17114718383)))) (node (node (node (node (lf 1335431) (lf 132507057856689) (lf 1335431) (lf 1335431)) (node (lf 93469629776035) (lf 16107315312) (lf 93469629776035) (lf 93469629776035)) (lf 33539064504349) (lf 6308904982)) (node (node (lf 401425) (lf 141304358969585) (lf 401425) (lf 401425)) (node (lf 101716168335497) (lf 123158724870216) (lf 101716168335497) (lf 101716168335497)) (lf 32989107322912) (lf 69825498701903)) (node (node (lf 819742003734659206) (lf 3227943) (lf 819742003734659206) (lf 819742003734659206)) (lf 12819226791) (lf 468418346611146760) (lf 130307766132933)) (node (node (lf 6241394717) (lf 12214902838) (lf 6241394717) (lf 6241394717)) (lf 12416639143) (lf 16040730831) (lf 15973564586))) (node (node (node (lf 1237127) (lf 2089209) (lf 1237127) (lf 1237127)) (node (lf 99517145063587) (lf 131951596797976) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 1117015867454455960)) (node (node (lf 3025491222364862709779) (lf 3227907) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11745468587) (lf 136354072559706) (lf 11745468587) (lf 11745468587)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 119307280507017) (lf 3162431) (lf 119307280507017) (lf 119307280507017)) (lf 132503030833321) (lf 8560262142083443753096) (lf 60480119652390)) (node (node (lf 2080595991) (lf 10201653272) (lf 2080595991) (lf 2080595991)) (lf 3825639449) (lf 101553310987325458780586000) (lf 16980484325))) (node (node (node (lf 630813) (lf 8389492796) (lf 630813) (lf 630813)) (node (lf 2751782947) (lf 100067638165556) (lf 2751782947) (lf 2751782947)) (lf 8523341871) (lf 122060489179290)) (node (node (lf 10182981059645553156114) (lf 3293453) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4094009381) (lf 139654620758136) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 123710025179345)) (node (node (lf 7969822190145161560200) (lf 3342673) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638579237) (lf 5436448843) (lf 62129454227529)) (node (node (lf 14966841503) (lf 15033491552) (lf 14966841503) (lf 14966841503)) (lf 136901614280873) (lf 8855446076609772716176) (lf 7584210991))) (node (node (node (lf 647199) (lf 69826371108926) (lf 647199) (lf 647199)) (node (lf 819750800901554310) (lf 125356540198966) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551833759) (lf 68725987057693)) (node (node (lf 30238247673875) (lf 3277079) (lf 30238247673875) (lf 30238247673875)) (lf 3288719403) (lf 5302181955) (lf 6778806339)) (node (node (lf 102815008776339) (lf 3162479) (lf 102815008776339) (lf 102815008776339)) (lf 103366442524836) (lf 15906480325) (lf 136905372803241)) (node (node (lf 1008894837821472912) (lf 12080783412) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 279255615845777434) (lf 50583239802900) (lf 62129856946225)))) (node (node (node (node (lf 1597603) (lf 141303419314353) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 16912621692) (lf 29140078338083) (lf 29140078338083)) (lf 4094074925) (lf 136904298930389)) (node (node (lf 1450129) (lf 141304224751841) (lf 1450129) (lf 1450129)) (node (lf 101716705222793) (lf 138551887888456) (lf 101716705222793) (lf 101716705222793)) (lf 5570601027) (lf 6376087583)) (node (node (lf 31337759301653) (lf 3244331) (lf 31337759301653) (lf 31337759301653)) (lf 1450033) (lf 119311039013061) (lf 129757943210180)) (node (node (lf 10805813403) (lf 14630821978) (lf 10805813403) (lf 10805813403)) (lf 855785096552431766) (lf 14966972615) (lf 62129722662957))) (node (node (node (lf 40134926082057) (lf 2039929) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229436579) (lf 98967321215016) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429913260) (lf 51133398278171)) (node (node (lf 84672462880915) (lf 3326211) (lf 84672462880915) (lf 84672462880915)) (node (lf 102816082649251) (lf 131956428636256) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 1144037465621381278)) (node (node (lf 119307817394325) (lf 3195205) (lf 119307817394325) (lf 119307817394325)) (lf 3691421747) (lf 1486237360290619458) (lf 1908841)) (node (node (lf 6375596055) (lf 12080701492) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 123709085573325) (lf 16980484269))) (node (node (node (lf 1417361) (lf 141304224653501) (lf 1417361) (lf 1417361)) (node (lf 30239724199971) (lf 119858847760436) (lf 30239724199971) (lf 30239724199971)) (lf 69823216705591) (lf 53332555817037)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (lf 11879686315) (lf 125908377247941) (lf 123710025113761)) (node (node (lf 50031738740763) (lf 3277149) (lf 50031738740763) (lf 50031738740763)) (lf 29140480991253) (lf 5436448837) (lf 57731139051561)) (node (node (lf 53328528793625) (lf 16107233392) (lf 53328528793625) (lf 53328528793625)) (lf 1116994424628740264) (lf 5704933395) (lf 8523735087))) (node (node (node (lf 1433745) (lf 17249067231) (lf 1433745) (lf 1433745)) (node (lf 22542605918217) (lf 139650191573046) (lf 22542605918217) (lf 22542605918217)) (lf 1144019321196232862) (lf 105181121531399715726983196)) (node (node (lf 3691192343) (lf 3277083) (lf 3691192343) (lf 3691192343)) (lf 4228243499) (lf 109964519030918) (lf 1876069)) (node (node (lf 837756402579759250) (lf 3309935) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 5436465223) (lf 1117024664621449384)) (node (node (lf 2885984291) (lf 12483436602) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 119311307415701) (lf 508967238281003056))))) (node (node (node (node (node (lf 548883) (lf 132507192107217) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 14630469649) (lf 6644097059) (lf 6644097059)) (lf 104466155389082) (lf 14295793812)) (node (node (lf 1433759) (lf 17114718399) (lf 1433759) (lf 1433759)) (node (lf 3837174995301750325284) (lf 125356808634426) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4094107697) (lf 6510338139)) (node (node (lf 84022336846697872777953286) (lf 3326241) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702699) (lf 40136939708425) (lf 59930430971941)) (node (node (lf 1286173) (lf 1089543) (lf 1286173) (lf 1286173)) (lf 30239992635415) (lf 6375989319) (lf 16040960171))) (node (node (node (lf 1613957) (lf 9445818464107209818288) (lf 1613957) (lf 1613957)) (node (lf 55528894308389) (lf 100065759117336) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 136904298930377)) (node (node (lf 3422724115) (lf 1157564759124345056) (lf 3422724115) (lf 3422724115)) (node (lf 8560118005452542083208) (lf 131955623329876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 3615931174303144902723) (lf 105785658228184424664121374)) (node (node (lf 252219172996694036) (lf 3244337) (lf 252219172996694036) (lf 252219172996694036)) (lf 62125695672361) (lf 128106595131529) (lf 7449944135)) (node (node (lf 12684861589) (lf 16912523388) (lf 12684861589) (lf 12684861589)) (lf 66524279136309) (lf 53331750412361) (lf 13429734148748914294828))) (node (node (node (lf 6198790635083801870468) (lf 16712016057) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6641602578041397330052) (lf 119858042454056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341815) (lf 423388948615282714)) (node (node (lf 46732801122323) (lf 3260681) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 136354743648356) (lf 1417261) (lf 1417261)) (lf 11953940561512800755778) (lf 53332689952801)) (node (node (lf 119309428072601) (lf 3244363) (lf 119309428072601) (lf 119309428072601)) (lf 3691405347) (lf 13758980291) (lf 8121098345)) (node (node (lf 12819112095) (lf 13422362631) (lf 12819112095) (lf 12819112095)) (lf 101717107974313) (lf 132505178579145) (lf 139104396091565))) (node (node (node (lf 1679517) (lf 16980476092) (lf 1679517) (lf 1679517)) (node (lf 96218610196643) (lf 138550545711156) (lf 96218610196643) (lf 96218610196643)) (lf 96114251522628260181950494) (lf 51133398294557)) (node (node (lf 117110136316053) (lf 3195157) (lf 117110136316053) (lf 117110136316053)) (lf 12685025453) (lf 8412670172896167501956) (lf 1153045214564909264)) (node (node (lf 10404369013426366930962) (lf 3318163) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 270245118056103956) (lf 7315628109) (lf 136905372803301)) (node (node (lf 6509830169) (lf 17046683655) (lf 6509830169) (lf 6509830169)) (lf 34638710399027) (lf 6107586579) (lf 140203907735759)))) (node (node (node (node (lf 1335429) (lf 141303419363537) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 15301640209) (lf 11208532131) (lf 11208532131)) (lf 4094124061) (lf 5570617367)) (node (node (lf 1187857) (lf 141304359002361) (lf 1187857) (lf 1187857)) (node (lf 92919941079177) (lf 139650460008506) (lf 92919941079177) (lf 92919941079177)) (lf 34088887451680) (lf 6510338127)) (node (node (lf 100615985488019) (lf 3309861) (lf 100615985488019) (lf 100615985488019)) (lf 11745452199) (lf 360328107062231048) (lf 468429893160960036)) (node (node (lf 6241361947) (lf 10201636888) (lf 6241361947) (lf 6241361947)) (lf 252231819058266134) (lf 14027448523) (lf 15973843114))) (node (node (node (lf 319495) (lf 811059) (lf 319495) (lf 319495)) (node (lf 10773348927599370608674) (lf 119856968712216) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 103916399665309) (lf 1117015867454554312)) (node (node (lf 5570224147) (lf 3187075) (lf 5570224147) (lf 5570224147)) (node (lf 1342097980676988962) (lf 123159932829786) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 111063963566275) (lf 140202833862863)) (node (node (lf 88520954929301) (lf 3178813) (lf 88520954929301) (lf 88520954929301)) (lf 97318524526761) (lf 8560226109437932765320) (lf 6644359207)) (node (node (lf 2214846487) (lf 1105937) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 62127843418185) (lf 16980517101))) (node (node (node (lf 368657) (lf 2072701) (lf 368657) (lf 368657)) (node (lf 8412526040113757855876) (lf 136350717116456) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228309039) (lf 122610245001371)) (node (node (lf 46732801187861) (lf 3195149) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 138554572243056) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 436900847076114464)) (node (node (lf 7969822190145161576596) (lf 3211601) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 92484965266054652776169490) (lf 14698504387) (lf 8121032745)) (node (node (lf 14966579355) (lf 14630469639) (lf 14966579355) (lf 14966579355)) (lf 136901614297257) (lf 8855378520966094717072) (lf 1957999))) (node (node (node (lf 385041) (lf 8523726942) (lf 385041) (lf 385041)) (node (lf 783718705347707014) (lf 116560447045686) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551866543) (lf 68725987057749)) (node (node (lf 7822230218758660702340) (lf 3162391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 15906349229) (lf 5302198343) (lf 9445746397715736690848)) (node (node (lf 102814874558611) (lf 3244397) (lf 102814874558611) (lf 102814874558611)) (lf 101716973625493) (lf 15906480331) (lf 136904835899561)) (node (node (lf 123705863938201) (lf 11274616849) (lf 123705863938201) (lf 123705863938201)) (lf 279256166205636634) (lf 46734814781461) (lf 1144046262788145326)))) (node (node (node (node (lf 1597575) (lf 141303419347153) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 16643981329) (lf 1351717) (lf 1351717)) (lf 68723570860085) (lf 5503500310)) (node (node (lf 663569) (lf 141304358969569) (lf 663569) (lf 663569)) (node (lf 128105521160359) (lf 125357748158536) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 69825498701855)) (node (node (lf 1253401) (lf 3309863) (lf 1253401) (lf 1253401)) (lf 16040452263) (lf 128106595147973) (lf 130307766132901)) (node (node (lf 4093878293) (lf 12483338298) (lf 4093878293) (lf 4093878293)) (lf 12416639127) (lf 13893198023) (lf 1941613))) (node (node (node (lf 1368199) (lf 2039991) (lf 1368199) (lf 1368199)) (node (lf 125905424130211) (lf 136349643374616) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971885) (lf 1794139)) (node (node (lf 10134659219) (lf 3260675) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 138553095848026) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 1144037465621479630)) (node (node (lf 119309428007063) (lf 3309887) (lf 119309428007063) (lf 119309428007063)) (lf 797232803100295312) (lf 1663051) (lf 57181181886502)) (node (node (lf 4228112411) (lf 11274616839) (lf 4228112411) (lf 4228112411)) (lf 8120639541) (lf 101553901283135817486237712) (lf 15906676941))) (node (node (node (lf 630829) (lf 8389361724) (lf 630829) (lf 630829)) (node (lf 30239724216359) (lf 102266661453876) (lf 30239724216359) (lf 30239724216359)) (lf 8523341855) (lf 14698496154)) (node (node (lf 86321931657363) (lf 3326221) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 139654889193596) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 141302345490649)) (node (node (lf 1269787) (lf 3178845) (lf 1269787) (lf 1269787)) (lf 31339638579221) (lf 5167996997) (lf 62129454227497)) (node (node (lf 8191210140627843104918) (lf 15301640199) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280857) (lf 696403) (lf 69826572574799))) (node (node (node (lf 647215) (lf 69826371108926) (lf 647215) (lf 647215)) (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (lf 860289795624386718) (lf 68725718556749)) (node (node (lf 1677910035) (lf 3162395) (lf 1677910035) (lf 1677910035)) (lf 3288719399) (lf 581699) (lf 6778806307)) (node (node (lf 120407194820755) (lf 3211631) (lf 120407194820755) (lf 120407194820755)) (lf 103366442524820) (lf 1062963875027697860) (lf 132506789159081)) (node (node (lf 1008894837687255184) (lf 12214255633) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 105016045559979) (lf 46734747664404) (lf 62129856716849)))) (node (node (node (node (lf 873787397950718084) (lf 141303419117745) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357404707) (lf 17046683665) (lf 55528357404707) (lf 55528357404707)) (lf 4094074909) (lf 123709622493337)) (node (node (lf 1712273) (lf 141304224686305) (lf 1712273) (lf 1712273)) (node (lf 128105521225897) (lf 139651399532616) (lf 128105521225897) (lf 128105521225897)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 18143619768329) (lf 3260715) (lf 18143619768329) (lf 18143619768329)) (lf 3288719401) (lf 128107132035269) (lf 129757943210148)) (node (node (lf 10537361557) (lf 15033475168) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 16040714439) (lf 68727060930637))) (node (node (node (lf 9740061028098951421958) (lf 17249018089) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 99517413531813) (lf 100066832859176) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429913244) (lf 51133398212635)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 11745452195) (lf 136354475212896) (lf 11745452195) (lf 11745452195)) (lf 55530505183301) (lf 1144036915530023070)) (node (node (lf 101715094446217) (lf 3227973) (lf 101715094446217) (lf 101715094446217)) (lf 3959857203) (lf 113813212455107) (lf 7584161893)) (node (node (lf 6375858207) (lf 12214255623) (lf 6375858207) (lf 6375858207)) (lf 3825541145) (lf 123709085573321) (lf 139104396091621))) (node (node (node (lf 1679505) (lf 17181941996) (lf 1679505) (lf 1679505)) (node (lf 3154436131) (lf 123157382692916) (lf 3154436131) (lf 3154436131)) (lf 69823216705583) (lf 68725987057755)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (lf 11611234469) (lf 7822338331541218279556) (lf 141302345490593)) (node (node (lf 50031738707987) (lf 3342685) (lf 50031738707987) (lf 50031738707987)) (lf 33538661720085) (lf 6241787981) (lf 66528037642313)) (node (node (lf 6509830175) (lf 16643981319) (lf 6509830175) (lf 6509830175)) (lf 1116994424628740248) (lf 745555) (lf 13503584177088541343790))) (node (node (node (lf 1695889) (lf 17249067199) (lf 1695889) (lf 1695889)) (node (lf 26940786663433) (lf 109963645616186) (lf 26940786663433) (lf 26940786663433)) (lf 1144019320927797406) (lf 105181121531399715726917660)) (node (node (lf 30238650327059) (lf 3178785) (lf 30238650327059) (lf 30238650327059)) (lf 7449468971) (lf 113263121064070) (lf 59930162520133)) (node (node (lf 981871590655615122) (lf 3342703) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 6376005711) (lf 1080992018976014504)) (node (node (lf 3422855203) (lf 13422362641) (lf 3422855203) (lf 3422855203)) (lf 104466222637226) (lf 14497259716) (lf 508967238280806448))))) (node (node (node (node (node (lf 548899) (lf 141303419363561) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 14630920282) (lf 3422904355) (lf 3422904355)) (lf 1548349) (lf 118761551593620)) (node (node (lf 1695903) (lf 17114587327) (lf 1695903) (lf 1695903)) (node (lf 3837174991453258285064) (lf 131953878499386) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4094107681) (lf 53332690034767)) (node (node (lf 87421443301523) (lf 3178789) (lf 87421443301523) (lf 87421443301523)) (lf 11879702695) (lf 44535120453641) (lf 59930162274341)) (node (node (lf 2214830107) (lf 1106053) (lf 2214830107) (lf 2214830107)) (lf 34638307581975) (lf 7449731143) (lf 15906463915))) (node (node (node (lf 1105927) (lf 9445818464106941382832) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 102264782405656) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 123709622395033)) (node (node (lf 5570207763) (lf 1157564758855909600) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034123400) (lf 136353669906516) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 123710025195727)) (node (node (lf 252215324504653832) (lf 3309873) (lf 252215324504653832) (lf 252215324504653832)) (lf 7583703085) (lf 128107668971721) (lf 7047012391)) (node (node (lf 846764701413228692) (lf 17046741118) (lf 846764701413228692) (lf 846764701413228692)) (lf 3825655849) (lf 62127843434569) (lf 13429788193594314162220))) (node (node (node (lf 7379382255801213173892) (lf 16711884985) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412490009117514285188) (lf 123156577386536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341807) (lf 423388948615217178)) (node (node (lf 29139004497941) (lf 3293449) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703019) (lf 138553766936676) (lf 3288703019) (lf 3288703019)) (lf 11953940565911115702338) (lf 53332555735073)) (node (node (lf 119309428007049) (lf 3260747) (lf 119309428007049) (lf 119309428007049)) (lf 3691405331) (lf 14698520779) (lf 7584161865)) (node (node (lf 14966595743) (lf 13422878792) (lf 14966595743) (lf 14966595743)) (lf 101717107974297) (lf 132506252353741) (lf 139104127590605))) (node (node (node (lf 1679533) (lf 140754468831420) (lf 1679533) (lf 1679533)) (node (lf 100616656707747) (lf 139650057355316) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 68725718605901)) (node (node (lf 117110136348821) (lf 3227925) (lf 117110136348821) (lf 117110136348821)) (lf 15906250925) (lf 1630279) (lf 1013431976446263456)) (node (node (lf 87421711769747) (lf 3342687) (lf 87421711769747) (lf 87421711769747)) (lf 270246767524872212) (lf 3984911095072614334532) (lf 132506789388489)) (node (node (lf 87046200935750735069642768) (lf 17046757502) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064487963) (lf 1744981) (lf 140203907735727)))) (node (node (node (node (lf 1597573) (lf 141303419347177) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 15302008932) (lf 11476967587) (lf 11476967587)) (lf 8389107771) (lf 6375923735)) (node (node (lf 139273) (lf 141304359002353) (lf 139273) (lf 139273)) (node (lf 128104447402149) (lf 116561655005256) (lf 128104447402149) (lf 128104447402149)) (lf 34088887386144) (lf 8523620447)) (node (node (lf 711652314142883974) (lf 3162407) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819226795) (lf 468414498119122952) (lf 486444291670442020)) (node (node (lf 2214830101) (lf 11275378728) (lf 2214830101) (lf 2214830101)) (lf 279253966913847318) (lf 14027448519) (lf 130857723052202))) (node (node (node (lf 581639) (lf 679987) (lf 581639) (lf 581639)) (node (lf 10773348927599370633253) (lf 123155503644696) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 139100906021045) (lf 1117015867454554264)) (node (node (lf 3422773267) (lf 3195139) (lf 3422773267) (lf 3422773267)) (node (lf 1342104577880981547) (lf 125358956118106) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1613893) (lf 140202833862815)) (node (node (lf 88520954929289) (lf 3277117) (lf 88520954929289) (lf 88520954929289)) (lf 132503030849709) (lf 8560262138234951729288) (lf 7449665575)) (node (node (lf 4228128799) (lf 1187975) (lf 4228128799) (lf 4228128799)) (lf 66524279136281) (lf 62128917192781) (lf 16175177933))) (node (node (node (lf 630801) (lf 68726792364093) (lf 630801) (lf 630801)) (node (lf 1368103) (lf 138549740404776) (lf 1368103) (lf 1368103)) (lf 4228309023) (lf 14899962058)) (node (node (lf 10182836931263069331474) (lf 3244301) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094042157) (lf 139654083887216) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 53332622835744)) (node (node (lf 7969822186296669536392) (lf 3244369) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 981897982156300482) (lf 7047028777)) (node (node (lf 12819095703) (lf 14630838362) (lf 12819095703) (lf 12819095703)) (lf 136901614297241) (lf 8855446076609906966672) (lf 8523751535))) (node (node (node (lf 647185) (lf 8523726910) (lf 647185) (lf 647185)) (node (lf 819747502366670982) (lf 119858981978166) (lf 819747502366670982) (lf 819747502366670982)) (lf 140200551866527) (lf 53332555767837)) (node (node (lf 7822230220957683957892) (lf 3211543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8707709976289488486564) (lf 5302198343) (lf 1153045214162190496)) (node (node (lf 120407060603027) (lf 3309933) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 14027432133) (lf 128108474212521)) (node (node (lf 725166411895472272) (lf 11275477032) (lf 725166411895472272) (lf 725166411895472272)) (lf 279256166205571098) (lf 51132995510293) (lf 1974385)))) (node (node (node (node (lf 1335443) (lf 141303419347121) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 16644186232) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860077) (lf 6308806678)) (node (node (lf 1187977) (lf 141304358904033) (lf 1187977) (lf 1187977)) (node (lf 128104984289445) (lf 131954818023496) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 6376087631)) (node (node (lf 18143619768341) (lf 3162411) (lf 18143619768341) (lf 18143619768341)) (lf 16040583343) (lf 128107668906183) (lf 128108474179749)) (node (node (lf 6241361941) (lf 13422862408) (lf 6241361941) (lf 6241361941)) (lf 105015642742935) (lf 14966972619) (lf 68727060930661))) (node (node (node (lf 1630343) (lf 2089143) (lf 1630343) (lf 1630343)) (node (lf 99517413499043) (lf 138548666662936) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 52233044189211)) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 11611234467) (lf 139652607492186) (lf 11611234467) (lf 11611234467)) (lf 55530505150531) (lf 1008928926708908190)) (node (node (lf 88520954912905) (lf 3350935) (lf 88520954912905) (lf 88520954912905)) (lf 1080961229026328720) (lf 1486230763086635074) (lf 60480119423014)) (node (node (lf 6375596059) (lf 11275395112) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 101553901350691461298487312) (lf 15906676909))) (node (node (node (lf 1207006484530167824) (lf 68726725247036) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 3154452519) (lf 109963242962996) (lf 3154452519) (lf 3154452519)) (lf 34638576148527) (lf 122060489179290)) (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (lf 7315365933) (lf 125907840344261) (lf 123710025179297)) (node (node (lf 50031738724379) (lf 3195229) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834789) (lf 6241755211) (lf 66527500738633)) (node (node (lf 1318945) (lf 15301927012) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 6107603027) (lf 69826572574767))) (node (node (node (lf 9961593105864873607174) (lf 69826371108926) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 26940786663461) (lf 136351656640566) (lf 26940786663461) (lf 26940786663461)) (lf 1144019321196298414) (lf 68725718556701)) (node (node (lf 30238650343447) (lf 3195163) (lf 30238650343447) (lf 30238650343447)) (lf 4228259887) (lf 647239) (lf 811075)) (node (node (lf 120409073901723) (lf 3244399) (lf 120409073901723) (lf 120409073901723)) (lf 101167217803412) (lf 1695823) (lf 136904835670185)) (node (node (lf 1335331) (lf 12215001142) (lf 1335331) (lf 1335331)) (lf 105016045559963) (lf 414377900465750036) (lf 62129722499121)))) (node (node (node (node (lf 1122437) (lf 9445818464107210014928) (lf 1122437) (lf 1122437)) (node (lf 55528894275619) (lf 17046839422) (lf 55528894275619) (lf 55528894275619)) (lf 8389107765) (lf 136903762026697)) (node (node (lf 1204243) (lf 141303956250849) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 119860995244116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 31337759301641) (lf 3309867) (lf 31337759301641) (lf 31337759301641)) (lf 62125695688745) (lf 114912455598217) (lf 127558718357668)) (node (node (lf 12684861595) (lf 15301910628) (lf 12684861595) (lf 12684861595)) (lf 3825655861) (lf 16040845519) (lf 68727060930605))) (node (node (node (lf 9740205143287027277830) (lf 17249018073) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125905692598437) (lf 102265856147496) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022429847708) (lf 52232909905947)) (node (node (lf 29138736029715) (lf 3178761) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550791339) (lf 138553498501216) (lf 12550791339) (lf 12550791339)) (lf 55531042054213) (lf 1843297)) (node (node (lf 119307280490633) (lf 3342661) (lf 119307280490633) (lf 119307280490633)) (lf 3557187619) (lf 120410416455883) (lf 8121032805)) (node (node (lf 3468267126628559306774) (lf 12214919222) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 8120639529) (lf 132505178595529) (lf 132507057823949))) (node (node (node (lf 1286277) (lf 140754468831420) (lf 1286277) (lf 1286277)) (node (lf 3691307043) (lf 125356405981236) (lf 3691307043) (lf 3691307043)) (lf 69823216705567) (lf 53332555816989)) (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (lf 12684992683) (lf 8412634141899923931268) (lf 141302345441489)) (node (node (lf 10404224882845128286226) (lf 3162463) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524986916) (lf 7315529805) (lf 66528037642281)) (node (node (lf 2214830105) (lf 16644104312) (lf 2214830105) (lf 2214830105)) (lf 1116994424628641944) (lf 680003) (lf 17114734831))) (node (node (node (lf 1302663) (lf 141304358887647) (lf 1302663) (lf 1302663)) (node (lf 57727649128487) (lf 116560715481146) (lf 57727649128487) (lf 57727649128487)) (lf 4228358193) (lf 105181121517887267174711324)) (node (node (lf 2080563219) (lf 3211553) (lf 2080563219) (lf 2080563219)) (lf 4228243495) (lf 113263053914246) (lf 59930162520101)) (node (node (lf 981886983952629915) (lf 3252619) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638441930775) (lf 7449747535) (lf 1117020815994978472)) (node (node (lf 6644080675) (lf 13422960712) (lf 6644080675) (lf 6644080675)) (lf 104466222637210) (lf 118761551593620) (lf 508967238012370992))))))
set_option maxRecDepth 524288 in
private def p2466176 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x12bc3844c9f813a025c27384f1193d33de39e870899eb0ca43ff4b558c3e2d52679c82f0be533c60c886ca99df0cec1d2838a99db107c1b04ceb8de21e5c5f04ce98f9a1e32673c4bf0bf133965f489fe99c7027404b89af00fa14c429984cb09fd33864198a1e99bf2f044fb4b9b8e7a2e6a66ec54f0f15336e3e7873099b300ec2874cd78f9a21ba5aac76b16a9318e221844b18c533562ee8be899a71774342861096ab027404b8b5499a31d1c667c4f1199b16c42854ccb8a120a2a664c68518cd331e3b38b9e998b1ef404e809b1132330e3b2882899831a244364cbf895e17c265ec44b10dd32ee1c3873699730e2c59c838891b7236c03b4cb78fbe222a65ac0fb196713c430a4cb1817a03c40a44caf8bba1a145f44cad8f7a30d2655c5b1194532a63b489ee994f127c29b4ca58bba184a651c1e50da132860788612993f14ac4ff4c9d84820f7a64dc2c1080932663cb8708992f079464ac0fb0249324e20383fe992317745934c8f8f2a1c72646c8830f15321e04e809b190d322e3ca87df104932263b386f1141d321e3ef8826990b1e5c4284c158de23052641c7ed0f153206072815298ff0cec1af4c3d89ce30f263ec0bd18e531ee06f837898f30f7c1bb4c45911e311263bc4810d9531d61ed80e507bd31ce257860298e308945a34c6f904a31b63ca870898d71f3c4364c6981960d8a633c5b10d913196112835e98c70ffc4fd4c6189ce184209ac141026a02ea62fc5d517d131764f58b2718b720dc4fb4c59817a30e262bc40710a93156228838898a708941b34c5184b2313e1948288989b07943654c4b9066285a624c5d50d06184a623c5d50c25311604e809b0fbe1eb44124c4386521fea620c6a90dd530fe2ea85f0987b1f343984c3b880e219261cc5d50be530de0ed86ce986b223c42f4c33911e2172618c68f10d92ea625f8ba8985f0d0c1c54c2d8b622002615c4f10e6930a63e68732984f12f43844c258966308e274850e9843177c4564c1f8d06193a60ec4450715306e0728376983312bc3024c178f2a219260ac2590e69304e2fa8c118cde303e2ec85db160130362608708981702f41bb4c099356023406080c91601301e0ef80c7024922be4c188ae980b078c586cb0d00ed300e2738614980303ec30a4bff85a60b342494bfd8b621fe25fdc33b07152fe60ee844f09212fde063836096e7032c5b94bf583ca1b3a5f9c40909192fc61da8bef867a10241af48cb9196015a5f6c5d517cd2fae3ab8be096130d04456c8ad16112fa6278861097cf032c2f94be5883e21525f1c0cb06c12f8625f870890e7112c43949419302250221ec4a90ad6138a21dc43d00c610ea5cec5c717392f7e2b8856f0e352f7638f899e97b700ec0954bd98d062f025ebc82917ab0c2c40f4bd384ca0a925e8c7950e352f3e34286ca979b13643034bcb88b62df25e4c45110dd2f1e2178860978b1e543fe4bc38d1e2f062288870977f03943004bbd84821da438e4b0f961e255a5ddc7ad10b92ee62788730976f09043b48bb58f561c725c4c57d1711257e4c0895e91c311445af48bd80ee22f44704bb389221fd43674bb1882a0fb25d7c5b10d9d2eb62ee86850c892eae41785f4975316c42894ba7885e21925d2c17908092e8e3df806897431f644364b9f89b21c6a5cec7bf10511f163e187c497371f3c5ccc6f10e612e5e2788b958de21cd25c9c6f10f9e1cf43994b9188d60ffa5c7c31301152e36273873097171a4c3678b898afe21b23e2c7c500d12e1e26c871e970b13542fe48f5930223d25c1c1d308f92e06438858910dd236603b816111b223de4c188f696ff1e5c39e8b4696fb1a3c4384b7b8c22161c4364b798faa21b25bbc42f07fd2dd6120876f0e392dce2ea85f496e3103c42a4b6f8a96195a5b6c4cf0bf92dae3e4806896d31a0c4364b678d1221c25b2c3c507352d8e46c87db00ed2d86219886496bf1f3c43748b7916e05825aec65d10a92d6e277873096b31bc43864b57915a245c156491392fe244a5aac4d90a652d4e3d9885e96a313dc30885890e6122c603b88b111b12d3e2ee8697123b13dc30848b19162246415648b791f622dc48e82ac969b25e448e4b4b867a10541af4b49897e1c325a3c6f10e152d1638f871d0ae61f040344b438e3e1c742b984dc96830b043c94b3f8ada195259ec2590e652cee2b6885c9673040c0808aee966f02f42f94b35842a1c82599c0bd06c52cc61ff81d30ca12cbe0bc8650965b03ec1c54b2b897e17c2594c25907112c9e07d8612964b1e2c2cf864e964721e442f4b218f9a1e2a58fc0c50be52c76390871b0eda091257fc009044e2bfa58dc46d08092c662198af8962f1e343c982ed0ada01a258ac31304252c4e446886096231fac3c64b0f930623fa586c8d9119b015c45888cc961722b40628b0991560022583c54d0f212c160628b03819a2c060048aff80ae22ac4c088ca95fb1d443854afb91ae26044a54af98f761ee40344af78a961ac43274af588b621ba579c79715e3107c4294aef84be0984576c00900ee22bc4c188d895d7236403b4ae989521e2a573c0e50c052b96120871e95c71d145304add95b62b741d5824115c30efc51e4adf8e8a2a9256ec39d06e62b6e1d583b514a52b6656c8ac50e7a2b2a56cc73f0e8a2b0a56bc021016e06740bd807900d1) (ReplayFast.packedGroup 6 0x294460a8a7a9bc3167c3f68ddf810a1aea35cc02300420dda35ac6b9010e1ad26eec08300fe1aea6edc807101e1e2a6ecc4cb0a55375e3aa875f1589012604b80489bab375451e83a9144137561de83a71449374e55c865d155d37465398d6514a5373e51680fb14dd373616d878c9b97254432e899a9b9312a42678dc099bb005c66e4dc797ca21443cb8a5e9b8b1bc412c8dc390621cd4306c60d071937063c589cf0f9536fe3c68dbd8e42271e10789c69acb08945a54cdd81be279e1bb837505d2091a4f1c54d0a8e137c2fe49df867a0ec463249db888a0e9c24549d789a6274e2a684ac939f1e2c1708792939707941de8492938f0b7412249c3868611141d38b2893772ba426d8cdc936f088c5a349b3867636fa00ec9a1003926be4cc89ba935b264c4db49a5934a26ca4cdc99d135d262e4d189ac9307269c4c14981932e26024bfc99112fd25e64c6897892d7267c4b54965931e25924abc99512ad25464cd89508117262c04549479316251a49bc989126d00c600f8030804f261401349bf804635924c3c3051b79012600f8048808b007c0224047803e011a01fc08f007d00f6047803c8083023c020403f805200fa01ec0290079010601480408117261c0454015802a022a009c01301150046008808a803b276c00e49bb939600724dbc9bf003926ce4f1801c935f274c00e49ad93be00724c1c9e7003926064e3801c92ff26ec00e4979936600724b5c9d7003925964db801c92af270c00e4951939e00724a3c9af003924de4d6801c8103020400e407f80fe007201bc037003900d601a801c806300c400e4027804e0072041c083003900ce019801c80af24dc02b4009926e0022482c9371209232649b88c891d724dc475407792ca01da45cc9651171231e4b288c691a325e446848bb92f222ea45ac9791169250e4bc8950926725e44a348c592f22312459c97f1165242e4bf890a91e325fc47848e792fe239a461c97f118524ae4c1896a9253260c4ab49199306250a48bc983123124264c1890891cb260c472434d93020d32487c981126523b64c0891691bf260448748dd930223b21a6c92906992356495834c80ef237c03b48d191ba01da02bc8d500ad233e46780569177234402b40099176002245cc8b9001122d645a8008916722cc0044d1d8e82347259cc02b16712bbe0168aee99d71d1c6754d238de2348a603c3b3180d35a61eb8d689abf0f5c6af4c718e8631c2195c0930655079e04881e6820b00ac0824263805a098a2d9c0950b6516de04a85b68b6b02542da4d6585ba35926dec09b1b79347e04e8d1e8ba302742e844ff806e13fa27dc03709f513f601b84fc89c300942704049806201222e9c09d0ba5172e04e85ca8b9f02742e745cd813a1732074c02101d103b601080ec81d7008407540ef804203ba19ac09b06690ce604d833883df02640f741f3813207ca022c031008907d604c81f4808f00c4023410f8066043a088c033022109c601a8270822700cc08944dd804a137219bc09b066d0936011824c83e302640f8426f806a09ba139c03504e509b601a826c89c7009427144df804a137a272c02509c9092e011824a848f008c123424980460922122c0230489359e0108d66887b009421e48ab8de21bdc37c8009045622ac4c089069b7f20b41a282290e1536f616d83369b771ed438e4db983ca0ecc2464db78a96193a6dac54b0f1536ce02185309b63152c2d04daf87462cb26d6c6830dcd36ae02181529b531e1c32a4da789ae1c8a6d2c7b50f1615ac38d4da3839a0ffa6d0c7af0f6201a26cfc2b907f936760cb885491af235c03b4d9b8a821e2a6ccc4f11a81365e16a835e9b2b14442898497098d364e3398d91884e21526c7c30306020e226c6c69510e1362e063842706c136260cb83609b0f2c9c417838c9b0b305c40048d380ae25944694d838d3236062ee86109aff20ac3844d7d8f2a1c826bdc65d153d35e64108571104d35de257850a9aeb0cec07d83a3071935ce3788aa29ae32304457c8af001124f64bf893c9adf0bdc17a83889adb101c1fe4d6b817a0d8249dc983127535a63bb862b1095352610a8d489acf02dc0ce80ee9acb083c1254d63808605226b0c21107f9357e021862b02a1357632e88509ab703ec5154d59808614ca6abc2dd07f9355612f86f90e65354e2a3864e95f716d457d80769aa30b041fe4d4f842a0d7a6a6c4cd0e35352e18d8d49849e0a7a6a3c4e71a8d35066a087309a8f168c2954d45880e214a6a1c5dd153d350641586149a7f135c38d4d3d81e20e6a69dc40507fa067c58b4d3980ee235c45f4d378f2a1e325d1c7c1174534d638587110de6130a699c755188534c61a1845b07d934be43084798ca2193c176819f167601a223bc479010a11da696c4f10c2d33c63398cf110a9118e2318d2b8d4621c2694c68d0d9e349e2bd86109a4b019403384389a471cfc39a4d2186ee0dcc0d280ea96872d0c012871e9a3f15c42e54d1d8de22f8268dc3431a3311141c44d17846a1c725c7c035171d345619887e7104d344e01080250c05344617284389a1f0cf419d8a689a1b277c0454d0b833e195246bc98111ad342601080250c0925ce4c089729a0f01dc08288dd12f223ca682c79b064e2002681c33d06bd340625f850a99ff1f346184cfd8f2a33ee194880099f3)) (q (ReplayFast.packedGroup 6 0x112c1d88a091ecb0cf420a8be510a615942088f63031a0fb27b1c6791176256a7b0c01312c93d7e009898a9ebb01c41564e4b9c960342746c6711d190b260fd82c905593d6e30b8611015a04127acc0a10bc2184a7abc00301a13d562d286ce9ea7151c2e54f51906a29b27a7c601154d3d3626c85fc9e97340c2088f49842e2c027a3c5e10152184a7a2c4d30bf93d0e19e841106c222ec0518f4191f6058279fcd6b0c013cf62798f3b1e662b0279dc4f31e73112c19e8f37882a214c79ac3eb10de1e54674c2ab19d13cce3368be496f71a845bd4f318b0e1842797c6a117413bbe3498eee9e43235c7908aea89e713cc72e4f2d89822c32795c7cf14c13ca6064812a9e4f235c5758eaf1e3617cc2f884c10972232c06188ae9e4b3c6c2f84f2381920304790c8cb096a22ba78fc91915d53b1e37a86f3115d38c63478c4689e738c42798ac1157e26745058ec69e3b3abc5f38f1b8bb2176c4574f198d8e144a78bc8d715d6236c45988cb1d5e12d2697c211058513ce69784f31c613c5606680c51196233c45688c304a600fc1434f139cfe2b22279ce4f09e53c462048db889e729442798ad31e1f20d47854f0d93be2b22785c9c314f53c263d9871c9e0f2b4c2228e87906a29ea279ca1d13ca0cf431a83b91d7e10442048bf106c2085c0628f0709e63b940b083ec89e70ee419e8a1d13ca10241b080cb018a2fc410b84111d7e111422384491dea1a342ea86130c2204142798e869e0f23e447d88b3117619ac25a4f05811e024c1454f0385561e323adc4bf0eb63c062f8882b16913bfe17c830105093bf624e88309df717cc2fc8ea30982232a77cc40702aa0fb277bc8d715d6232c75784c10bf13bd646b88db15d6232c75784b511662c7e2ed8b1e896b176425a85f09de712bc3904ef1880e2182777cb890d913bb60aa86509dd712fc3884ee98e42267a773c2b70f193b962048ee383ba1232770c66f1dbf078c3654ebf867a104c75ec0cd06c134be7188ebf1a5e3af456a4edd802a004401a4edb80760a2275eca4f1d7a2b4276cc7b70e413b5e01d85129d7b0ee450c89e11d7934be6978a5115a60ee4430885d080e3b34768c7b3159134be6978ed1154d3b563cc8ed38b5e1fe2768ca43077227245008ebd9bd21a54349833d0896102475e4ec991ca0342697cec907623b24430885d080e34246f486831a5e3b34767c7b3141d3b361128d029d9708943884ec99a1227bc763c4791d8b1a0c6f44ebf9c623afc7278ad49d871f3c5664ec180ae257433f4ebf87c6393c50f8d0b1555236617e88d89d7b0d841f6848b1b7212340518187063a034447388da88f3218423c885c9a1721743d9886110ba0bb46848d2f1a1606940348b3b0caa02dc6f34d0b85da342430086050c3e15cc26f80690952342a75dc6f915d93ae63b28eb78f9e2aea75ac4af0be93ace25782151d631ecc3904eaf8cde19ac4664ead8772104619e84109d570d8c754c82b0bda1c32753c7cf15e93a9610b8221181d33d62d88cf49d4717642ed88ac9d4319ac7464e9f8bca22ca74ec7a700ae25c263ec22518f93a6e3b18a9498fb1c3463e83629d33178c4184e9784ae094c5764e9588120d82749c5a30d913a4646b89389d1f196c746c5ab0d913a2e38f871b05d60912744cbdf0b9539be194848a88231044732c22106bd395e19489ca9c63395c73786fb1c32399456089e515562adc7188a6691d7131406788eb127d3a1e45a88f29d0b17543084e8381963a0632c85f29cdf395c70c8e6f1cfe2b5441a8de314f139fe3d9885c9cfb2fa454e4e7b86520ec42454e7991ce23e273bc45b071539d647180d09ce71ecc38d4e6f9cae38647378e719bd22b52737ce5d1c3239945698ab70bba18445f882150f6613c43908e6d89b22a72735c71d0e3e1e543de84d9159e2a74734c75f1ccf0ca46164e659c3237a2731c0e30c0d395e70c8e571cc337a45644e5f906a29ca72bce571cbb299c7278a5c9cb7117c22e8b0c9caf395c7278e369cb3045c3654e5793be291a72aca6513be293a729c73b0e15394641a8a529c9f112c5be4e4d82ba2c02725c8e7119d39262b288ca9c8f16c42884e45888a29ea721c09501221b3a499c8fb126614da720cab90d0a2aba503ca07002a004400989509c630cf47184e3f898a38f6004893e9c770cf44184e399486277c52c4e3793be2942711ce2302bd38d60d680a9030e057a718c6590bba20c42f88c390c82127406285551c62131449c8e338df222b2718c6110a061b22717c79510b938b63358e2b898217c2714c6f11061389e3428a5a9c4b2a843428a9e9c4723dc5754e21923214da70fc3bf1c3b0ed451d4e1b9c360eb41dc8a529c3728ec1d28a3c93bf10244ef4e199c321a3c34c8aac9c332b043428ab69c2f0d0c1c44e1585661e3a709cabd0cba2aca708c5910b3614c2707c445081e122a706c2c11a75382e2d785a91619382628d85211045381e07d86169c0b381451e83c3144938161d783ad1441380e0e6817c9c030f0c01d828a9bff2b0432e8ab69bfb2b243ac8a509bf72e8c0348df989b61c826fbc311062a084a6fac2c11b421e326f9cda10f1537c604485970f26273c1614def8b36165c2564ded83a204426f5c59b09fd37966f28de9889621c26f3c1cd02f537965e08a689bc7116c4384c159592) (ReplayFast.packedGroup 6 0xb241f54fdf9fbe21c44da89ed082a0cf45f290030cea19dc46683ed205e2e040db8aeaa08f0ecc0684fdf93da1afc7ef8870a08b1d445244fc983fe08aa208c8b105063f242084fdf882a0cf45f2885320063f7c1f6879d031a3d8a647c215191d40fe3a48fe18f9e40c27b2c5ad0acd10466f4844b14223d941d8841517ca214c33a86770822234c4b78d650f493d961d886bf142210545f28fe11ec93f7e20a833d1fbe2f92674c3eb19d221ba81ec5651f9f234c7e74ffb8baa03147fd50398cee19d472d48b185060f8c458903d149e226c6f486832072189434c903f1489410e190848aa0830ecc5f1503d91620a0c6f4903d1f922b3281fc85d10c234941768439033e068c32986eb0b1a173281ecfc9067a102481c86290c3628cc7ec8aa4a073226c34183e3207140ee37b8830a0731ba442e8861034640de17684389fbb20d453a4fab89e22a3a458c33d1fba293c4f689b5149a292c225840910e240bc4378b810f9a22c452487b31f561e32458c409067a2fc41f583ed043e089c4585035929616ca819c4af017a17d27eec3b11fb940c604a80930ffd40be22e902d8fae21ba5b5c7c716d540ae7828225141940a60d086eea04f12ec28550258132027437750238a9e3702810c023004a3ac280fc02f0056185280ec8bf007d406e2de86eca03316cc80bc05712a52c2e58588caa02b13043cc8eca9fbb37a480a8fdc916306dc4584fdd87620cf456589d91422112c20484111fba2fc280ac44b20293f761f68fdd07d540562048e6ea02718647a6501189e2403e398882b0c21403680190091196402e338879d10a14026339900788322152802ccf11d1a232a801c41720031e7c4294fff85f20c041444ffd85aa214a7fdc1050c2539761de81e509210a0e1418e5c9ff3393c5334ff78f361fea7fac6f904a61cca7e3c5fd1ed712a479ec56b09bd34d649d88cd044634d2786c65109e73e7430242839f26294414183b114a213cc6b28ac889e72b042798f33155513ce7868a5109e62b4c50e89e515823cf43118a390d221a347b5867117c93dae7e38aeb088e3c4279ec415067a3cfa786ca5109e62b4c5a58215082a0cf41b08f0d153a28744f28ac11e7a188c51c8d8b017e2f943388fe71e953cf605e86009e1b1dac5c344f397ca2b041dc8f330cba3dac79e42839f2613cc56a8f0d05053fce278850a9fe31e643cd8fef9186233a786ca5108122264567832914a2276c74342839f2629441418f0c9fd31b247d7c1b10da10a0e7c98ad515a60a0c2798faf1fd22fc27f6c5af0ac61fe27f5c2151de53fa610a87bd07c63e6469287210e3a201c3b38ae909b939ae2eb85f085073e4c5288ad307722b542798faf08123b3456482830d06102419e83b906c202f45f882150f7a287c56089a71c32193c328860510ca15ac0cf806905be287c4d38b17100e39aa141cf9315822944569828308120ee419e8a390bce27945608bf106c2085c05e8f590c02188454e8e6d01a2238c4568fe789d23f52736c1e3032e1b2a141c3b908123b345648a1d13ca0cf462681e51d5a2fc41b08bf70d9e12344e580bd017e15742238449050639b47a58fc70bc634a45754fe5817a1812599c21516653b0617b82889cdb179c50e8ec10ac215743028ed71cd93f8e7d181e6841308241564fe1867a3f7e31b83ec9fbb2e044378217036e0bf44584fdb8e3a1c843b584dc9fb30edc5f14fd7906a27d27eac5df0c213f4e192879f0ff53f4604a8e0a9f9f25bc3d24fcd8f4623327e5c14f02a206840f84fc9889639ea7e3c3b717ee10444664e7b881239ea7e2c6830ca13e967d2864e9f8713647e0c7671f7f1eac38d4fbd91ce03427ddc2df0f193ee64578f889f6f1c847dac9c70f213ece33780cd18713ec62d786c89f5f229c2794fa78cbe3e9a7d6c5b118ce064c3674f939bd2386419e86830ca205547c94fab85560faa7d4c407182d3e9e0ab86448aaf19142ab864a9f4b073432a4fa391a2240a7d0c6cf0aba1b2a7cfc5350f153e760ce80b701d1391e01780291c8e27127cbc33d1f2d3e6e37a86f30aca2c0246cc33d06c20fb41f580c5036e23627ccc7b310c93e5e2098d889f2b15944664f9388963e4620483ec9f1f085c1b14bf7867a104c5fb4f8d812a02443684f8b882e214c16583ea9f13117c22e8aea9f0f169427685109f0b1e8c4db4e77868639da7c1c44b1eed13ce2798e5c9f0303740d34f7f87d60fbc1a581609efb18847a64f7b84b2385a7bcc5690b953dde2078f7583ca12327b9c4bb0a253cee4f98011002a004c4bf4f078cda2dc2279c4f31e0e3cec6ff8be49ecf313451c4d7b8cda35ea7a1c7cf15493c1e7b38a511e0e0e841dc8a7b106a2b4a783cf6714a22b0431a84f31e0e3d0a7aec1b3015205827a1c4151b2628745f286710822234c48f8d03042e0cf41f683eb1eba3d0a79ecbe5082a0cf41b080bd08222aac7668ac91b2628743388605119e136447383ed153a3d0c05181b30356034401d81289e0f3cf47b38ac109e629447b58f069ee306e40d781289edf06f43468aea9edb1bc43a1870c9ed72f946c98671082a2aac7668ac9067a28744f28d0308220d8410b88cf11a602f4473891f0c0a12bc26c8a9d0ec63dac0688f4b0076143c25184a110613dae05183f11ed30bec1564f679e7a18d42798e4f148e))) (q (q (ReplayFast.packedGroup 6 0x227400e912b223a4334190910d1f52122a866d1151312261457588d7117e23f401e81e7091a106c7b9c8cd222e3dca606c34f229626348b083db001e0034005898b04ea458c4cc85d51326452c4c6833b073e26244c28021003e002c8b38c0d029603c4089916520be0e3430a81a9080e0d841af80c503f24262606c993001e003400581d717e630344ab4bf3873e11145f94c0da29626340f581d722c626642ea8993073e017c0058c0d080e12342218451134e22448b5817d080a45b44458311219945b6012801f0d061b6c30884e70a5613c44cb516b91221aa442e864f0f06222a606c1d722c626644c9833b073e007c011916b091a0e2c1c491150922106c0808103049e0c6c6b782a30e7645a44d3916b13122614007800d0016218444e8865003a1e5488e8f9915d6267c60688cca2d7264c22889a722d32244430516793260e7c8b189990baa452c4c6833b069e26244c2806100be008400f800f001a002c4d28441083e0d841af80cd018a45940a581d7091a124c5ff844d089e44944558b5115d6235c46689210cea0cac3ce8858a2cb264c19d839f001e003400580f1022607241c581cf088a0ffc4ab4f9b9312261461f87111f361c328b1d14b131a187468951618042007c005814f02a6457e0e18112a297264c005800f001a0e7c19d914b134a454487c515ba0ba22ba8a5c993073e452c4ce833b22b6101c4308891134e45762288b2ca2b70cec007800d00162f8c87c515991c200728abc2bf0809455612c8964a29734248a58998a2a711448a65151883e2f8a7aac68d1ea9453e2ee8685164d453641989a6a297264c8a4c0fb03ca0e7c0658124a28f1e5c42c4d7584b235d28a2c22506c5450e11088cca2830094011873b0e3d44fe49c88bf007e032c261513d8f423b2c89dc56110a144e6051815ea26f10948005135897a157428550fba1f62672899c7ab004a008c3b48722a2631914221815507fd24be45d892ea25f19d4428512d8206184a895c73b004a008c3a88bdca2531acc32751278082049a892c02500461cec39f8bdca247315c1bc5121873a0a7a772c4491dc9363622f8d8ca23f0eec5f1511d8faa1a8443a511b892206442454c0d9d8e303288cc3211b1e1ffa88bc55b0aba30fa88ad111091a444e0c9818f187144460cc81951871443e10f8f1aa21b0c846c787faa2171a845bc5109881e214a883c41510a544162d886d0a187009401190c2a207089c880c41b06bd43fe16a8b0ca1fb0afc3c650fb801e0034005866d21f334244d750f3a1e6214287bcea3106243d638085f4a1e720c437e85f0a1e31d64112870aa1df074c0e6840081171abc04550ed9d4643ae4838228a1d31bcc37a88aca1cf018400f8023054a0aa41838336a1cb0ca414250e384b20a12870c32921bf1f3c3fd50dd883e216286dc82b0be9436637a8b00a1af1bac42486e693b70ca44ed50d58d322f02869c7f7051543460a9814f038607c2867c7ad0f1543363f4808aa1971cd407c8e96a1931e5c00e50c7819a431626084b91601430e3ca87971dd143062ea8b26a17f165c32a50bd838e07c285dc68f1bc942e63d1842110b142de3db87b500d142d612c86f7071a040445950b381ca0dd2858c40706f142ae3b88532a13313d427b8aeca12710d421b8068a117210484584af213242ac51c83d721263c4a855d099211620d453d8841073a03ec19d8a1f134e30748558a8ca15f15cc42e50ad9a1642ae43090a990ba10c4219857300d1427622183fe9d07175c7415099a13a2b2442290a90f2a1c7410a8ad5106a426453d50a995e22b52853c1710ca9429606585f4a13b2b5484584af106a29ec19d8847073a424c1eb8a39083e42741b050a38b9214c2850c4a709fd427e2e486eea13b02f406586011555426e3468e06a133107c19d839d06bd424e528908f844a3db2845c83514f60cec422839d21162b5484783d714a2424c20f835ea12f1f34410508b906a29ec4228841073a422c528909321361e5484c8b53212d426619d9098a13729448498a7b0676217c84cc40706bd422e41a8a7b1082211c1ce83d72115425e6388ac8a12708541129092a1170cec51c908b212b3bc41b050938e3e2b22847c8471472422c8478ad4a1230ffc20282df0881423e41a8a7b06760e74676508d87fe0b7c202508b817a032c3018aaaa1130704373508784821c72842c3290ebe1ffa69ac5b31a6a2532841c42303be124a840c38b20be41fe22788d6a0fb214c42884230842157480c507b8e1641e6416835e93c718047ce89e30ca941de42e886105da41cc034857120eb1b9437781c703dd41ce0d28600a0e311ac1fe506f84821edc3da837306ee0694034506d9416004c008899a95ff087c57f506b884a1e8c42950698dea0cfc41850658de21cf43e790650e61419e0179068a0cb1f3c436858520ce00bc4379065037a1cf4378879720621fe446b894b0e1216142ad868f0b6541a64669062a0cf1f3c39e86f10f2e1fe42818708a0cb0bfc5c950638b0a41860de8aeaa0bf0e2c17f838ca0bb177c2748614a0b702fc1a08360a0b31dbc82bc0430a5d415600980150065414e31386191455414634e8ba09d9b0ee4766504f895e17f2826c095011e144c4fe504b8bae19127efc0b501d1218e44e87ad10c522c614188b10822292c2258fdea093) (ReplayFast.packedGroup 6 0x45940ee899ca2df0e040f181df133a18744c651658042008c10d899106ee3ba44238989130a232c46688d711fe248c195827504fa0f7c08a8f8703cd454e007800d0016211c4c5875722da022c4c99125091a26244c284bf0bf217c40c7882f0bb6176475488cf071207e445951258436448e4c88021004642c287dc1e5189a436e368857d0b693ba6007800d001645bc8b6800f001a002c4c9821b132245ec4ca834301160e2c010802306ee0de4203848b0652263c1e891649c0712fc86d8bea8117086c4c88021004642c4005800d001e264c222895708a2269c221805f1dd226843ef90fb112e022c4458e03163543ee007800b001a264c10d8991088a255c8bd89a521f62152861c4f10b69022e44b808b11153ba6007800d0016264c10d8991088a255c8bd90c31349344e3fb8492908f0e0410d89910042008c42383768703086c4c8802100460de420389930016003400791530686255c8bd89a510aa086c4c8802100460de42038380985305dc328438180160034007821b1322264c8a9834312ae45ec4d28d13133219d433b8381134e11448b68989130a214c4378b8110e2123424582f903620b44586438180160034007821b1322264c8a9834312ae45ec4d2882d2246344c4cc866d0cc626744a886a922fe101c419898b1dd2110c1c0917d1342225c4459125185145f68a9800b001a003c10d899113260d0c4ab917b22df45bc4d24ee980160034007821b1322264c1a1895722f6269442987950d520094011917d1dd145fe10d89910042008c1bc517d80160034007821b1322264c1a1895722f626948b68853091a1e5c0eb89a1112e1ba28bdc021004645e62178378a2ef25e48bac0fb071d448e10d89910042008c8915167897217c28a9c21b1322264c010800f001a002c0119167088a255c8a98379085e269487d8c56a2e719343c751539326459c22889a70016003c00691531122225c4d2801d22df086c4c8802100460de420390c3a186214a8a9c00f001a002c8b391531316264c222895708a2269c221821b132200940108023224a0de43018407085e26644d2916f11161f343ef801d21861fe48b8c5a30dc945be007800d00161aa48b58950a2a7454c4c95167a2da459a045c6ad011545b610d8991073a1ae2792c989130a1cd4399858715d623342608f6d0e1208642b28f24a2d7198c42a516793260e2c078821b1322008400f800f001a002c0118379080e12340eb814b22cb03ec4bc427f8bae198c2f9421b8436267413f89a71786264a8b1c72f0c2109fe419827ea2c316c43ff4e658836399213fc993073e0cec13f914d889a452e130838884ff264c1cf833b0436267468489991d7a3ea413f838b071204048a1825f0baa26244c28ef50d1a4264308514388360d7c1c3c2cd091509fe10d8d0913260e7c19d899d001e0034005898b133217547d4827f131226148a18101070e452c30890990df220c28a5c989130a183c7b7914b187e26148a686f9093a22ba8a6d1250e69450e4c9839f0676086c4ce8ebd0baa3ea44c48985071a311c30a86851ede1a3447b81632286452c61f849715dd452e4c486c31d5e106c5ff835ea287031405948c5883a078c246427f9326086c4ce914b131a0cec1cf8989130a003c006800b088a10248a189af229a18844cb848d03c6077468183611c2e0e2c24580a104ee09fc6b780d111c623a446b88c5007a3e1a8a6c34f00c2017c1f184390812264c222914b131a0e7c010801f091a075c8b2814aa287264c1cf84091a06111470b81f91f520cec75e821b133a17544c4898509160b346b78ef50d1a2472895cfef00794336485822a9de33bc42464fa3861a1e327b9c31708f9086e10d8f7322992c6e15f8b1a9c071aa47014f738436264c228800f001a002c8a5898d0c5245841eb8965181b0cec1cf8b2897bb107c245421ba2c626644c986bf2296263419d839f001e0034005898b181a189c4cb8fa3134e2f7475e8fa9043611346b7849103ce23fc48088c31ee53ea619d839f089e040c1c5421b93260e7c19d91631332003c006800b1316452c4c68c0d0c4e2f7475e89970baa0d3c4c489850042007c10d88c115d613b430886150afa03c4080850b0a2212ec258803d04ea0f6c0a486e11f520d7c203841f10c226927d4c989130a3d261108f488437264c1cf833b22c62664007800d0016262c8a5898d181a189c7d189a717ba3af44cb85d5131226147b988bf1186235c27686110c2a15f4080850b097612c446788af0836086c1af4ebd883a3af27b9c00f001a002c7b98407083e45a44d24bdd932e0094011873b0eae2f727b9c36106be03144c489851f5222bc10b821b007a3dca7d4c989096213a461f850b0a1e15748a1803c84ff0c6c127801f00461cec13f82a3131d3e8e8a5898d181a189c4cb9163133217544c986bf06760e7c4c4898508a20e2c88a81031f5243fc866848d0916079c6b78fa2a19b264c1cf800b001a003c228911506760e2c08190cd1de2269287fc6a109da18427d4c00b001a003c4c9916313320e7c228911506760e2c08190cd1f522692866c99308a20cec1cf8989130a107c4378af117ca0d7c5c08d8f0cea43fa7d4c34f13260cec1cf845122c62664007800d0016262c1c580f10042452c4c6801f181a1b840a483db04ea040c31389970d7e)) (q (ReplayFast.packedGroup 6 0x1bc44c48985024e04ac07c80f503be3a5c143828904460c74792518f801e002c006897912ca4504585c97f019646324c6c74309e212fc66c405f8ac612e4585805f13194636128899f044a31c47b6836706c60b5c8c4c41d2311448e2049122a31309444cf89890ac612e402f88caa2ab1a7c438513381f2439e07a9098931f109c06383668d73419400e43998cc617c21cbc5dd2265018625986f30e19017e4c28341067e22b2010c00f001a002c8b6898b072e008400e90e712ca09444cf808b004a007c007800d001620dc4d387cf173613c484284e71302008e2d1852c8043018402f80230d7210e401043718636122a011d15500430034005800f004600841b8897f072e45b44c58251133e34244cc808b004a007c41b89a70baa1cfc8c4899d132e0e644c0852d09ce13fc6f586110b2a1a643278950873309444cf8d0913324504007800d001645b44c5873f072e007c011839909e2263c691824f0549265e128899f0b4617244cb918b897e3fca8c4cd091332003c006800b0116175441b89a7004600841b8897f072e009400f8f330d1e26943088be909ce26044308865102a14b28aac397001e00340058d091332022c030805f004a007c01188370d72269c22085d522aa1f343d6878d07ea0afc42e889d133a1a3c718861117d203c42738981073614b4136881d05514556128899f001e0034005916d13161bc439f8397004a007c39884e709e2260429685c918622672899c6990c253c560f281249dd72e242db43978042008c1cb9132984717ac41880a503fa0d321cbd1410e7609444cf8d09133226141cb89a11dd6263c3ba8997097e1bc43848b4905aa087c78a80c501960334611855f0aca12d428988ad227f22fc01e4c239312261446688cb118222b401e8c229e2b26244c285f50bf220bc75185651d7a232a775c73b04a2267c4c48985044a0e646388f6d098212e44c68341067e22b44598b0b06ce106c20e88ce961709444cf84b9098208944c48985019644fc78a82d105152636128899f044a26244c283631cca032c78a439984a2267c1128989130a12fc5a4875b1d9620ac41686f50de615942fa8ebd1cca2c2a1cbd16d04a21fbc3bd87ef2282003c005916d0e7634244cc825101160184012801f00461de41cb915501e20e6414f883706360cdc4d38089010a1f3c71884ff021e1ffc4ce85a30c4e14aa1ccc39901150e5e3f78251133e022c0308021003e008c2218eeb053e093c1cb8b93134e11ac4ca833d08122f8c246898d03ae358a717ce2f0e11461622a8b0ca2fb1a6443851778bba1a14309516f8cda30fa8a0d141134645b641a808aa2830e74010802322814556128899f01160e6c12788371726269a8a9c5d50c2945061da913386ee2642892c6f70df222ca810c59f0f153e8e0d781b110e13bae18483369dd309b418a8fa29c930d044184381878a0dda128c00f0016003401080230702101c1bc897f083e094263cc91104c50e0601280231afa0e02423c2ff108d264e10181f906bd211e17a848a8703003c005800d10a6094681089a4843720dc4d3408b9dd22684128899f011644cc4c7408b84362644010802304a2267c1bc84070116264c8b68989130a4504245848d06460c7412c8389105a0e3c39a8733035a45f48b78587032615945864251801e00340058ee91342022c4c9916d0436264400f8023224a122c18d8eeb130209443ba91530552093c1e8917684a345b4045800f001a002c1c09125091a3bac4c09189091645541688989130a259463c831d13324614724898d0c4e26740ee825111b6233c346855f0aca1b22128c00f001a002c423898b132645b40459125091a455424582d11dd626048c48965063a31e44cc91851c9217543ac821b130a230c473803f019e17d438384b9050e09444594e498baa022c4c9916d1312261407d81d9164e0e3c30a858504a2235c7248f20a313022c4c9916d068e461e080838aa30b45b40459114a3070d1c8bfc5db10614556007800b001a3bac4c0916d0116264c892848b06363ba44d0916f049e454c8aa4c79908e0e0410d89910042008c3108c78a2a7007c011877505453bae007800d0016211c4c5875722fe454c77584bd22cb1bc43845153801e00340058847131644948bf875722da022c24582cd168d3bae8b6808b001e0034005884713164494245917f22de0bd43ab848d1dd226248a98193119a248c8b2832b133209dc775516f9326003c006800b22da022c10d89911c2e255c429916ea2ff003c006800b108e262c3ab916d0116264c892848d0916086c4c4898505a245fc0c98565119e232c4859183071e0e240d6882d068e0d1445984b30e1a08a4140831d0a26143c2bd88d6a30726248bf856522da022c007800d0016211c4c5912509160b442468193119a253449187571dd20bd48b2832b133209f425f85130a1e1b1c8c0c57b0b6d45fe8b6808b1326003c006800b108e262c892848b05a21d5c246821b13220084011917d22a612f42af87a10a26269413e917b131e0ddc4ca83d1068625e408e838aa2a7003c006800b108e262c892917d0eae45b4045848d0916454c8b289aea2fb264c007800d001645b4045821b1322385c4ab885522df45ec4d25165931245bc46689230042008c10d899106ee3ba4423838105ea0cac13a83df0c3a) (q (ReplayFast.packedGroup 6 0x22b44648219008146463ca87f3231f21942038492a15b0e7413a85011e3a27ac1e5918d13ed002e00590aca153002c85450938016424a82ac00b20a92dae0058b6aa16f002c85b506f801641ba83bc00b20ed11e600584789dbb002c76e4dfb801637ea6fac00b1be938360058e0c8103002c0404ddd801637726f9c00b1be501fe005807e8067002c01940838016020a01ac00b006900de00580369747002c5d14d3b801634ea6d0c00b1b4134860058d208f8b002c3e24b4580162d1258ec00b163901a60058068962f002c58b4af980162be258cc00b1631463619d91898baa38a278ec9ab011a032c0f2821b004a04ac78e88c10081310604e8099188145ee2b984dea2db137c30251418d3221b2899c6210295449e2b5854ea2470b9419b4f7587823dd2873c19f02f5418644e885c9e5b0b741614f23874a31fa77bc57d20c12c4e791800b1626262c4a38af9086e439c00587b312d61eb400e8b1313161d444a38af9086e06143ca8027126e2184448899b106e26b477b87f90ff634cc76a85a906420c9c46588d31e5a24344d99080a1f339744bc4f238f5a00744c187cf1e45439e1ce83c106ea03844bc4f239e46260a77bc00b1626262c3d6801d0f6625ac4a38af90f2a439c1d5843710c21d440c28027126e22444cd8b470fa208541bc80bd01c2039c4bc89af03ca2ffc3e9812501ee3bda873c7ad003a1f3c4c14f2d8ea2061401387f90ff60c9c0818fd09627002c4a38af9086e2c4c7964fcd86ea0de41e982469e5b002c41a89ad128e2be421b87ad003a01fc040898308fa11447968375033a2ddc75389569e5b10dc00e83d507a625e44b2832910c2226c72e899a9e47002c4a38cbd12ae10bc3d987bb15f23c8c43a917d0d0625440b884030f0e194a791c00b085e00d4019844308a22ddc4d6819d07360de41e282469a8f1a8c22a88749a131a3c3644b0b9122217257fc4c109722bfa4d3c1ef0dd5268e5a884f5134314e4252499d8de226444c489991339267e30a85850c2526265a389b71311267674b8aeb050a0b44466499984ae3bfc399499781f2184c0d88124932b09dc14087350e6604ac09382f9035a439a00fc70b0446086400f8801050204ac093819301ea2c0200fc9950326049409580f5050222cc3fd894f003d265602b88cf12a622cc2d980f50af618524c8c2231313086458049858baa17d4112821b09720d8c1b3882d0682444438588b305ae233a36dc5d5106109ee19d8251906e26b210dc21f067e0d8a045c7ad103d017e36d852a80431a646f4401f8afe16ca007c1c9021d003640286ea801709444cf9141001a002c007808b0042007c1e2897f079a262c1e589791a12266406580250e7e09d43788989130a17545a885f5098212fc25c805f043e086c20e9115180e077c82d849301f222bc17b8aea843726244c288cb119a22b446080f5224d017e128899f004a2d1c1b3918906c5009620d822706cd007e007800d00162594128899f004a007c13d899d1322179c2ea916d00be25e431781e5131a260410d86111a8e1b3a10dc27b133a022c347821a9323002c007800d21f109ee007800d0016265c4a890f904a2267c2ee800f001a002c4b287430de200848a0808b1312261402f897913420894111821913220f244c58b511e4a09ec691873309ea268c61c827f0cca19844d288cd119645ec57588ad132a0c0c17e912306960faa4d1c251133e1d0c4c489850182426418e830305120484248427b84a2267c10c82231312261412b827b15d6235c8c880c91e46198446649a1801e002c006805f12f21afc4b280212282022c4d089a307922c2a4d0c251133e003c006800b12ca3db425c84c10e862d1c3ca86f11692017c4bc85dd228226244c28b511e4a2684399919b1e5a3bfc61c8aeb0cca23324d0c251133e3c942ee800f001a002c4b287430de22d444c4898504ae3a5c46b80c101ea252c13f83970c2a16cc4d289a70e5e421461989a09e4b03e47924f9b82b611240df4f2d81820324143828502323cb4792c69b188d017e128899f001e003400589650e861bc4010914100be022a4cbc251133e003c006800b12ca1d0c37880212282022c6848999132e017e1e783c7131625fc8788225231a3db45a4805e932f1754128899f0c6a1afc007800d001625943a186f1004245040458979231e0f244c58b51232e3f3439987cd1e4a03e407a8f9b226608645a38287050a1e5408c831b06523cb461c89a10cee265c412889d13493e6e8ce808a9e4b09444cf9141001e003400589650e860084045918f0792262c35f863512f23f348cd86f10e66465c2ea8b51188e46647cd81df1e4a46763ed821aa3370c8c11182849f3709444cf800f001a002c4b28743228226244c28125025203240608f2d09220a14181821921313cb6128899f13122614191831d05023cb47cd519981161a8c10d4fcda32e1754128899f001e003400589650e861bc45a8914104ae094c8998c471f9a07640de812904fa12427e6c25704a644cc2ea8251133e1d0c4c4898515d6426449480c1187217d48c88125098209ec0ef867d1f9a2d1a899c989130a44ca8cbc5d504a2267c007800d001625943a186f116a226244c286151a4603e407a82571d2e2bac25c84a51232465638491938ab214e28c8c251133e17542fa84b90e86) (ReplayFast.packedGroup 6 0x27fc42e809d01321bac3418a1f10c21ecc50784bf00f601e403e8b2116e63cea590c42f1bd227ea091c8650fae21ac2c48099013a1a0c3738a0f0ea21afc4d5808d080e2c8408a86270c3a27fc50186a3245212fc2ea88d7077e17d445f88fd007a048c3fa85129643283c3a88b210a9a26ac04689eb0782484c245848d064e0ca48d981df121223348b68a0309821c245d5871123ef1bd4114516d81320274373805d0c3247dc8b65231a44e1a0c50f865102aa1ecc7cc840724621f34435878d05560fe41f789faa463287c03d807d197a27ec1fc922f8fda1e32916c44b16bd48ae4d5808d0916123488a83211fc548a635086a31356023443587d7091a44547f15227a3ca287a912c0cb13d5488e3af8c42a44313c45cd521f83ee251a90ec42f182d486e1608946a4331d5c5a452179a261b3a5d5c3bb17c6032c5d5521585a2122a909c7950fe62194203848aa4230764246520f82f2100a906c8e7019d482e19e841506c136762138d9d06cd482606c8632a02f405c2da5207929a16d2902c07b00f201f4336866314161aa450351f18d061a148f852038cc62142900c1790ca9322e04e809b191547fe34c8a06a3fb026404b807923e53e3e19f8f8ea3f72bac21088cca3eb12bc38d51f382a6054405a811299c712bc5e8885098df1ecc50d4995813a025c6378c63132a32a44ff8ce31406175430884e70a621d9c8f2cc6b142532a64d5809d013602342788be90c2e403c41585e10bbe1f343e787d910e21cd450981b90f563a5c654882299c7338c3b384d91426327c827c7cf201d31be04e809700fa1cec3a591ed13fd318e3478a0b01321a0c04e86e6932b283c4ca8a0b0d1e283c4ca8a0b10d201f403c86bb0e7e1bc404c8097011a01ec41d91f513d647cc6318601017a039479d8c6f01e205441ce821b23f613d427884f7193e27fc2578ce30e1a08944f783cb23ca2ce44fb4c6f8e7e1bc404e809b0c2e21b464f87cd0f9e12bc6378a1298c71bc4827870d18c6282c3788869043e08944f791fb09e227fc6718775114d47ee4d5808d0c22185c39a900f0bc2177c18087d916fa22cc0dc88da932b265481251f5941e21a403c807d14161aec8f98601209e045439f86f11356023403d807900fa1c24386879505aa47d450391f7143630c48328cf10f423cbc5be87db00ae23344a98aeb03723e8c69691f98b6a1b3a8fbc05b00ba21943288ad7085e3e728fac6f1135602342ee917d072e33044188611060603e407a81fd213147ce03d807900fa280c2ea8611193e12bc21e85f10cb247c63278a06a3d70c0c84c4c63977e27ca4cac09d01321b9c5ec89f710761cfc8f58a1b1e5e21a44508c6313e61bc44d5809d01320234373868310e221b4221845508a61f3446888d711e626544ff84f11a5a1cd47ad90cb01e2093c5b289ee932b027404b807d132a47b629890a10a65265639f86f10df626ac04e8097011a01f402e8775101e27bc1df8f8523da47bc29584af15d21c3438484e30f42180446580bd01ca27ac4ca9082a3df13fc255878aa3db1cfc378821904a61c3469184af193d47ae378809d0132025c44e86e714261a0c3e78b93173621d427384f1193e11444ff84af0a621c340fc91ea98c71bc404e8099012e318c50d889d0dce284c34187cf173621d427384f1193e11444ff84af0a621c3410f91ea98c70d3c434809d013201e402d805900fa213457884410f2a1b9c34186bd10da21c43e68c630c9a1e2a8f5c6fb1356027404c808d113a1b9c509877b0d061f3c5c98b9b04ea21d46a384f708a647a603b91e7922a098a8f2cd2309e227fc5c987751425478e3da84d10f16167425651e1881e29a28efc42f07f91836417860c9e7b2ba479e51dd803203aa8edc2c10f21474e1bb8373034a474a8ecc37323af10ac2168068a3ab0ddc1b9871d0e3e06942b991d385da01a28e8d06f0e39473e45e897c962b1e0c1758b151a752c4615f8b10a39b0afc1fe83170f19472e17b902c8247122c247818f0246079a8e4c85110aa1e7420c88caa197403c30886170fb220ac2ef85e12195471e1e983d500893a7e2f18e9e8b07190482588710b0606d405181890606234446d8aeb11f622cc763815f238b0d244184afb8d1233042f884c1097e412c4388eef0d9206d41818afa9c47192c32081b5031a388a8e1c86110ba10cc3e251c195f210dc43051bf8c0a1c641bc51bd8b92186437251bb8f42309a8dcc9f70026004400a89aca36f21548dac6c3091946ce4378b811f460be457551b19516346453c51afa3060d1445951ad8dfe41e285fd0bf0ca146ae4f58013002a00444bc51a9867638a28d3c33b073e0e228d2c5af0cd634228d1c1a501d1468651d8a5313862952620c8911881467e1e081e5233b30ec2465199864e2c3271ec4af03ca04542f386bf107626ac04e8097011a01ec03c807d0c0a17f405e8633024a04ac28080f901ea38f450385dd0d0a18446948c4d1faa139c2b0865f098614b449f873b119226740204e3d83ca12bc30280bd024a03d441d81150d7e17f431985010bce26ac03c807d23321aec50f86510c9e1a3c05b854d189a3f544a38561098607dc71e5199895e07948cc4fd5892e3f528ccc605017a049407d8c5aa32f12bc2f38fe5092e07944d581250256183c07a8505189a15842618939127e))))) (q (q (q (ReplayFast.packedGroup 6 0x322450f85d518b9322608d90250baa27ac00f8a1b0bce26ac04e809b013202349188a130dd61a0c438886d0f9a0c0c41288270f2a1cec91c863119121dd43b389ef141e20c45bd870b1f0a31c4428921b164e184c10c903900ee03d446a523993d618943b2877313fe283c4c689eea46f110c66b52318236027404c8c6b18131a0c37541bf8d0631aa08dc9eb003e286c2f3807b00f2016403e811b0cc6281c0df8a17112a227c50f8a13246227dc23e915d13e63024203840f13f60ffc0bc80eb10820dd2604c4510752214c3ca8797141e30248438e6f13dd45761d4833b22b948c60df9229906a285a0dfc9eb0782007c50d811b0cea198c33b85d513d626ac04681bf13ee03ec30a899f2452108446588cf210220b427a91aea45303ec4cf8b27003e286c35f8853011a48a41688057119a259c91886a503b2113c246523193560234228922ba3661232914c9ab011a122c2268451089e487e45e91e592ce1a920dfc5d523ca20dc0df50d3884240020dfc9eb0baa287c90d90d30bce20ec50f89950c6214044f585d5003e286c90d88a1037e046c33a86771356027404d808d00f601e403e893b119a10844298c4105a21e8c16a848b141e114c3b388db10461f3490f874d13de421c79d922781960d9a90fc82d0baa26ac398873309ea080c26288b3014a17d290dc0f90d46184a0dfc5d5037e47965bd915b906e287a798c5891e6106fe4f5801f143645444f985d5106220ec08d86750cee023441b8a1f114206fc21088cd0b0621c435190d28b0726ac046845308aa2baa0dfc5e7107626543188c89003e286c4f5811b0cea19dc2ea89ab013a026c04688531882208c3e6886f1a8e114c46d8aeb119a1e8c50790870e3627bc257874d1fea1bdc2fa80c11165059611d83788237160c2ea89eb003e286c046811b1426225c50f85f3018203242f8885510a22dc42b182d71176233447d8165037e434e4d5808d1e5e2bac66dc45318c71f6c43741bf81f21a8c7d18455037d30264248c6318d5046e2ea89eb003e286c04685f30be22fb442a8851019212bc2b189f305ae1e543cb8057141e24fc390871b042a090439d89ef1812287c66d84f100761854288811b21a5336e39d84c5093a125c66d4c09912a285c1de83291c020a2c2628119092e18522c1c5d513d6007c50d808d0b06287c44b88951426285c64283c1141e17cc06080c90be245ac4288b711e4a158c16b879500ae22ec604893f11f613140af84990c91160e34c85d522b6283c4d5808d0b05456e00f80990c6a027403e807910d21af437386990baa179c8ad863111421d9c2f8916d8f5647d28adc89f23c92f462578bd08b0717cc2f8886d0972160a7b2c6631cd53b3e2a6921e99cb153490d4c098bae198c2f980cb13e617c48b58851095e12ec25882d70e361c84604873b042a09044f7803b050e0814101883098831e5400f885314352b5e210848a932f15f42c487f8803f026404e89971136285c448889d244e1a0c3738a1f142601ec03c805b00fa017434c8a072462283c3a8801f1406187432886190c9e153426f916d0c0a1e5442d87871f3a2b5c8ef847d07222de61b98123842a2d1a00fc9970132027444d8a171122227491386830dce01e403d807d143e1a645039231141e284c35086a30d7e26ac04685d5003e21940918407197a27ec2178f3b076a2de408a8627245627fc2298451097e41a457588db0bea23c4062810522b52de64cb889b142e01f403d8079113a22449138a1f0d32281c918801f10ca026404e86830dce283c5098123197a27ec2178f3b076a101c2f389ab011a27ac318905b01962eac2808b7906cd007e4cb8891113a489c03c807b00fa287c34c8a072462283c378801f132e226c50b8099013a224444e92270d061b9c5098a1f00f201ec03e8699140e48c4507879510b6310431389eb078214043a889ab011a1c24385821506e63d925bccce515fd007e4cb889b142e224444e92271426287c03c807b00fa1a645039231141e1e543a88b47132e226c50b8099013a224444e92270d061b9c35f8a13143e01e403d807d0d32281c9188a0f0f2a216c620862713d60f0428085d50ea221344d5808d042a2de42fa85f3098212e4380801f13de3b3c4fb83c51ecb3cec36d834115fe0d5c672cce5180d3b3e4d58451222a2cb433e91af12b12de605e80cb16f1310650b923513fd2de61bc89f2964315343274997813a026481286eb0d0621749148a17132e0e741e089eb0c4e18744ff8a030f2a026404b8c4701e2052405e8e031d9d265e73f809d01321bac6208861143e1a0c4cb8b2113e5265e9148a17141e027404c86eb188201f403c86bd10c2101c31a8a1f10ba1e5434190250d7e48dc501861d0c3227ac4ff875720f6416c7f38795109a26ac046821f044e1eb445788b3142625145bc853b1eca0d84417886d132e1f5c5754f6592b2280c04680bd018e1814467867b095e3d9291bd229142e175404e80990dd61a0c812861310c2101c42e879519ca48d63788bea99cb17544d5808d13fe189c4f580f501962fb42fa8367043612e457f8225115e064c46080410255310603c807b00fa310450385dd013a02643758683204a48d43138ce4a46b01e403d807d1882281c2ee809d01321bac919c68318b948a641990250c36280c31489eb0c4a) (ReplayFast.packedGroup 6 0x25c03d805b0f2a2194217878d0f1627ec161843d233e005c107852d088a34843bd83c513ed339e00f8a0b10761bec39e87ef0de2026c04b807b00b627fc3bc8beb169216c425f8795042a3b5c3c6886513de10bc69782a29827280c00f8a0b0de226ac04680cb04363c744ff8beb097e339c3cc879b18253c7600f8a0b140647c4280926518e23c72932c5011406007c505883b0df61fbc04e80970f2a1e2c21e852d0ef609d478e51f194061754273801f141601ec03c807d09fe184425591f09aff35fc2f8526386760e32930c42110a5497e37a81f90e15496e3ed886f05fe492a6d7c33b1b5d496600c80e88237318441a811aa18719b4428411b803e282c50b8869249a1f343e78a1302361f6c3ec8c6106fa26ac046868f132a496492d86cf2186045431985010b6a252c92e88d6a187007c505868f142e31841be924d0fb21f6c3e78a1310d21f3408d899524b2496c36790c324bb11545be50c39356023446d88bd11e2254c8618f5aa4b71cfc00f8a0b135602340f181e503ba236c46b88f111963d6c39784f113fe1dd44f783bf2335496600f8a0b135602347d081e503ba27ac46d88f11eb613c44ff862114061754716525785a20b5c24952558aca157c3685253859e0caa928c3c706e5493e460803ea49b007c6188a0aa4971bc439952498f36232a812c6f10e862cf2811c7ad10c9376604d8097055208341534c6193ee007c5e18a0a80b301e402c8c61002e0b040bd4c6180f6016c4a381790585160e3448bc08237007c04e809b104e208c3d688a280bb22645dd401f803e286c08d8a03204a160c4ff805d142e225444f8b55143e284c8328a0e80bb046c501858313fe186402e8995143d017604c809d0236280c2c189ff0c321b9c341807b00f201f43548a070bba318402e4b358f2a2cd202ed025112e026404e811b1406160c4ff86190dce1aa443f801f012e01f402e852b1bb21364811524583261232620c0bd06c203944f945838b0627ec08d8a03013a02646208a1f248a285c30d88350dce27dc3418de2a48b491400f8a1b0b0627ec6208a1f0896103c08d8a030d7e02344ca861d091a214c4f581df16e245f4245856505a23d8a620c58313f6409408d8a03013a026444a883710f6285c4fb86e7248a11141a1861d165a27aa2c1d0250236280c6208583143e225c44a8a13142e1d74924861d13d620dc4fb80fb1b3149262c18a1f204a027404c887b0dcd491608d8a030132025c1ce83c1076a27ac4f9861d1901160e04c809d0236280c2c18a170c361b9c3418c4110d9339620f833b06c1160e8128869003e20ec45087ef1436310408d8a030d7e26ac046807b00f201f44ca861d0daa27ac1e0886d10de351c35086990886114c2c188d7140e24a4490864f165e491467288550aca19e40289083032e064c923cbdb0655491681286d5165e193c00f8a1b10de110c4298ce5880e33941fe4c41a48a1f34812889f142e225c50f89950daa01ec03c807d226a281c3278b2f0a9a31044a351358bba1a645f44c4189e2409444f8a170e96007c50d811b0d7e023403e805d05822d043c6854f0f2a31043d5863510a2108c2108a0f226a3d8a922ca13248a287c8128895142e1d7408d8a031356027404c808d106e21ec4fb86e70fa213c41d5861d13d603ec7038c0120ba20ac41785e10e6a32e40de8aeea48b1f3c5094dc989a63722919c2c3245d40969228a13003e286c04e80990dd648cc3548a1f0236280c31a90250c3227fc34186bf0136023443687cd104a209c3ca873b10a2214c21184211ec615742b08ff2a48b027404c86eb24661aa40df8a1ea467046c501902500f201ec03e8a070bba027404c86eb0d7a1874919524190e231760dc86128237007c50d811b2482189c4ff85d5247a12ec62e523d884647f633b885498bb175462e8a1f247a47f44d5808d16f6336c46b51fd8236490431389ff18ba287c8fe8a17247a007c50d81150d7e023445f88fd1296232c0f3842124860efc01e874b09e2214c288879f1dd5490e210885305a2124a25dc675097617c2920cc5d143e47f44ca8a16a3fb317450f811b0bce027404c86290dce1a0c92083d5106a47f291ecc5d143e115491e8870a48348fc1e78cdea47f026404b805902a6054405a80eea47b31743518a1ea4630eac1c75205935602348ccc321233147963cf83270ff5317662e801f1436046c44a8a17112e284c04c9231013a4814373862713fe1d7433185d510d21afc4d584f117d218540dd923d0e6248fc37c86f70bea142c050857d0012479291fc4f10eba175430a86750cee26ac04684b1106e27dc0808d55115a434c465523d9356023479887d3243d48c661f85d5023612bc9188c9f8132025c64f8c390c2a02f4078814aa463317444a8a17112e284c3a2811b003e286c4d58099012e023431389ff09e212ec25886110c2a17cc07881bb014202f40a4923116a21cd474b8aef13de0f2c4fb52319356023437c885521a622b488888ca98bb046c00f8a1b0132025c81286290c4e17544ff923118ba17c425784bf141e17cc05e84f10c2a03c40a4923924771e5442852398e361c8414c878098bb046c812862713fe1f7c62e5231803e286c04e8099240a1baa62ec09b013a20943ca8d1d18131eac507411b8236027404c8c0918b9322687984c498bb)) (q (ReplayFast.packedGroup 6 0x22fc01f82889883046c50f89471916223c5098329109a321c046844d04aa122c88d919b125f24bc2144ba998822ea45014b8d971a14aa6b8ca17003e282c4a3811b143e322c4478a13190e304c04684bf0b62144c6b88ff100792ea619d811b143e251c6458a17190e0e7475e801f14160df41a783db04ea223c5098c13011a3bec78e87990f362334460803d1a722ea44ff4d39803e42b45054c418236287c4a38c8b06fa0d3c1ed827506760e7450b8c87111e284c60989eb003e282c4d5808d1d9e101c7918c410c0218844ff8fa90b62446478c87070a16144c2768d3900793b3e64588650f2a3b3c78ccc87182627ac0a08e030c093b3e64588650f2a321c2fe8e03895e4592645c947003e322c3f788a899173c645098a1b233e251c60989eb1916380c6ed87a10f46201c40786fb003e282c76792690cda43dc50190d91e7949a64a38c8b0f461e847018ddb1d9e201c407878d0df6016c42a8b71080e27ec160824706f13b3e60989eb003e282c4d5808d00f601e403e80bd01ca035c501866d247a17cc13f88cb1d463b3c503519f982627ac78c89471436284c7018ddb100e203c64386fb0eea0f444ff8f3d0de243dc42a84072166280c5a484bf042a17e405e837aa1ef007c505866d1406425607286049e33286c03d807900fa3cec5098e031916285c1da841f212a08944f7877513fe1c1c64387a10f46304c00f8a0b011a21546c988d3119a249c4609265007a3c6284ac7a10f46304c00f8a0b011a36741af836710aa22ec1a0866d11d20342729c2c10f19380e645811b143e027404d87950fbe208a645c853190e107c72989f2990f1cfc50b4947942e251c39d8751190d251e4a38a1b1c06322c729c01f1416304c4f58b47042a214c42884070cda280c71ec0e506f1380e50d8c8b00f601e403e8c1b95e23cea4a3ca17183627fc03e807b00f2251c79d8e3d13de21744308795080e380a71ec07d00f601e44a38f3b182627ac71e83cb13ee0cec7299095140643663108600a12b01f403d80791e760ed48cf8a13067626ac0468ebd212a219c2038f2306c2089c10f8f1d0f321bfc4658ea31061425619d8ebd0f2a3bec78ec9ab011a031478e8d7f098212e457f8f230e16106c86c4f1d818a007c50589ab011a19ac2f787110e12089c10f86f316013bee75e801f141626ac046821b004a0d8c77d866b21ee232a729c07d00f601e479d83b5017a425271ec07d00f601e44a38f3b076a394c71e80bd00fa01ec03c8f3b13ee0cec84a4e5380fa01ec03c801f1416304c4f58099012e358c0a980f10c42280c62391770d06281c71e81130172194271ec11b22b5251e8cf8a130236287c4308407085e27ec71e89ef128e0eac62d49478132304c4f58e5314060f444fd801f1416026c04b807b00f2016c03e8f1d017a035c1b7829f049e34bc92587cd0f2630e432c8a070a9a251c1338d1b13ed3c7604c8c1313d60f4408d8a1f1ac603c441b89f7185f11146174e5387a218840728daa9c7b046c50f89db18b5306e00f8a0b233e284c2d8885d0f2a306c67d89ee9c070ed4112907a98371bec50b8861080e467c42e87950a02304c4f5809b012e01ec03c807d1c06280c60d8f3b076a1de43788b470e12085425782a9079627dc19d8c410c09306e7018a0310ba1e5460989eb07a2048c60d4e0390ba1e5491a4d71897e304c4d58beb1d96380c37a86f3007a03146b84c87990e284a645c11b143e1e5c6458a12988b1e5c6384c13988a046c50f8f1d0de2304c5098e531126285c39f801f14161c341e08e3c9ca7046c50f8c8b1ca6321a78ec2151826045408d8a1f003e282c4d5808d03ca20dc41989f7075203ec0928bff017a3c744f9837706f20f7c2038275091a124c93282f7089e2484933c8d7232f13dc84d4f1d803e282c08d8a1f1066285c39f883713ee0ea462286f1232e304c509811b143e3c7450d8c8b1126285c00f8a0b07821e843d181e5011a089420f8d9323e14996246849305ee0caa8f8c48d0926233417b892306553c76609919f142531166098a130236287c6228f1ca33f046c6228a1e9e3b3c7450d4c878236321c50f4f1d9406007c505866d1826023478e87a30f4248f4466894d21f6464625f8c3e9e3b007c8618a0a9827339c50b8c1314361cf437887970e1232141e0801f141619b471e8a029827304c50b8ce782363382609c3c1003e282c08d8a1f0e7a1bc46098ce703ca46443988f1d0f2a2194203842f091a27ec2228c5a9e3b1bc45a38f1d0e114646609801f14161cf437881e52322465e71e87089e3b007c8cb8a0a99cf007c505807b00f201f479d8ce71e3a07948c84f1d98261cf43788709003e38f45054ce79826179c00f8a0b0e7a1bc44d5808d24961cc476a8ce718e22d1c38487f90ff6497c11384970b6216a417a84c3127224fc46f88ad11ae015c13180fd180d339e00f8a0b0e7a1bc4398924b135602343ca8865080e416c4c981e5242e211c6dc81bd2131304e00f8a0b0e7a304c3e68ed50de21cc49258a03011a339c3ca879b10ca101c0f29217108e467c24990670fee19bc3684ce78e7a007c378873109ce280c41d8115013a025c5f5870924ca27fa609ca03003e20ec39e86f1022a027404b91f1182627cc6738f1d0e124996257862f0a553c7641d86fb0fde045400f8a0b013a) (q (ReplayFast.packedGroup 6 0x21cc4fb811b141e01644ff876f0ece27bc5098c6f10ca101c21789db13f5251e4df879500b227fc08d8a0f0e36330c26c8a0290e7338408d8a0f00b227fc26c8947143631bc08d8a0f00b227fc38d876710e5251e08d8a0f00b227fc26c89bf128e1e5439d871a99c320d400f8a0b013a026c6708a1b137e1e5441b8a1f114630c43e687cf104a284a670c11b141e01644ff8ce10ece31bc439ca13003e282c41b8a1f10ca1a3c3e7842f10e627ea670c835142e280c00f8a0b00b227fc04e8099012e175441b8a1f132a1a3c718862f0c2203c41e384e70a5a40cc0a44cc38236283c00f8a0b137e19b43ca91f5187d32a620f8c7f873e31fa02cc059142e3c746048cc31126287c04d809d0236283c3b288230f9a493262dc65d16e10166654883b003e282c78e8c09013a026c02c8a1f114633fc41240598e963f042788c5b00b21cd262dc11b141e3c7404d8c09013a3f04411876913de096462d40599e3a3024670801f141601ec03c807d10562fa4341868500b13f063ef8f1c99533c746048ca91866287a02cca070c9e194425480590f1932a67e08ca8a09f11446064ff198760d7a7e0c11b141e3c74662874b142d3c765098747003e282c2d88ce11e3312bc7f94c0583ba3012661c11b141e027404d8cc29dff046c5078efb98de1c72767c6890cba1b22705c35f06ce37661a080d09b0b02fc1b14d7180760ef41454d6d938e0ff2670cce11a73046c5078c6f0e35338608d8a0f0e7634e450b876514263384278801f14161a3c8274d398236283c69c872118df046c6378a0e9a731cec69c811b141e20ec2808781048208546548a1f18b601f403d80791e763c8c2038d6d083e286a6b6c11b1f32283a69cc4f10e76046c50787ef0ed230244f78d3913ee0eb46548721042a09644d587350e6e20ac41686f91e623bfc3ee90b512ed34e639d915b1953007c505811b141e1a3c6544cfd877e27ba673c82d18a9327e00b80e896672ccc3024c0982363022637c795137e31ba625c4af0bce046c507801f141626ac02d8d09234a1a3c2d88fd5098a1ecc49c8721189622b40fb824498c326fc50d807d00f601e479d8bed13d6327c5098c3f095e31844df8a1b0236283c4f7875f06521fec3d987cd023636fc5074cdf938e1e3264fc01f187e12bc2ea85e71076046c50787bd0e361d9c3168c9e98c330fc257807d00f601e479d8bed13d6179c41d811b141e1ecc625c11b141e007c38d87210ede0a64316923e937f007c50589bf2186280a620c0cb07460d824dfc11b141e310450b89bf00f61db404d80971896287c63082a71bb220d41394c4b9882312a630c3cd18c132c63498ba0988301f403d8079183626fc08d8a0f04823104645c0e5190f0f441bb4c418236283c00f8a0b137e090462089eb0c0202f4429840706e60e741e28c9713ed310600f811b141e20ec62084d90c65310600f811b141e26fc120883b0e3e1dbc3194ba98d0a19024dfc9ef175226fa609c451234d2ea608d8a0f0e9a1d3c50b8b5513fd26fe4f7801f141626ac0468255142e251c4fb8259075a26fc39a885310a220b437c89f30ce219cc85a88ce937f251c4fb83ad04b226fa4f9c2d3059e0a124dfc4e70236283c00f8a0b1356027404b808d0c1a13c44ff84d90a5618844f58b2701f61a441c6838f105a0d141a391eb0e65251e00f8a0b0236283c41b8a1f0d1e32a461889ff0f9e13647e08a1284ab007c5058833143e20d43478cde8237339c08d8a1f18b6095464586fb00b626fc5d48443088a27ec4a389f3085e477c1b98bf9841e091a4a3c11b143e251c645888f142626fc4f78329142e0eac643822521c52ea64df89ef142e0eac12a8c1313d6026404b807b00f201f45d48f3b067608941c58cb106c52ea608d8a1f128e322c50b83ab190e223c50989bf13de0ca424584070922007c5058255182627ac1ba8865017a03943ca8a0319f61b1c61c49bf9916285c1d5825517f227ec4df824f17520e248d38cfd13e60854217837297532fe44fd8255191631044f9842f17520dca620c11b143e251c645844f089a26fc1278a1707560954643888f1426304c4f5801f141626ac04c8097011a0cec1c680f1029202f40128361080e107423f8e0b1b0926fe5fc89fb04aa285c37d809b012e01ec03c807d053e085467e8c4108862ea479d89bf1ada3c8a5d4c215190e2ea46454cfd9916321c416833b0e1648744f94c41812e026c12a829f042a2fe44fd8c8b142e0eac6438c1313d602641c580f1029202f41b189f3175310bc5d44bf99916285c1d58255190e304c4f5809b0132025c222834307120e2c12780f1053e052410a8bf113e60dbc5d4c8650f2a2d1a12aca17190e046c50f89471916223c5098c1313d6007c505809b0132025c03d807900fa0e745d489fb188227dc1a1844507120e2c12780f104aa27bc1e88f3b17e210245f9821506c2078c15180bd02962fe469c8d7113fd2fe64a3811b143e322c4478c1313d61bec50186210ef109564fb839d003e282c4d5808d13b60ca412a8407081610345fc88651c1633f2620cc1313d601ec03c807d078e0f2c79d89df13dd2ea608d8a1f18b60f8c1ce8c870236287c4a38c8b111e284c60989eb003e282c4d5808d175227cc1e8842f13de2194194879510021fec616857f0b5e2fe462088d704b2) (ReplayFast.packedGroup 6 0x37d2706c01f1c1937ce00f8df28027007c0094011803e004200ac01f00292e8e00f8ba29a77007c69d4da1803e36823e2c01f0f892d1600f8b44808b007c0224047803e011a034c01f00d12c5e00f8b1695f3007c57c4b19803e2c62951c5d90bb62bba950c73f044e2d1c16b835ea53f1bc439f8708a53b1eb43c7529b834642ca94cc2e904954a5e1d9905a9ebf007c00a8f5e9a1b007c35886b31a19474600f824123a14a562288acea52749bc416838ca52309645384b5787562d5a8ebc01f23ad4a3e47288fea02f1b247369016a51b11145ab528b803e2be43c64803803e01a42a1864e801b200c0064f61803e00547b04da383a6368a944c2250e194a1e30086050c32137a942ca03119d4a0e2288874a503007c0088015162549fe3c8878b06220b0a7fbc3271fed49f600f8013002200544ab527b910a1e2a93cc44524ef0eac65c5275820a033c47288eea4e70c3c1615271803e470442e526f84b21d3c39a526d8b2a12ac2a7526b803e151c034926982d61942926c2351bed2bee66086590bae1f3c57d4d35839234d291fc6e9102a1b9a914c3fb0f2148960d081eea40b0c5c187878ca3eb074c8f14d018eae34028f5c1951199478e0e58650a35f05c4201519f85721e328cdc3e70c89286e3ba8a1aa2b715a42b8878aa2a31f4c4fd513984b2097c114511988424436193848aa1ef16b425e850aa15b232c46788d7121626cc8864b57881e0d0c5b891092006385c1f683eb0aca0634465884704022d5a84cc5290a5a422e021862ea0c7192432081b72271415606e80baa02b093c9254ffb8f2a168c40f4fc1803e0a6c0224f938b1a3de27c2c10700fd3cb68328a609e3b0b6c19a40af815e057a77fc1dd1fa13bee17483fc840f081c1564ef7803e15342a3817102f201a458a80809dbb13c43a08b989d4b29541a18a529d2f1a143644e65873e3072700ca87150a311451f4df1950a089451f4dd19ba228f26e2c39f076228f269cca870f2e2a1269ac0b902f534be1d484451eed33f63a98ccd897e333267bc01f00224152662c6f1198933863788cf6998b1cc43a1873d1495330e6bd8aa10cc62ab2581c5d9043e2c0a637c58d0ad2173a634c43d0c9d318606583b31e29312e0f881f30342010c0a74c09834a11025c7c01f0026005400889a496ab14bc298856f09c5287e10a8b7e9437010c1534a17862a01ee00f807a94271d0c6e2441184ea1042458c8691161283e00f819d00d1282e04a8d34940720b48d7441190d210424ffc74d167927ee017909891630d3c45849f790d23e4a4f7c02d1d2d27ae29e91e2936f0f048a849ab87c637924cac3b322a1251e1d88e648eab1d5480a490f8e8626da439c59f1be10f6e3b18e00861b1d0c7c24255812a3bda104c02f20c5046e419908a813b0b2c104409b861a34ba04cc20f1e59025e297858f0a65003e05c800e811b036405d407d803e2e3a03dc0131db9016e336885480b32aa47188ad4803f095402c89ff0236283c00f873b0ed61dbc3b38a1713de387c509832918de016c4fb8259050a085439084af09b214841ed405b80b6456a03cc2450e41016e08d8a0f00b227fc00f876b142e1d9c3b7807d00f621a43f68994803f01f403d807904aa3cec046801f076a48a200fc01f142e20d4046401f93f6007c505807d00f601e412a8f3b1076280c046837d128e286c02c8099012e016c77f8873105e0cf41a0809b14262d541b380bd019627ac04e8149079627bc122875f06520a2c1428493091600fc42381dd135622fc2f8890f1896119204ec01f141603c4718915a8137251c50d801f1416027404d8c091052208c44787cd1862287a439ceff128e286c08d8a0f18c2284c60488730e35318603e807b00f2095479d8a0306be2d563f789471436101c00f883b011a20dc599c8a710c1280e08d8cc3141d26ae0fb85eb00fa01ec03c82551e7603141be801f141626ac0ee86c30c223fec47784f5115d02364a38a1b00fa01ec03c82551e76046c50789f7073e0cec0468efb10e701f403d807904aa3cec08d8a0f042a1c647f8408d80fa01ec03c82551e7627dc1cf8b55142e007c505805913fe21cc5018fa90baa0cec75e811b141e26ac04e8097011a1c7c38d852d042a1e5460484e706be31845098611083619ac757868d0d864814575844d092121ce03e807b00f2095479d89f7073e0cec02c89ff0236283c26c8b330e3d0f6e03e807b00f2095479d89f7073e280c4f783db10e648fc9124b5593ee046c5078cc30236283c4a38a1b00fa01ec03c82551e7601644ff8b5514060cec1cf8cc518d227aa662c11b141e01644ff8b5504aa18ac91f83d713de046c5078cc514260ca403e807b00f2095479d839f0e92438a4fdca0318de27ea661c2151df527ee02c89ff02362e7c50749958236283c02c89ff04aa26542908c6f1b7d276e26c860490e701f403d807904aa3cec00f8a0b135602342fa85f9105e19ac3378ea506c509564398255142e33f4439839d00b227fc08d8a0f0136025c120876f055126fe221886e90e721cc4fb801f1416046c507805913fe276c50d89bf0f2a251c39d876f0ece27bc509832904b20a1410a8721095e13648b78a0293b721cc4fb811b141e330c69c8efb0236283c00f8a0b04821c644f78865080e10bc4fd8bcb13b6287c6198a129987)))) (q (q (ReplayFast.packedGroup 6 0x2a12985c317261d48a65458a791386293a444cc3f15450fde221930b27c2222438b92052452134c8fa93e707ee4f2c04193e2a7d340a430043f7a7ce481459792e30ca2020c15c83f70f1a0bbc40587eca7cf221c9f35229911248149f0930b088648a49f481d327964fb426693cea7db4fa40e9920524524c2c22193c70f16167c00a93e2a7d348a444493e12616110c5908b2f0c9e260c9e3876727cb2d7c00e5229910e4f84237846b1112481438b930b088612bc5908b2f0c9e26bc04189ad0a8e4f1c7ed876f1ebe25942ea83ab165217d413d80bd1e7643e68eb8378911322249f291f527c24fa490293cb2616110c87c84cb279d43e67b592290ca922269f291f527c24fa490293cb261612bc44088890d621aa4574878b275e3dac290885d12d61bc45c7896b088643e29f5d367159d4fa69f0930b16422cbc97182b927d21e3491b8982a7d34f849f3d2e3057222143c653e5a7c24c2c221843d271a480432793e50f1622242cf8015279d4f9618b8ae901014f868fa920527c211ea9f1c011279d4f868fa930b110e481432893dd02f6018c939878d110a11ea9efc011002a26bc354916f20d94f766db8010a7a34f1c9e884dca7b72c844d780830baa12bc3278651278e05ec290851d03361b9c9ad906ca1f3005483680110e761c343848797003a20943ba831b12ca089479d8bbf21f14f6632786511ed64e9c9ebc5210c014f566f48ad2a7a72a34533833d06c14e965628ad3274a2b429e8c06724fd4f3e4c193cd8d0621c29e5c0110b2e48029e4d35d15a904ce099829ea71f2a3453d8343271d4e465448ad3272229329e3c56b095213729e2c7cf150d4f0e5458ad5149e104453253c19512298c19e83eca77f4ddc5938a269f230cf47c853bd914620943bc4df19be229529ddc653274e18029dcc4f117314ede36986d510494ed605c810ea7674ebc412884911454ec61e88374a75f14742b785caa75b004400e53ab876a0e7c53b53a9875629b29d3c0b727094e968328acaa74714742b784e4a7430194033843ea73f107c52f539d846e0bba9cdc31327330aec109539788da11bc009530ba616481400981d3240a478c009539590e221bc3e79362a7272a2453f911f144d4e462088a62a71f29445698a67077229445948a7aa71b074c0e58652a617152c3c5930b0c9d4e269c4938b85062a2a9c4c283270f2a345429065150d4e160ce817aa043165c81053838466084a9c0cc2b15392ec619e8bb0a6ff084c41b8270a6fb0dcc1bc83c7244903be0a78151034203ba9bdca8714c22aec7888a32a6f317545525291a522291a9bbc5d514fd4d4e9a98aa2a6eb2b54555935b15814a265338a5125122b229b9c335114620929b8c3d325a94dbe1e98372a6db2b1c527908f14c94dae56a93698d1e2afa9b3ca5115924d966228a66a6c72b3c3478abaa6c313c454b535f84e2084a9aecac122de2aaa9adc66d0be14d663478abca6af229c42e53558d1e2ae29a9c66d15714d461b9837907a203aa9a7c56b23b54d3619d8b28a69710cc03453498aba3d8a9a3c171034a100a9a2cc01019d4d0e5778388a68311f41ff46b98d7225aa99fc0690a8e37ca99ec78d0f5e36848d7d1d7235d4cee189847ca673072405c8112a66f093c99ac73f24954c36009930ca6671e5c3854b0396922c7c2fc8b030be14cc66b58604a65f209440f830505b61da419a4f3d9be6368479e532d8ed24742995c34b106144ae0f181e5225524d6460803c88cb24d42324eff9dfe1242726c1571c994ca61df8e6ea64f10f42965325911e4b4a991c05712e21ea2990c8f502bd4c7e4939264a63b079420f8af324c94c6e134839aa6331b542fe53178a9a1e2a98ac41f09194c4e1e5804902954c460f28ac0a61f0c2441252d190ba4b44431530d802200544c1530b8b3e074c18b80129e53077c7945309904e207c1738334a60f242c4675305880e2d72981c54d24fd4c060d181eea5ff197462652fd881a3f4297dceed07d9460628791810a254be6203837aa5ef0a9c15282e3066d4bd603484db0bf94bce30e8600a5e308ec1bb52ef8486474c390526b8d5649aa976c7e30662208a813d117204d4bae0708374a5d310bc5d3837501c21f1263bc68f0cda215463b8b7ca5cf198c32452e59036203c17752e38ca2193c0b88f958a8e01a25eec41f17ba12345788be505a246cc0c98f94a5c310c46cf52df878a474a96ec3c10756289296dc1eb08e6042c0ea52d9846a1c7a96bc56b0f2139761948e5ca5ab08cc1b952d390c22174968c7c321254b3e3ea869d10d94b3641683ea96af11145ab52cb857a004a964c2670f014b1e40c86e8a58b100c0e5817ca587240c0f352c190ca4afe21992bd886201a295dc86110ba10cc5b54b878ede2e1a6fccb6b1bf14ae644791c2a56f0dcc63acc7506f14ad644e91c2a5670b0410952b189e21a64548521585ae48521c3c2d3070d4abe15a83fca55b2be443252ab873a0ddc70d52a98fc21f8c00852a78f161e4418887e11ec14a9606c90d8962b1cfc3a68a48803f007c58a51c7803e471a8e9c01f23a5476600f91d8a383007c8e051c3803e470a8eac01f23a9002e00f800aa153007c8545093803e424a5b5c01f16d542de00f90b6a0df007c8375077803e41da23cc01f08f1342e00f8d0a9bf7007c6fd4df5803e) (ReplayFast.packedGroup 6 0x14529adc01320da2e3c9ad89aea557145438b84af15ee52aca56876f09ae20dc64693db0d06220c326943327be0044a3a92ab00d14f6e57b94ad09ae19449ed887928661e34a5c8069297751d4a1054b980c605bc04082c2a96f390c50452ab9ef64aaca5aca89296729349fbc9c314ed4aae9558add295e52c433693f6a9632aec5418a09251a29c2955c1a501764aac0788c47295f28045528a6d251a29fa9edcaf707ee222c3f5801100264f6c5c74c8d991a193aa56d3c727a2526c00954ab8ece1f7ca1993d0a7bf1ac49ef89a4a9531c34384879b294b4c1c1145443888a29d2a1cc44514d942262fa81970be13c761948a4898d30d0c53b45158a2a3c746348fa51ed6148428e885d2872229c35590890ca150e628a8c691f4a10f47b585210c0221742a386b310f250e2a1fc10113f531a628a8f1d288631a4a1f886510ba4f6420386d50d061a9c30080bd288a06942a38f6b00d2424c29282e505d20b7c3bd94a52515529e22593c4a94b1f3450b829f073a21b49e9543f89c610f403280670caa50fc0bd53bfa77e26aca51caab14f6430451c53bfa77e29a2a21c5151e3a510c42e93d910f6229a90bc1e5242d52861e2931aa92b0f7c4f3544182f64b2c2cf86528a2b1454a2086ab284e1944290851d2111510678e851518d21ceca2086830d4e1de42909494a93f2a8ca31d4631551525635c84af293610f435c8601292a512aa4ec39b1071512ea4d854728661e34159944aa9371e2c1888790a883193c9ec843c99332a1457a8a7298d31aa4a13864f0ca2148428e843d0dce07049ec45159e3a12bc39d87790a4231a428a94412936021c04287ed293a3774a4186830c02037c64c549d89aa1a0c2578ee700d2520c30080e7193332646f48a551a722bc2a4dcf1d18d214546f08db50d7552663e78a751bc62a1a35cc0110d7152563e6886d19332b243788c988d732e3c00986b92619523e1599497010148ce0099232a8df1e3c04482c28a2b3c74257873b28de3c743bc85210a2a1474a0b8c690d66510426a84af0c02523ca4a8068a92f09941095495895e51d4a44549394e6297ca48c3a506c152260089488a91f0374a44948d8fd6522ea198080a9132e3c009896b290f0074a42c797253d5106271843d00ca019ca205453955229945b98a3698d33c74a29877918d213542909478a9072b3455f8ad529031f3c618547f8462084aa3eca8b197a2b52a3dc0850fda5162a3cc64f0a9618049ec943928ef02143f654758fd651ce159878ca8e305d403f546f958a2b449f68acaa8a71944327946f1e3a1de42908c6909aa1cec30093d92872283c05b87cd0f1201fc11888370426093c14882ef080e514ca389335158d51c64298d39266a28345398b57158551be78e877aa8db3b9c034546b847a0dcaa34c8a10dd607040f7546794e6419453a546586ea0a641bc5463a0ca2a92a30c6ab0d4e004a78ecf1d283a1dd4032856b284e19547d28de725521e2aa24c343088a0fa278ec77f0a423c745dd8865100e512426a86012126069421c82df25154e3e141938f28bf1144534545d951a2b54533945b882a0fc2a19d2cb0f194ece0e880ba9e3b3c74a19941d0eea0194033856b09c2509c32a94451f4a379c00b92a90f1e0b0c300808906624edc9d954379f4a151c04294590ca2074435580bb286e4dcaa2cc16b02ea515ea1b8068a8ab40948dc544f84b24cd2a24c43d0f1550ce78e877f0a421ceca2184d50c025114a2794330f9a1e2440394550d061aaca2b80df28923772a2bc28310da2a32a24c0e7289201a2a2ac4d50e761944a158a0f016e01fca248283150630c45465449846e084c127944928a7492c5625449849e51249258a84a89332f499b8ac8a86712bca1c86830d5651241419432a89f1dfc2908f1d28861804a22854b09aa4f64341944f0fc651469868de924f9513e3c694492596512c159944da87a2e3aa25c06905860374040544981ce037c0348ee71306511e6f48956a88b193ca178654a887138c21e806500ce193ca20c6551bce50fe00b927ea87b00447b0927d1ebe3cec4b5943b881e3b32a19ca85147e37c47b64f1da8661dd428e85210fbe1e2c3c68547087a1804a1c887b104a0c1478e54398ca24f6450780b7286f3b9c03f5435a74e0de2a19c7df1ed61e2aa18cbe915353a9645690049a1f343c752542f839a4e9aa16c77f078a0e04147839aa2bf2a2c22d8a7899bb054c66e915f029d50ae290851d0dc94eee32986e703824eeaa14c44b1509509e7b5864ea84b112c5455423844a2992a10c01102f53dee5458ad1149e29e41d684451ef5507e3b2877109bd4fbe2548791240a2ba41fd865703a64fba64ccac9159e326456a541d8ed21dd426f541b8f221e342a587cd10de4c32a0ccdaf146d505e35887e91b61505615c94138fbe1e32a08d2050572503e3c687910a961fb2a06cc3f135d502e1fd8656a8130a0c6baca69147e29546ba8a26a80f2f9453153f796e24fdaa02c3ad1651500e1418a8ca8032aac5338be714714ffe2ea8aa8a7bf02049ef53fd94fe2aac4588a58a7f703ec51353f99fe62a4a9fbca7f26ee17c29fac21301014fce5218e5d14554fc61e38376a7df167c00a538f85064e3c5be8a82a7c3073c9f053ed8de232629f0c1cb017601fa7bdca8b14f23dec527530f96e2)) (q (ReplayFast.packedGroup 6 0x5442785ca8d1e162942a88c54b0b9a210c41e88450c022efc1b980e7027210fc83a865105be37843c65441825a1dac3b294412a1f20cc0964e019c022952a86c7972211542e5249509938629caa83ca47138629c2a82cacd0cda2aeaa81c37906e60f540755501949a270c41b8a76a9ff290c4e18a6ca9fb2a245b88ad0a9f72a2c56a8e4f157d53e65458ad5245a2b32a7bc8371ef553c642a840f17ca29526d6c40f083e2952587cc3f1551145603f94ba826721e43c6412d8a2a04cc096885d10ca2c3c257873b1b5a1da4a2084db29e22a2456994f5a45a2b2aa78c85d10ca229ca658b25212609d420394f129ea479e4e089f914fa2a1c93e87cf09e20bc480786a10d462ee46a0873700ee1bdc37c8b3923cd53d642e8865114e532c5928de90d0619440cf942100d20acc94594f38f9a32f2a78ca8d159e2a74533920b09e20cf41b080bd0c02143c285861d1472048408c84930fea35026d6c85d10ca2c3c38b84af0e761e04403889d1bb61e342b5854b278e0b7c8498dfb033e1944826828314fa28fc54686830d7606a45f490111fce13c441585e10fb227bc39a4b0f880e213425786350a42147426c876f09ae1d9c84988a727221afc9fe8dad29c21f3ca708e1f197a28fc9bb8a55187e2dcc84483291a8e4214249911703ce2c3c33e4dad9c3e4ff450e8a8d159e2944a258a671cf617d468183290892111c0628217092627ec0eb8dad0c2153be2258a7ca9db18745df54eb8326124aa74c07b19ee0e6aa66d4cd15a5539e05e8378a99b28745468acf299a2b52a72d2250dd1538654388b114c102e605c80329c8b391454654df95162a0c3368a7ea9a70744a6954dba6b22b4aa69c1c90ca5512e2ea8aaaa7a35264436412d8a2a4f445928133025a1c5ca69944b275e536c45194d8a8972c94a6d878d2866537ca70865129c61804a25927d08964f8aa71c6d50da65362a70d4b91bf60acca1054df964a50cc3c6930d1306512c18282b30c024edc6fd94dd82de1942a6dc7cd0fc649f465e930ca9a714549e88b2509b604cc096871728f64ebca3d87670e76228ca6994d9a65e1e32a69cfa50f9a1e24a6c86510d06534aa6cc17500fe084c127948d29af32f46188a82a91b523454e547b8d561944a2c81c1100e202437553d18a2a04b43b393c727a21e2c3c887e11f4a4b2aa24c8b12891515e65e945f10dd512657a8a52a6fb038c300523381c64bca592c54b16490cb696593f4825b04cc41c812d26fa512409985150e2e0fdc257873b0f025104a2384db065a17ec919945720421aeaa2bc087010a071c0e881cd0fda02ec0d39456a4671944327854b28f618cc1e594d72466018ca1054d784d20e6c05c80331bee50caa53c68f15050cb630080bd288a152c09c86510d060cb454c8abd199e2b2a196c32d1ce22a2a196c32d24164e5422583b514a9482e1da8a66865b534c19694a727290cb6546920b14cd04e6a3d93a6825b04cc450937d2892145438b83f70f02510426d94c729961734a23812d0bf6187409c86d7065a004c5c7801124fa3cec986844b126e262c01394d5876a2f72196d49b0c9a069c03482b3065a0bba09cc8a10ca21bac0cd9468825b1804377922502720364096839b259200d2a23c3c506e54df6a2481330a2a1c5c25785210a3a13643b7937ca7931f3c00e537da792228437786e50d561a9c9be93fd27864e4461f86751c3e17543418c47203e18442fa908901e2028405e9447151a103ca6a54478d0621b43e6878b2866193405d9446a9ab28745468a6714a213d47a554d390da404454e54d19f2e3d8aa20d3c709ba4f443c587912936019400b9441010e1fb2a67d2f307bd53365ab8a7aa89351240998838a997531c355947b0ca153264ab88b112fd531e2a586a70c9d530e32880bb0d0632829fac78d142e4fd43f6544988764e8409985150e2e5124a6184dd0f020e04a2281a501be152c21f82df291e48baa61c4af09b24f26a6193c8a98b37a454454c3a72a112c5458a8318ee29faa24c43b274204cc45085150e2e512426e8781070217eca2281a501ca152c2e69074a89310ec38b83f70a421474a1586ef0d561a9c0d1843f20ea0b7c9f883c70f1a04b450b839a826704cc42e887b289153061f894bd87d606d40b054498266219442e86510c9e067c2b5806905be21e494552ab9506512453851298ffe0b443fc4f6987e23da41f6429182d601a2099c1330d6614544c38085010e1c5c37d84af0e7644a4328856b02d607040ba945900d201fc3e68789058a20dc43c821326fe093c14a82910ede0bbc26e85cd080e10ec375837701ca52f495594bf959a2afc6678a9aa97b523454c52aba5ba52c49558a7d291b13c439b52aba09a402442988550aca015c4b887a5251a4f6a4c3c6b3225219442b587df28b104ce28a83f72556136c09986a90ca2261c57b8837291a52b6008816f28ea01a24c3c6a9112e32da099c5152556136438b83f7295a20dc64681330f0104d600e899b199e2602099caf71152523400887eb28ea512c3c6888b013618044c3864d0c6604d409980baa91b5234a5dcf5f002649f45c791b9003a24dc5ab53db94d629c42d893daa95b4aac57b93af0a2a1c5c3ef878d295a194443d932ea95b1f7c3c69433297252ec6fd54ab97d229aa9edcff314d54aae95586a927b6) (q (ReplayFast.packedGroup 6 0x54c4a7181358d524fd409a53af8e2e0ce409683f7275e4f7c3b3952f2a630b046b08212aa5f2c94a9794e98d06523ca74552f8d061f7c35993f50f1650cc4b289810c9a13c45c889ad24de54b64158be8a7bf4ebc7cc8b250e2e0ce409683f7095e1e0426c93df29c7534ca47c64d07fd4ebe19c812d07ee523c3b393af2a5215ac32693c7193654a4326840529c60ae40e8807f00d254ae0d280baa9c754a4326840505720afc3c48069279606946ee94e30c0154a6a3c8654a75f2c943ef86a9275e21eca6c548f8e2e0ce409683f7095e1e04290851d09b2135c95f8b2527be534c3268c9b164a101415c80690346069445086ef1bba4ecc35d53df8d664fd4a4793dea7eb1acc0bc8b1b27950ce609683f7095e193c32892e32a5215ac2a582b9067254aca0e83fd057205dc59782e927ea05dc58894891ebd54ae19c810f025a4b8c15c865102ee193c2a583f7095e0ff459782e92836523e7068df70025506e4bf896b211e259219cc10f025a4b8c15c83f70e761c5c19c87690ede0ff413a864f0a9619440bb92e305721e3450b87cd058a2cbc203948f28fe4fd47af8f3b004e260441b89ad09e23c8c6cc8731020222aa19cc12d25c60ae43c6871728360bbc405830b0671506e096864f0a9619440bb92e305721e3450b87172a520b14597840728462694a0d84d90ece26bc9fa805b10f250ac4cd541b810224dc013810f12fe1e343e686fb0f021fbc3ef89832836114c5f28af110da06f42b287a512d23cbc46b5529825a4b8ca93c43110c954169868bc1237153a6900878b130651be3e6886ca85b0e8407d838ca8470ad4109534f953a29ec957ccb51471355e14783189847508c5274979a52a29d2270d505154904e68eb8d5721f1043e08788430272180406f8979025a043c27083f728de509c419934f1bb925e609c810f0c36180406f80e707ee20cca76812d09c22e9c4bc8f6b09be15bc8ed951b113e41d24bcc4d50ee2475c03492af2a35138638b84db108a4762087c12d027212bc27085210bf6308c7b59201021e1cec3bf91db12d61bc43868215190e18ca087c3f7027204b427085210bf6308ca768f6b2402043ca16942723b61a0c4c08979135a4d6e07d8d2c98471c5c26d90f889c34d6c09c860101be039c0968ba707ee308c27080670ad6193c9a7951f1bb94d3e096813907ee1804073934f09c1308e2578c230ef21354a9091d7255e01a29adc139025a0fdc300935b01be2efca9395291ed61dfc02394271f4a1a0c353952b130202044bc8d2d01f626b41e294e8aa5708cc00982bb04ca0cc41fe836b053d54a6300946f81ce51baa93d35b01ce1de4a37c4d509c14d6e0738c2389b613868eb8d9f00d104e609683f728de04e42708c230ee248045d388332a4d308e09c84e30aa204b45d384e107ee51bc90084af0e76308ca94877523b626bc4b2808112d6009c49b89a5010601fc4cd86f10cda4d6c38685d90bb626442fc819510a954a609c812d174e0fdca379201095e476ca90c98b0102020c03f9488984704e42718551025a2e9c27083f728de48041a784af0e765494a90877518454a9e92d8b0c98470f8c31a91db254e26bc4b58027126e26943788c3f0baa1c3433b85f50446233c02b88cb1062252461189a31405548609683f728de04e45d392012a42549e8ed951aaa4b05dc3558652aa431aa43274139825a0fdca3781390eca5482a91c68318bd548690088332a1d4e669cc8012983f1f34441c86d261904e609683f728de2e9c09c876709ba0194033888324024cfc8ed87cd1306261e60f886c9107261c3b384dd0ade1c5c0969201095e193c44186b110f64f7c412932f00260c1c109551f8fbe4cfa09cc12d07ee51bc90081392a1f476c04194d38f16526c3f64139825a0fdca379201174e04e426e80650ade12bc27d94d3282e526c8ed89af00fe17549ad54d387ee51bc90087810e2e4d44354865328f30fe43c841398e2e135c8eb8138a8df15ac21e91d70e2e04e61fe83ff21f20ae4507412d825a04e49b2c83d10b9379e542908f147d043ea69810e82734d9409681392a1e51bc3b8941f1ed60194033864f0caa3e946f386bb002e02243f0951e9bbf02246ef546fa6ca04e4a8794791ed6137c03280670c9e19547d28de11bce1aec00b946eaa3f0b0c3c7551da88a1802a8dc081010601fc35c5479825a1ddca879365027251e49c45517958e2b345278a792a2b1f3c8125479aa2a1354290860101ce01a406f93650272543ca3c8ddd1bc23b9a9b2c12d2a2a186c300813926ca1dc4a8b5365825a545430d860102724d94a8bcf6b28894d96a878139025a1ddca8b93652a2a135430d94790d06546641a8de4a6cb2b2456a8acf26ca2942a8bc12d2a2a186c30080e7177e147441e9074aa2b04b409c84e10ee210f4a879512827304b409c883d1cfd39ee53a8e7b14793a9e5668ea714f15446a01828314fa28fc5438a6909e20964a64c7cf0e6d510654388e114d1502642283769aeb28ec59e8a5282735444a2084db025a1dac3b687650e2e543c41a81390c46186ca044139964a180409c8651106a1734024883d108a53248d086bb038e07440a88d7511623c2aa64cb2529961bbc0d081ef01b20cb4a648982aa2304b43b2950f2a22544ea4d8b2519055446096950f0e2e1d943b5944109b6) (ReplayFast.packedGroup 6 0x27fc4169590a0733b0cab88dbf2af21cec3c090392b122b348af8b5eab130904390940f8f2a442281cca7d150e29a43e78cbb10dd3b0eab88dbf2b121dbc9e1940f0506404c9fe88b1137227c49e194e11d86175422e845f16f6400c46b90392391503e3b794e12af21f3c436886f037a564a108cee9042209aca075593a9c228fc52a83b913f2270479795932b2b1e545785593a26e1c8410a89c71b3a1e343c8854b0fda0bc457588cd0f3a2bc2a24c8b11e565122ac8ca3f14d21f3c12c886d071a183c39b5589aae236fc3c095892b1a112c761c86f1d860cf47954b35a20e2cd45a5558d84ea1cec53e8a870f9e27e44e0837d10de21b40de84f117721a8439b86f905fe47a2ac4cdbf2ae25624687844b1d8721bc7958f371d855626ab8958914d132ee2788cbb1b315626ab88dbf11c22a1a6dfd5712af21d9c3d58dbf153a56343908243047649fc2a3854d00d2260cac2816f01b65624555558d95aa2a343b487ab2af2299c19e84150e422b4c5288a670772353a6dfd5791b7e1eac39082432ae208ec93f854700d256142a687672b1a090c3d5823b24fe151c034854d089621bc43887cd0d061e34ac7d4b90ca1563653e895714fe05bc06d958989e2562405d558b86865012ac2c0e70c0936feab887ab1b7e5614568557f917a254cabf558594c62a2419e8415089633a281ec197207936feab887ab0ece1da4abc873b1b7d56060dd95809b7f56146df8cbcab1303c48a9421184223ba2ac3c415067a0faaac2c9f9151629f451f8a551b7e0ee479784f1177236644368737105a1bdc0dd89ef014233b285ac6f9216953462b294d09d83095c7604dbf8f9a36faac1c3c3007603e430b9581836204a2abfc50f0a22156c2db557b947e0eb453455798e26043aab8c73b183e1e54ab887b5216e1edc0b895790ede55ec203957f10a62b52abfc853149e43845665579aafe1e54abc958115362b343e784f12aea403aac0c1710f2a3514abd557f82e255f68eb957b9b52100aabccad52aef2bc453355758d064b8aab9c87110da1f3c4bc54698ca62284372862728d155c63d58c1e9b3f367c569556faada2a6a9a6c46f08d611b4008934caadb2a3c3368a92a7974f2c597534d888611b423791b91ebe3d849a68f3aaad7175465a556989e22a6a66fc769100e337aab3c46908ce004aa71d1d707fd4f8e90281d32ab14ece597898a983f307cab3902129a615349d98443240a074c00993e2a7674084a69854d0a8e4ecca715567821e307c3908b2f2ace08e49715567821e557c04180810fda55963c6956385724b8aaafc54d095a1e2c2ce94d2aaa3476c16082130a961e3418a87eca93b194432781710a8601a2293c6eb0a4e1ba260fc10f0e761da43b3954f21fa307c9868a9d02ee4f3c34181d30d56326c278900f17d21f34a25878d05721c84aa58244a79f553c87e8c29261910064e384010489307eaa890fd0ed2043caaf8721048608ec1368c1f03a607446d183692939307e34190fd2a9e005400893cf0886307cab0c171085a0ffaaafcdbd0f1a55763e68b68aab730a4aacc0111ebd554608795510e42090c97155578baa32caaa8d0fd2a9e1da408795510e4155563e68ee6aaa3271c3c687cd10de110c6149550a1fb1f8c87e555386763152aa8c9c700263bee77d8244aa9f152c3f0878aaa9b109442a554b8bfa18140728632aa931f6c46b55478d1e266aaa2c2e90881550e4bf89ad131625949a6c3ad269910061748400aa8300540bb8656aa7f107c531553d8d1a2ce2a9dc44b1c8954e642a8b0eaa6f475ca81540d80265032a9aca4304b229b2a99c08729a554c63ef8ae8aa5f0994a3f552d94fa29044e18a6aa9d32dc4541548f83ba2baaa1bc3430db5507e30d92c6a83b29c43368a6ca1cf439ca1a541b94922a5476b8a30a58f4b1c37353df8aca214a087c10f095204d29d7c44515094d9652c822514854af643284cf257948be20f8c64a0e703ec9314d9f88a229da570cbc114e50fde134831886730eac570432d8b22167c41241359f4a2c94a4d8014825b20d49af410f826a04b419c810f165e193c32892e302ee0fe417488330ad6507c2a5832d0ad6507c2a58081245d043e09a9365067204b4a94907307ee04b4087864d087a3dac2908d9ea0e70fdc0968135021e1daca9493c70c9a210c6cfd07321210ce609683f70672367c9714339826a20cc19c508faa5a1cd219cc33907ee04b4a47951286730fdc0968d51026a1d9409687711ed648044b5877312ca12bc087908f12fd04d609683f7067204d49d793df095e54a42b592bf28364ecc9fa9520a7bf04d49d783f7025a0ce4a0d84af164a4f7c90094d30f1621fc4339520a7bf0fdc096948f06714ebe1fb812d0672506c34193df275e50742b592010caa0fe43c787cd0fbe21b44c153afa7be0fdc0968339283604d4087877f0a3a4ebaa0dd1db0c9a326a9d7c4af2a5215ac95f93af2a52193420282b9057e1e2403481a5283650dc9e553df86721a0c09683f71aa24f7ca0e806500ce15ac9008fa50102020c60fd51f183e4cfa9efc135067204b408783f7095e53a49d7d3f5283504d619c812d07ee12bc39d8717164a4ebc3b4876f27be54a42b595290c9a326c09a93b3aa52193464d8683080a0ae415f8069034a54bc9d993caaa5f00746358982a7bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x496c89d89ed136a4da4ad955c3a4b644ec91e93692b56234c4668b81124e2bac19581b109214da63d1926084f309e49b491eaab8316d43685369a6d2570404a80911402282433686d0ab830c3489d873b2b7e1bc4ad795bb2b662a82addc6930d2a2bac46695b78ce64d96211885484f308443bf85c923d61bc4341873b18da4d94ad695b704f256fcade83bf2b7556fe12b87db249556f6221942523ae0ff46a883ff0572091c5078378ab771bc4ad795970d422aa458795b98d4644545864b0f9552130458795b58aca1c2213cc73b2b6a09e2adbc3bf2a73024c0489539092156d689d873b24b60c3437895af2b6756ac5c09590ab630ae403455ad8f5e568aa9cc0930122110c225849313f2101c6a883ff02f22c8449b4279a276496c18686f10a0209e41df8b81140256bc3518aeb119a4916211924510a909e650086f110d6492c3988209127613d42618f6d04f254e289dc7a122764a7aa9cca01061a419c26184231eda54e413b94eaa6cb1cec37895af0fde56a49b28a651c922aa29b2c73b0de256bcad69364ab5f00bc0168734ab5b0c34ad58b810de2557c92d9590ab571bc4aaf925b10d6492c398802d0b0a5642ad4c9f1077240aa9b2c73b24b61bc42808a5913924d9450083b9227a1c34977886b17b947ae108877f149247acad2d355299b22745dd51eb958e2a8c4ea8a0d299a20ac66d95a515724d4c3498695218621542f885f315d60b5c2b191eaab4b336c37c86f710561a8c79795a4ab4f114c43755a58d7e2a8c4ea8a0d0a02236c4688889127a22cc481805100aa13142fa80c103ce0efc92154cd877e1cec2808a0d13aa2a8ca66886f0fb62e0456b8888ab47151c2ba4ad786462b5a444caa313aa2834ac88675111256862b18850a99b21ac0de8ff50e661cc412b820912763c6c4fd84f51062029461c94cd0be947f621391fcab3f015c466895315d616d47d186ceab3b18642fe4c6d8e7612bc636810e8d9b23342da867303c61b32acdc2dd17f1566691e9184ab2f48544875571877e1a54349886b08a63fd4ab888db121e088c16882d711860a2c4e5803eab231a8c575923d119955c634a8f26aabf13043d08708a9eb078c36852d1913a4b42a66c6750989530e1dc87a712d225bc46980cd1f1e2c241b14e49844a0ee438684b921e2158c4cc8e490fb2533422a94c2a99b0ee446b89690f4e014495083411339530e90a87a712d225bc46b88d31f4610742464e49844a0ee438684b913323fd4398873310da21bc2c281bd041227bc78d8e48a91b0704a2ec19b03dd4ed630286211f394bbe436873110de082424b893b098504de32885c90c3246f4963880f0382066c08781ef0a5604dc2ff503b80ce4bba60fd2df2742511a48ec3bf07822882108c91d15a60844abc87b3183e1c84546821518922fc45334ea781be1812624cea71f31247648e8c49207653d291cc7cf23cf32f4544503baaf208443d98721042a2474624873b207609d43b78241046a08fc93f85471f3201a40cf927f0a963f143e68f2b0f1a0b0c0428bf123cd3f167e2886ca07755e410887b30e422474624873b0f0208543d98865080e0ba442e88a720263a9c70f89c7048a53849fe878d0f2207dc3e6854b0fda0bc48188cbd14aa0d9c83c8d47018a40e64fd87309d4f0ba43d9823b2126151c93f4dbf997a29fa66fccbd14a9312610887b3183d247610895790f7a307c48e8721048608ec93f8f990a8e424a48ec2112af21ef43908cdf10b90846abc94cd042240e475382110ede533456a9571151a36fc56789e5143a55e439d8a67067a400c8838be50f2a1e7491c891d0f9a1f4c3e8878d05565174ac381b5031a2c3248eca9d09e252348078d99049e1a0c078839b08863bb45d84211a99a3a9c56a9571151a36fc56789e5143a1e04528903b123a1f343e987d104220e741e38a39081e0ca442990830916434c3ce844916190846abc95890e4208443c6878b048608ec04c92730a8e0214ac8839b00d24ed4078958515563124328491d94a22a3456789e5143a1cec31a94c3073a0f1c51c840f0652310c841848b13961ffc3ce8ff5088e11248018b71119623347b188d71d46095448e54c3aaf25624aaf8721048608ec93f89830a8e01a4ac280db02de512ca61503b94a22b545468acf15a6279450e8a6705060cf41dc841506c2404c9fe80cd018a214c5f2879d0bd640ec7a554cd9b7e3a9cab894ccab2719dc33a88ca9d4f3a9c6df957129eb53d45444ae78c422b9a81cc3c51d87090483787209d4f3a9c76195711b7e40e2ac8d55f0e42084411d839b2b1b04240195039a072457e56687cf284a21ba81cd579197a503c6f487cd0d061f3caaf87210f16090c11d854720720072753cea72ae236fc8af876f2b19457eab88a8b1d8636fc3c08501150e1f3c4fc95790e7621b43418c311e5e457c3ca907d0ff1457eaaf8721048608ec93f89570a8e40e6a6e80689d4f3b0cab88dbf2af21cec81c876f1d4e457aac4c7150f6a474aa4cc0e106f53a9e7539589293221acac887cf14e956461a187cf280a292aac4caf510de21b451e89bd13ea29d422e8fd31fea562442988510ff2265c20c855d1cb5562653a89f5137a1e543ce955f0e42090c11d927f135a151c04f8069030a233c83388b32af71bdc398515f950e28fc534957b0f9e) (ReplayFast.packedGroup 6 0x4de05a8211021e2b14526877f026e081c5448b611bd130de02b88cd12a630da724c7d909ee1cc261bcaeb0b6a30da5b0d59d29b5081eaa395e5088621c4aa395e52b3a2d843e687e10fc64094aac846914ed04de05a8211158a1dfc5268207298a04dc6ec95e500ce151c2e2946f114654e26ecc44310e11b3623484672ab104de2e495b32bca04dc35393e2840f081c2e295b287df476c0bc898a840f2b441038aa684f357944df8a1513ba1f343ed8aeb119a06140348ee72765081e3418137151209e433b8675081e112c50a89dd170221bc3ed830d11a6233448f8aeb036e0fbc10383ec84f32dc45444137a3ae2cbc590864f1316152c16090fd080605dc7af40b584221dfc13c80b5026e1e543d68da1158e4f5c5788a5e826f02d4108877f04f2551c09b94cd2ba65784aef4137842202d452489d5141a09e42f387ef158e578c55c813714be0ee46c986cd10da2e8443887db08aa2bac578841f17ca239449586710f4a0884191894706ce272c6ec46cd842202d4524813714be0ee413c95e305062a1455c8ac713aa28347248af117ca114c361867124ae56ea136c2b7273904de10880b504f2578c087877f15ce292451883c315722b1caa38f83150a57942218e4910e102d6108877f04f2551c09b87ad1776043c43295d30bfa181444e86211f3a06941f091a30ca242fc0348017016a1aec6ef843123ea09b41cd938e826f08443bf82792a8e1fbc09b95a9101e20446d093e904221dfc39d86f118da1b32aedca5521e228fa9ebd58501ce4f5a9f4c61927d156f60d086009fcb3f941b355a984f2578c087813704221dfcaa387ef0e761b324dad58500d11b3628086cd136a27b45278a472bce28845738e1f10da28ec3ec87db17ba44ec22a93691b262c32366c6f10bce1404ade82831c3e21b43ec87db2b5256bc43884430de2115457588d711ca24ac4a586cd157e2a2c5328c2321e23db4aed8563068257343d3840700a20c8c01295e993960342366d13b061a2334366842314ba2154112819706cd56f62808ae70de256bc43884432b7a57946f48a8313f2289caf3cc4d10da19cc33887d90fb64da4acf55e5a3ae5732af1c10f042256743bf413784221dfc13c81372a8f1ebc2a391638b8a13542ba413784f21a0c09b87b10ca2283c3788c6d0c0904de108877f04f21a0c09b873b22c6293c52389ed136a4e2e89d936924b656ea8b1c10f04221dfc13c8683026e1cec8b1938b10d6535a9c5c3bf0de256bc43787cd270a551c141938b17ba2952aa3c68325dd4e16048809309214bbe3288b211d4e1814a2c9384a2c70efc108873b22c6024404995a90922475c22195cca2c71cecadf86f12b5e08443bf82790d0604dc2f385011c92110c43595cd23ae4dac186913b25de56ec7b6822514b93926108877f04f21a0c09b886f0f9a2d863418b21165e4b8c7739546826f186432891bd258e531c590880f100e066c0e0810f026e07bca1985ff01b200da13cc27904221dfc8b187ad021e575c5b08e48abc34afc8114e499c9221c2aefc28315093926221934b28512d863d6810f2bae14043f7873b299a39245b08a42abbb00447b04b61948e27b44da86f110da2e843ed95d50cd619bcae9959f05060b1451f8b6100d13926a6687ad021e1cec72455db8de243c41df835f128e3db420e85631d3957662bd87309c93575c7248de914fe21c4221934a9c931bc4ad794b71c91575e3d695caabab1b2c3648fa311ae252c2da84c10abe1c22724c87108861bc43d6884d0fde37a472495cb2ba629549a5d5cd25c24d2aae9d09310c9458e13c82110efe14043f79163141a27545518ac72ba62ae49a98cf1218621544368ba10d920b5c3ed855f2b3d574e52487ef0d7e1724ad989d5141a0efc6f4886d150a1f643ed923d10e2110c22a8aeb11ae24ac47e95cd080e475c429885514be19d43d2822124ae0d9c06581e6a2c709e48b18a4f148627b44da886d0fb21f6c9b491eb10e157468048e5aab9f252c2da5571816e0de28b1d1630de209e4108877f0a021fbc39d95af2b7e52dcab88aa915424da489d8ba110e2115457588d712961b32ae5c5472b8f17142ba557191461fbc43695710f9a019c3d785470b8a54e69b9882522e70c143c75163877e08443bf85c92b6609e439d953922e6023c0498a01051217548b1886ca2e737a4adf86f12b5e1fbcab88aa914fe44ec1868f2f10da21c43e6844308aa2bac46681851b4201a415c9173211955c637895af10e2571c1869570aa7308443bf82792a72572aae6c3ff07fa05c4ad855cb8e7637a4adf86f12b5e1724ad995cb155229fc89d830d10da2e8443887cd0886115457588cd030a36840348ee7211a0ae40bc8b07135d572e39d86f12b5e1724ad987ef2b960c34ab89596ab971cec2e495b30fde571eadf86f12b5e2e8443891eb2ae356f47248a64a3d744ecacc427984221dfc8f58279299a55c43478a46aae30efca6695710d1e2a82adcc1e524aa1b442ad929eaae31eb4ab880910126463aab8c73b299a1eb428087ef2b72243c37895af109a392490a95712b8e2972adcd4cd0f5a1fbc39d868f0de256bc4268e4914ba56e426087092b93159461f55b98d1e571c5c095b8ab8f112cae2cba7150556e639d95bf0de256bcadc55b38f5e043cad64279a3d609e45278a430e76)) (q (ReplayFast.packedGroup 6 0x9e43ca8d1c84f302d43ba81e9153208445628aa715a21bc439d955f1a3a1e8c13c41378f6204da934c6930d2a4024ae888cb2a9221ba1f7d3e300d249a4a6e898a84f31a0caf8938f157a1a4c34a82790a8e0fbc32b5235885651aa8c0c7a3082e214a272c8c1129a00f48c041e98d0602d43ba821103d21e5440788111b42139491a8ac7154644848618ab889cb07a43d78da10f62204440787952b5a1a0c10880b50eea09d439d84e5246b19443279191833a3d067b5860489cb061434184e522423d04afc8851220e537a7a0cf412aaa214c42884172ade464491a8aa0a3231a4c34a866d0ce2272450092a6a2431bac0cd865083d356b4341821122424c0c0f486510c9e151c034816b02de4aa44b54f95a6a64c3a0f4d121021e56b434180b50eea09d43f7873b1e6e07a44f08a9b15522a2c37892192bf20b547a0834f067a087c4b688311d4615944b487a69e832aa454d86f1243257e416a84bf151628644f087ef0c6a3e5455f86930d2a3d0471690891d393d0641785db21da07e40fd924b10d61f6c1f983eb11a2062c7a04f9595522a6c378921905aa28643f793e3232201a42b281851d393cde328864f0a8e283c30241e9ab5a44849818683016a1dd413a873b03d24eccb0594df1f2a578c95481a91e6e1a4c804866d0ce227245008a5924b6235cad5d06b11953cde5508a092c1a0cf483595ab1e6d582e42a885105ae582a9d9d303021e1a0c9f1806929ba1a0c9d99269a4d24aa29d9c7ef0e764eca0f4d1212b5a1a0c05a81e92c1e3e56328864f02de3e52b07c73b0eea0d3caaa930304ea58345b8866d139228049c552a9aa9e4aa4009560d95262a8450489d113361bc489d84bf03ee2fac5a487a3045243b44869609a112234a981c01b2605555654189c113f24e2a0f4c10f0d064f8c03494dd0d062c8408793e300d21dd439d955503d2201c40486e50dd607b431841e9aa9e08cc3ba943303d24b1c31880e1190d55564d78027130224dc25f86f12276496c350870d253e0b54ac852a98fc650ca890c10f2b5a1a0c10887ef058a44845068ac7150a555455c869320124aa4b048a5f17ca441c3388fceac132a144ea8a0d00ce0b14987867125de574466b52a984224aa45635555950a2c84aad8cbd2aaa25aa61ec54d095a30f46f9512184221a0cad69121277a043c05a87750ca2552cb0480b70c095826590833300c6582421d95eaac17215442887a12bea1a4c34a947b17ca10644f889b9254d57d65f28a5ca8f729544e089f92be951ce3e68b98a77b019c3288b2128f64e9c9435121ab5a1a0c890936b25532c8405a833300ce08443ba94730ca2193c0ba854b25524ef2a39d47329be578cb03d4f31dcd51ce62b95eb2bfd4486ad6868322422a2c590955b197a55544d25121ab5a02d489080630d06581c32894c702ea51cca1056078d062c8419987ef0e76581ab04c07f02f61942b03c27508764eccaf5c231056e0bba890c23d0d062c8419987ef0e76556c89082b72bd5556e32894c702ea0044a39d2a928e5448613a8031135e009c49b80352242570a4b6c9e115362aa453286f1097e48642f8821f0bb617644598ea31afe25b445f85f90f4e032caad5605807a144ab01cbe512fd464654d9191155158065b88a7cabff2dc44ab55ad8d0656b4afec7b125c557ee56395f9953648d455455f783461baaad6c683042257c4ad68b2f0ca2193cafb896aabe74d4c5f255df8a8e476aad6c0b50e76577caf995acabef05dc2a595a8ab5b1a0c97182b92b5a1a0c9718137058a57c4597899b12fe009c49b89a50d261a5489d95f59b264a9aaf9c5e70d0657c43ba873b0c6a1afc32894c7165e4b8c0bb82c5026e56a44bf8981126e26943788af1076a2f943d08f63248a21ac5dc55e3935e19b44cd55df8e7602d434195df2bc64b8aaf8c54d2a9e43f4aa055ef80ca4cfa9dec5cb277957b68d785470f2146be8d78068abc704dc5908b2f0572578caf5cee728fe1f3480a55e3933625fc4d28f33135d577e34180b50e764e3c971868304ea1fbc15c8b07165e4eccad6c2311dce084c3e69336ab5343f4009555b807a157c289553985de483c10a8231243226029c7c10f271e4f8e2e395aca71f4e3c14b829d23b104de2158333026d4ece4bf8027126e26944d783b52b854e3e8eb92e3026f0ae411e82ee816b04dc3d680b4840f424c43040b5816a081c5448ad1281e04da9b9cad11f0744245444207816a04dc3ca8a4d04222b143bf87b11b421ebc10393d718e2298a103c211158a2934aba81710e7655f4531938f15a104de05a8137040e5314108877f016a04dc08795d72ba6298c9b98f832696074c233954f2ab14dce05a813704221dfc08795d72ba6298c7c193e326953e0e5268a771b3e3032103d4cd29b504de108877f016a04dc5268ac514c608947c18ad1021e54fc4ef820715124ecc9f48ddf26e61aec0e981771b46423422081a50c094dce451854b0fc216fc196878f05b64dca9f4d3e3165e4c5c3f087e32ab54c5e706931713154f8e23484672ab2152c3f0940b0f1d4ece087959c9f0702d409b82111f06084405a8a4d158a298c568873b271f0ec41868aa715a21bc450a89dd2abe2e847af4f83949a2b145538a6315a21bc450a89dd0e760ec4350955f061a3d7e5ee8b6188a65662103cc7f14ed) (q (ReplayFast.packedGroup 6 0x22f45758eaf11d225c498f53e98ca2055453f8f9114b14f8e5418f9114b94c7e37895af097e48645f585f10bf21e9c2ed8f1b00a616ac92a821f0a26048406750a78d061bc44da87ad14fa193c2a395d314ae0cf441890a710d6182439850a78ca241560aa8f90936b1eb4af892e308620ccc15c95eb2a72483c4d74279832649920f4c7a30e16047e1698852811b047c0468a8903d237a2046c9b5023e09e40f480b50eea084443688710f9a110c68e8179165e377c9e593e303a202346cbc6330bf934767069317131636842a690a6936b047c0f489b5298930f6221839a936b02d43ba811f1532084413c92690e7607a456293e31a3a298c3788ba1142a277443688710f9a1f6c2fe8d9f08aa23444ad86bf15a2179c31a91bb17ca2bc433c8795030a4fa482a8068823f07a410889b510e250a410889b5158e07a439d80b50eea2a543f78279023e2ae4438886d0fb627545068e8d1742179c13a86352ade297c5f495ad105e107c1da8d9715e1047e54a89d5141a1afc2788d2d01e2403c4388ba117d23f9c3ed8443037255fc415882f0bc2234446d8735116623cc1278b3903f23d6c5398119023e0e6c1b183c514bd26d661e931f04f207a405a87752b6652dc438873b0de231b4aa5942517421bc4ad78871227626d4aad8a5520d634b40dc947a936b2a0c4da8a5cab6730f40f48871263e09e405a942524d21afc43687cd0bce09d43f7873b0c6a1bc4ad7957d18da501c89d8ba110da21c418195b32b3f37a452a54078bfa18140738da100d24bbc82ac333276d30f6a03956f04f207a439d959f0de231b461e886d10e21f342218e0d134a05e4597908d07fe377c9e581d120aa1102acfd4072ade4c7c13c81e9042202d43ba82750e764f8c43687cd10e2110ca5b8e0d0606179c3f786350de256bc5d0913b2b3e41acad6d5d12b59567e221959f02f24804696908d0a8e03c482a8068aba3401422a88d6ab3f25fc61ec54d214e30f2ab7c279016a1dd410893e32a95501e98f827903d2084405a92691a3a1dd49f1873b280e299450c89e10d7e1fbc436887117421f6c2fe861d146e13c469683bb08aa1844abf80ad11b63f9c08c821b1165501e3ba93e30bfa1874436887106061f3493486bf0fde1cec5d0913b2afa501c835956eaafb025404784f10a2155be22192690d7e179c31a95cd080e214c42a87951ec606148cf8068a80f1bc4ad7844304ea27c451184f11a5a06e403b957f124e047c08e95cd26d2101c93253e3821e3dac8538da09a3b04dc68e531f83d202d49f180b50eea2a6c13c81e90fde501c52b931f152644ec8358d9313fa2a4c4e28ba110da1f6cacf531f8eea295c54d86f1227631b483586bf14ae2a6c4fe89c50bce09d43f78635174221b443887db0bfa187451483bb083e4c7aa03c775026e34743d79269021e552a68ed5e5235e01a41fd95852afa043a13cc1e9042202d413c8ac5154e2b4439d877515321bc45d084bf1692557c38482d5142a277443688710fb6566213cc1e9042202d468e8278936b0cf420a913b17ca46044388f891cb6245c0cb818d06ca087c7b4496da37620ac25d42798eea09e454a8c5f154509e63ba82750fde1cec378827913c2286454d8aa92bf2299425f9219044e087c4b685650f4e25a44b78ea32c1109e637887750fde1ceca03913b24b656bc5d08871296e09e44da8aa114b233c48359184936b21c45d089b484f309e454754078de21dd413a87ef0e7618d435f913b24b62e8443894072b5e55bc5008a592b6741acad6c41f076a4c7e5f284551ec601dc0c9931eaadf1bc425f921917d6413416a91eaaa930d6c2fa5407951e295c4fe89c520d647aa68ec1e91a3a501ca128870a80f34740f48211280e53766f48a84a80f34740f4873b0de2501c5d094dd2276496cad78871296e55245508a7f2ab74604ae8554990e226d637889b517d55376a038d1d03d202d43ba873b24d255240348185174221b443887db29ba55566f48a7ea9bb1bc425f913b17d64134ad787a31cb65372aa4c2c5174221b443887db1bd2537653f89c113f247aaa03cd1d03d202d49f1c7751bd229f2934c5c72b65347605a813703d221b443887cd088657bcaf249b58f4647aa13cd56f2baa2a4a0f4c1e915a21a0c13c89b514c6347454492690ca22c84327854700d205ac0b7898b25521e54883526984221a0c16287b1277a2af45448a1513ba501c33892689a3b298c5688a1513ba1a0c97187b127d2367c9d58bdc936b09e434180b50eea084468e864f284e151c4da4d1d83d202d4341827907de2a245688211158a0b143d893bd157a34749c7c671254f1e844284d1d942a277493443ef826e4b8a13cc1e904f22a245538ad1016a1dd454c8211158a28544ee86830e76347455e93e303d21cec05a821113ba2854562877515322b4455382791512347455e8683254e4c0c1f74d1d8de2557c68e87a324d10fbe08783eea54f07a413c94db0d062a24590955b2c0e262a13cc1e9154e2b4405a8775153208445628a1513ba1a0c39d827914c64e3c55e92a727c7203c9d9c81122423682953d2a725c54e3e378955f0cda1bc48358b03897e2c0a953ca63254e2f92607c5f90be2033460752a7abe219b45978abd13163b9c9548807101205dc37581c5211909e60f48aa7016a1dd454c8211158a) (ReplayFast.packedGroup 6 0x56bc72489858de221b443887cf0fb6284456681e923d50826046821104121cec4444209930a02344508211274a1de439d94630a4e075c3788e492b5e17544188f57159a286453287cf173641a41a0886f10da13d4457845304113d5e37895af20ca44ec92d81e914222984acc83b52629261604682110e76222404694630de226144508211274a1de43bd873b0baa4cdc5bd95af0a4e4e747ab939d28c64d449c08068a73b06840d18374a703018c11e81ef23a6348400c94caa6a31754313804303da07ac37280690b7a0b1411e837306ee0b9405e829f187217d4127807b0ac22e4c178826914222b34ac88de4a66f09d41ce83c51bca4cdc56687cf28f94cde37895af20ca2844ae15289944e2dc451b488995862b1c3e78aa30baa2dec8f2886d10de114c4444985842202343bd8779130a475c2168f578b86151ca344985965e2c84a8d823305824d449a38378816b170c372408d811a261456980b5266e101c5dd880f1032043c7ab8a6724164cc419e8a8d2b464afa7abc985016a2eec407810f113a3d5c3ba954a816b02347ab8775153a02d4a918aaa9eaf02341088ad3016a26143bf938115821404528868315921bc44f28a1d0e760efc6368f570bce181499b85fd017a101c3108a3903ca3dd44e58fa10d9e04ac09281b905ee0a0413e870d0e663f542bf8e9109853d5e108808d130a4e047ab94c528053d5e046821115a626143bf8a51077e1cec5558ac90de231b442689e5143a1fbc7ab8a6725120894878856309724e74a6184432b2d4e76aeb934a9eaf3d5c4c2538194a22b249688a67113a277c8e18a8ca6eb0d846a4c0a701a1261639d808d04222b2405a8683130a1dd454e8d4915a62b0456a86f118da279450e937514ce482c20f906b27022fa47f389930bc23a927bcc8251ef21e3a9bac73b15921a0c3ba8a9d15aa1bc48dd954b15822b5450e8aab0cda3b8425f8be5189a42e446793750bf2239c766c5db019d35264c2808d016a1a9c355930d06621dd454e84f115a62b54341821115921bc439d8d2d201e31b45f487cd105e512c6a48a672416107c9984d49a9da17f451c8047276e03ec3ca8a7b078a3522750cc6d2b3926160468985151a2b54108877f0a02294405a868315921bc45698a1d0fde1cec2078ecd10aa214c53387a318da4e7456093cf1d422b9c51c539dab3a2a344f28a1d0c6a2aaca25939c930b08443bf8501011a294456a80b50d062b243788ad3143a1fbc39d83bf18da0c344c28ac1279e3a8451c8ae70c42299c20f822506ce02f42ff4ea1989a079433886731d421b3a9e7c6830de22874555955f0cda3b843648ea1919a25342da857f2bb1261656a959d0d4e1aac9868ac90de21cec5559269130a475c75049859592557c5288ad3077e279450e8a6725122f942f789849d4349a415f8403235e19340b88ea0a77b18845df4d498de21c2c6a49380a73b1bc441883490696557c33b88cb12824ef44d188aca6573a8c99588ac936b325453d480b8f5e577a401c247041e57b205ac08d04222b24378880b273a200c546840715a64f3c533920b067a3b341b08a51017a31b49508605151a299c39d8bf10eea2a744f28a1d1556533456080b50cd626d29e7d4c510154ef625c85e910620d2c1a488ac90074e74405808d257e1f0c219843110062cbcaef8982a73b202c99bc861101e2192887c8cb119a235c4a681dd2b8102d6560873b15562a344f28a1d14ce482ca018409067a2c7c4ef8bf11d7e1dd488f8aff043e2a7488780b5181d3d5e5d3880f2385202e046821115922b4c56a880b080e3d5c9d095b30876214c3ca8b210c9e043c97786051d4e1f343c4836f13064cdc1094f57a79e0bb4971480b811a2b541088ac915a62874ad28a8d081e44243ca87a10f4656cc2f3865102aa4ef456090091196233c46688ed11ce248c4058a6724163b3419e8361263a3d5c7b4480b8c9e151c3288b21021e4bbc40587890c0a3a9c507939d13054ef608793bd1e6d56ce108808d15922b5454691090f461e8450e8aab247a56cc46555d580060d240fd94c0aba30fc42248160ab67250455586f113ca1cec31a944b0db62d441a583490a7222b4ad6c4b909ea1292ad2c08d165e2c844c182c11aa2100c0e581712adf3684954555b902257dc3e2555585620ff2a9cc5d514d93aae00a906c9d4336843f18e1498233aac4184b038b8e20924dac33d043e2c0c6088830816b16ac4609604811b02344da80b51d4153163d6810f2ba649c440c95a29d4354e4a6240b5936a023405a82111d425374a9cc7ad021e578403280672b46202499f4d6b876a35aa750c7ad021e3a84432885d0c0a206440381a52b463eec034547b876a4cc2750c77528f61ceca668ea12aa951ee3d6810f10e2110c9a585470aea206442e5359a57e219a750c87110da1f6c5d086f12b5e37a453e8beb24320b54a5b8a8314fe3a847709184936b02344da94cd26b1443e418910f0e1926d6108808d016a26d4ad253e9a85221ba9f1c409076a122a4dac683136a1eb408786510c9e2194590885d0c0a151c4038a0f28b210c49d349b5a99a1cec3ba89b4a63f2a0c19e8a5ca14f1a3c54949b5936a4ee485349b58d06193c2a387ad2ba619440aa90a70de226d4ad7884d0fde21ac2c487db27c61a549f484bf24322fac82682d511a2)))) (q (q (ReplayFast.packedGroup 6 0x402a599c05f0826023456582110ef2043c9a88865257e48e24c2cafd0e12089c4c248c9919224fa292c3ab089e32e2209c73b042202343bd87790a02017c9c088890f2a09d457c81850a4a104c3e786f120322d1c94f90310ff63fb4ad78b9b1726087c11382f500ae234c24b893f122a130c8f3826288272e3404682110ef21dec13a805f2702352c444879515f2061429286f10e7628444ec870b043e31b494f84130c0a3e740d293630ca242fc32a8fd51c921aec3c390ef150e38ec9ca85e11f71104e2098b1916652e3604682110ef21dec13a805f270222243ca8af9030a1494280873b0d7e2e3480cc7cf168e4a7c81887f91736089c2ad9018971b1afc378884d0e7618d450889d918da2d1c94f959d044e2a944c2c4c115fe015c4c28b1e8a4b1bc439d8a611e5627c42928a5d0e161fec76a8b93059a497ca52452593e2140439d86bf2726296430c959d0a4a2e329c9c6f10e164a7c3fd87f91736130416690198af64062444c73b042202343bc877b04ea017c9c08d4b021e22249a8935691134d5c378959d2b5e219420392bf298a1f3c5c9903119be32f49bb93931a8e392419d8888a98b53145304413942227645308a3315762a9454383bb01960cf44188c1106c217642ed821f044e104c4598aff119e19ac2fc54cb94aa0eec513547d8572483a8f3cb4715fe04047184eed8c4217f26a5c05f042202343bd87791a962b2c77691e7114e48e458c885ca3cf1f3c021862723ce2be458c81ed034a2a240a983cb15ea29da8f3c7cf021e4d4495f91e69ddb02346a5805f1666023456587cf00be3bb457c87bb23ce05c497186a70d565564915c2bf08053bb6432805e9a97017c776922b28fa56443ca8b19042202343bc877b0e76048c3e780430e761fec5c994cb1a955646046947d114e217402f552385d20b9414f54cb8f9e0f2c65e8a8314d2530e3479282a8fb48aca3e8211011a1de4313922b1dda1dec021938100be1cec0879351257e1f3ca65843903da06940a9814b079603c465e8a55298629a2a65c7cf0de20b94174903117262e6c127829f079632f452a8a691c9213d42288b3919dd48ae776938100be084404687790e7629843788c6d2996229c42e8af916320694302922aa997189ca62885b15f22c640f68a871d8a1ba2a62d351257e33a45434eed80be02347768b32a9871144677522b94c248ac2048a869ddb4e0402f808d1dda2194a3ec795042202343bc86270ef6010c5c6c7cf0e761fe42d1873b0de21f3c6368b8c9ddb213439d8a610de24ab443287950e164a7c113947d150e112c204833d1bd20fb43418eeca8fb07b40c28a110d7e18d40b881a7017a038c55284c1201630e2915ca1113b229845528a870de20ed4225833d182220c410f8f1b24564f8a674c44b08120cf4674538ba4e24e2c4534da982e236a48d7538180be0234930805f042202343bc947d0c3218040739380a8fb084439d808d0ef61de402f938b27020194ae98795279e048c9dfc437288e4efc3418b2100ca574c21b837306f20a5406d819d1626194ca34c78704254f3e03295d300c64d2c8d792e3061e0b0435386ab25014e2e6d5938195f2043c9c088649b57189c1e880e103da36aa9c0d2712126216c9a8c5c32b454cce43293b125f3038457c5261914e49c28a8c5cf0a553d5e11e8068936b185427a8aef071908264e792e280bf08240468acf04222b2456a87972aee082402f8ac1011a2b3c1088ac915aa1bc49d2877b0e763d5c51c81e507824ccc10a8c6d22a22aac3cb8853080e1814a2380bd136945463cb83c124c21bc4999821513ca287413a85d50cda48f4aaf85f316a2451c62680bd080e1a441bd90ad078a29ea7abc20900be2b041088ac90de22b540468acf0ef21dec39d83d1266608546368ae71556512c33685f3228e02f497c405f811a0824567821115922b543cb805f2aed02d65938a7a80bf082456a8211159202345678b7f042a1bc463686bf0f2e279450e93a50ef214043bd82750e7622848848f57151a2aaca25955f16a2017c51c83c1247a02d4623861101f203d49a891e5043a45429a8c8cb119a235c4a687d3266f16cc3fc40b58d7e140431a8683016a2ffc0eb8526816b232c466895f11821a94020958080bf0f443138043016a1a0c623861101e2139c02f8150816b189c1e880b523b14c56429923d1062108446781fd121608a21adc35b0e1947a68328abaa30b1b9c28e959ca017015c4c2c95d0cf92226437883105fe080c8f44209811a08449d287790e760824444898515861f3c43687cf15722b1c4ea8a0d23ca21bc229900b2b753a863388850930b30f439d90651422276455d898514c20ed49c5913b17ba2e849b48d9324b646124c2d06513b2284437885010e764e2caf38c6d15ce28ca444c209011a08449d2877b130a22245638ab915463ccc52f4889842202349d282090e76518c4448c3d959a1f3c9b5886c930b1cec4c28a0d13aa2b0c5638ab926a61f3c42891e510de21b43ce84532b75261639d946311122b3455f87cf1726093c02c936b01e255cc43a83c5187922268328a1113b22aec9c58ba11309082604688a104221de410488890d063a848f5cc6b15853a863788ea09eaf1864a7686010bfa039c28e9074911350acace4209811a08449d2873b04121a0c44486f128c6) (ReplayFast.packedGroup 6 0x172c4128331171e52dc83643fb80be0fec124cc8d021e042402f87df111e225c40c8e93087609243bf92690d061ac43598881255252dc09a95a31aae41b45c74d578102355c03480dd0c09355e40d92e50566355a836d06d002249f479d8981004e25ac1da8b4b1fce2fa48359005043e178445652699d262064646810f00be1f7c59086512b4649a25c8c011002a2e42124c05f111e0424749843b112e3234087877524f61ac435992a9049204d4a26954701024b94034935182de03742ff81a70c4207ca972c2b325c949ee64695471d26043c02f87df16421944934d45922434e9c3024e9380be225c44781090e76204c3ba8e930d061acc95494b727ea04d44c08ea592fe266c013896b134a13c45f483b5083e09ec83586f11fce1cd42f0835f03f23a92749c7df2ac9204e084805f1c3e204c97193f5026a1acc954897f12d625944d2841f1d253d4e7a986b10b953de603293809ea71f7c445927b2a9e3d4a646c05f1866017c3ef93d7224232343ba926907f61ac435992a9026a4f3c0088331104a3de42e582b300ca547a1fdc7df111649ec3c692050a8e0fea934c05f0fbe4f5c354926926a10fee2a683faa7af448402f888f112e21ec9eb540798be2aa209ac54d02694f5e3ef954f0f16151c2a6865128b252b495493cea243017c619810900be1f7c89093d71c1a222c35886b30d5243f400a8b8f1f7700447dd53d7a82a5642890c7df112e505443e8e0d0f1a0afc97186b10d664fd400a8b8f1f77578cb014c8d80be30cc0848fbb191a1dfc087805f2b9601a49ac86a9112e172489053599c3e20dc6878f7b26b24d4ca0e86f10db6284c5215359906e53c47bd4c8d8efe043c02f8c8d111e575c9ac4c8d82123eec02f951f02e23232749c27b18c932363ef8c8d2a9e1e3487e86510a9a0b0419a86830d661aa49fa887b104a2e3c83695e31d253eee02f8fbb00c61f7c94582df18693eee02f88131f764efe3ef8ee700ce20dc646954f0f1a51d47bd854d07f64efca1e4fbb80be204c21d87df1dce092403392e505661f7c41b887b2a9e3dec590865128b250f2409d41500bd042602f810910263684073958527ae18047b5877f0caa193c0cf86a92b3218ca409c109021e204cac28775021e017c7dd938180ce547a7ddc7df00d204dca03954a902704243bf954710262fe69eb80689027017c08487df1f76204a5c8d5ff1349204e41b878d05ba4ada14ac011002a2fe2084c05f264a4e043ef81090f5e1ec46d0881110261e545c887752b2e57ec42984072b4a006c27d941704660de48e99445033a0a543c39570ab4b519406d94450a9a4f3aaccc0e12761565eaf29591910e4b8a5fcc9af18be26025c8c05f264a4e04084879517222fe2ab8c6510d66221c18c801297f320dc7bd8bf927a74424a6f4bf990a23dea5c8c7af0f6236842168171235e2e445fc91d306f203841ef53bf8d66222a084d38100be4c943ef93bf27a6019403193030f1a04243ba95711f574f3c06d94b9279e194405d868301e2311c7d586168213017c3ef93bf27a6018c981806527024c94084957100be4f3c06d8837292904269e9806300be1f7c3c693bf260601940849571a5521acca2c86508213038403182c3297202043288683017603c40848c47281b53fc53f53d3a77e4e0402f940d2a3e4c943ef8ee7047a553c3c6878b28ea0b7c9e954c5906e29b2a06c05f0fbe043c3bf95cb00d23b9c9df9381264a553c3c6878b28ea0b7c16e93d38a9a4f3cab880110d6619421fdc887106e0fea9e7c9a512ae578c5b853bfa702017c99287df0e764efc032818500c610b40b895e5235e2c6c5c8844308de1e2c16093cb0a9615344d289af004e24dc4b589ad2bc61bc41d5940d0baa130425c90b916a2233c5018cb8a77f017ca8f8137021e1dfcae5806900be1f7c15c933ca72711bc9cb8015002226ba9c5d60115354e0602f86a9112e49a49d988970fbe1aa49a8c837111649ec902878d0a9a0fee328945907f611d27f4c0e321b13ee63e9924b05ea1fea108c7990422232a209cbf71195084610d83631d461c1c2fa408d8fa61fc47f48aea80bf104c7dc8211011a2b4c02f88a715921bc456789e5143a49c4533920b18da21743ca8af91c762bf494f8185151a10249e980bd22fe1814555517f818a2bfa607c799181d3ee6209821115921bc40468ad313ca287402f87790e763ee43ca8af9030a4d445338c6d2b3a2aac6a5834122fd4d4602f8211011a1de42098ad31f722be43ca8ac90de22b3c3bd938b279e4f5c57e8215277d479e546840927a53ee6567810f26a2574c533920b2b3a2aac35f8ac913ca2874426873b0c6a3ee4546833d08122fc475f92a127a603146a58aff0f32015c4ae867d187d43be0d681e696d35114302441388260844046877900be2da456187cf114e32f45428e3b26ad40662e1852a96d32b0c3e78cbd150a3ee43dd8b6925c53ee6087935125812ccea148b5e911320bc75e44138826023402f8b331f7222226a5c6f11a953ee656588a7247238ee58c88609a972d1c57f8708971b175471d4b338826023456587cf2702298c6a5805f04221de45998af9171a1864300959d1f3a0374265865113161a0c65e88751512110c64d4b8d95f206143ca86bf146a2854426873b0c6a2a9c378870909820ecc0658bed004a)) (q (ReplayFast.packedGroup 6 0x55e404293170f6e4ed2a0bc05f052a36dcabc94170f2a1c5485b8651274e067c1bc8c8ca82f1e2c98b85470a9a4f3ea1586509b6b1fa46da53b5a4d6193a6bec1ed0dcd2fe602f85d1052a55e42708b210212531c32786510a8e49ac034816f106e52ec04082352596525a2e8c2951afa1dbc02f94f717f20a546be876f0ba2017c3f587e92af220dc9da8f370e42026458393cf04764b929e7ce1b29e2537c59a9570a76b00540098011279d2fe602f82952af217443f58d7d07f63cdc39080990f22151c9da824317f14ed67a693b50ca138ce51f90e314d135f602f82952af204243c08e950e7609d42e88d7d1c66501e41b8a789afb55e402f87e90fd604243c08e9509fa274c6be8f370e4208d4972c07f1f7705d43284f37a16e1e0c0b586529afb004c0088fbb2bc609046be88509d2b138479b45d1a5ca017c41b85d11ef5174e37b86f9115e27ec7b786108ba34b9402f8109106e29e414a95790e7609d43b785d30ba213f474a8e33953613c45668abf0b6228644f08aa922a6040c07d8101297e1444a0384b1007a1a3457788bf1c661cd2972c2952af2017c08492e5282d50aea1994ad01013eee0098fbaa82f20dc454888b277e1e54429840715ba52bc86194b08ba702242a58dbd0f261e2c16187b50036174c27d9416a5cb017c08482952af222a478fd44d11153a5632883fb02d642dc4eb95a328b136f62a589ce961f42dc9df44e1847e3b6214ac10900be21a439d86350ef236f427086bf052a3a544f08a19158e2aa43788b0f0f9a17545a8924b0e621fa427a883714f2098459c8c470fd62e3c0d4921e961f2b1c3788aa9151628644f086351116110c41b85d514f22d441a18b0f075649e41c4838b0972268c13081031e3d3a5602f81090ef236f427082950d7e4b9214ac6512856149c0e0829489c3017c2708ac71d2a1cec55486f1151628644f088370baa29e45a8864f0a6a56b493c4e9589c22a2c02f8e950f9a20dc53c8ac70de228644f0873b202b1cc47bcc4f709ea49e274ac4e1158e1bc45458dbd02121de402f888b088620dc53c834318da0eac5968a370c422b9c3018a65017a3a52270c10900be20dc7bc95b3230a1384a8694de9ef3017c41b8f792b96206402f87eb0f9a04243bd873b2b662c84328864f02ea05ac2a387890a2a01a480a947eab97017c6de888b23c620627bcc087103136f6ae58ac70de2017c6de8f7915522a2c50c89e102122b3435f877b04ea1cec31a8b0f0baa2d4441b8a7906860eac22295db24f30d0c93c55dba22a001c25c8c3f29524a8480555d7933e1a92ae5c05f1b7a1afc7bc810925cb1dec13a8635106e4b92ae1cb1705be10fa972d2e52b6728345618a8516ae29ca972c6f125c956a60e281cf02a14b96ad49185150e2bcc97255a9aa1a3eaa972c6f1150e27e469c8b7f10a64b9494f543da4fa4324884518590a221542078d38a193004400990c912d53eae9bc935914e93de608487791b7a194430c8819038246126dec10911510a563288619274e17fa084c10900be36f47bc86830d621acc7d587670f5650f4ad482949f57017c3b387692af23eaaac7c7bd18653de60848f791b795366597807e9ef3017c3ef87ab2ac936f6084876700be563c3548dbd111e3d4a6dec05f2b1e1aa408487671b7a3d4e3ef87ab1ef23d4ca6c4fab8d521f7c3d595b30f1936f602f958f02121d9c3b49579101e201c35486b30d621e343c594330a9a56cc9e780110566547c7d58dbcab67552c6de558f80be56ccac78cb6a843194437581c103365082ae0c1c1274d563e084957900be203c39088070f1a1e2c16e820f0a9a563ca8f55b3821255e4ac8805eab4b06ec90f559994fe54d470b8a6cab2f3cec20a927cab231f7c3d593bea86b50d4328557194b219b452e544d8ca218140e593a6a77f481498bc78d01321c82084d3bf0212017c68e9316a87b43f46d081711635347668687e708da4fd468e53178212017c9df943d165e32dc4078807262d50f6084805f277e11b42378af72ab108262a58208a77f4efc02f94158f5a30ca9ecc5e10d222bba9ebcda12a9d4efe0848ad11512017c3ef883714ee4ece22283432703103c88483eb0f2a3c0a9acc3431061370e1d682590686370a9a8c3431062177c2f08b3915de1a446965315aafa27f2972c56105a606647b185e9262949ee08189faa4d3004c00a896aa2430cec998506d95de1cd2752c7351d270e144184d5784be0e2260dca8f171a295a409ca7d26ee2fa2124c08701121f9423a888a821309246d0881302e2017c3ef87b10f5a1e5408492e315ee195435993f50a9a220460d8b8e910311b4706808090270924407805f10261aa49d948139102092402f87ad0f2a042441b881329be44247bd87752bf522061248da1030a017c3d6879502121cec44086830d52355c3ba8e93221253da749ca850de2576a6abd4b7191a27845638a8b15362994a1886f10e164a7c1da833d2542177c2f0821f097a2c02646d10915e22952440c65102d620669ec83fa9027204c3ba9358902753c4afd43fba2421942124c10900be1f7c39d824917760fec4098775026a559434186b30d524fd49548981126e3a921fdc05f0212323412483fb026a1acc95486a90d621a0c7bc87df021e20643ba944d255210ec09a8081277e4d44a8f48198efe) (q (ReplayFast.packedGroup 6 0x149e14a851d116e1df444d886110ba556c1768d250872067c0d186530dd6152c29385cc8efb546445b82950e761df43bb8773199b343c86b8ccd19322a1286bcaa523122b0a3bed51921ae1df2431c89b08f11df645b82950efa1dc45438ac314c2277c525477d8a3a0a543be88992a02218caad885caa0322dca805509953a512c5955501a8060a0ca8048b78a3a0a5439d9519116e1ddc9fed3fd24e2226c6668ac926aa31aa666d509153a2aac56084f1199954263e7922d277229f29fec843150e2b0c37888431f554e2644d9270a5a7568cae948b7852a14744219271113622dc41a90d799ba2ae45608a472a2a29c266ed4811e15326656493551bc629ca45bca8715861bc441a8faa90872264969451d852a20cc14a851d0eda1dacabc8843116e1cec64c9603106a544264cc2950a3a1db442188b7278622dc42182950a3a55e43b6873b27fa538464c8cdd13f22a344e08a3f0f9e442c1d88c430f3e1e747af4cdd8eda22c452883b11669326652a8819a45a299a28ec295116e210ca848c990eee1474b0093888a3b567428e90d70ca2070440c4c99ac0222dc64c8acd158e2a6c9108ad49933210ca8c88b7270e542414a960f19ba2b24a3b8c9899bb33743cb9065220e299a66eccdd159d583eb0188191ed63e92b06c01112d5582e22385d2ac130e846b25367a9c24f0c9c3960926cd5386a708aceac1341944588a5eac0f2b343e78ad4a8ef2b0c3e78ac8a62f021ca3b4843852a20cc421503b84863b62421d03b2c0e4c5c14a8777284e0a5442185fcaa17542c5425151806e020c8a85607a62e22dc3be82952c0e043c26a87cb05d621148e95607916e0a543be861f0bf9580e30d85fca75b004c9d65317a62e58064198294ab1316342b485cca62f542481dc8b7052a20d43b6876b009255e44228843164240ecac48721047649fc2a58547262e01a40428081273a036c0b791f3022202ea98bc7ed262d570625f8a9caa130a54a848833158e22dc56682950e762b543e793b915361ddc45b8ad5052a20d4a8b5509852a542441988b716672b0c5998ac8aa130a544199508aadb4de49b08a33180229d2a84c2952a121ddc37888b7270e33aca8c8faa99d741945558ceb1539546641a8294aa130a544198295116e4e1c378883529ff3c2c8328faaa85b20d453c5269802249a279ac83315193c3e10a8c0a99bb4d8c6f18a7498373cd438448b7852a20cc45b8a8d0ee63c3c52848b7916e0a543b98835245122de14a8833183622dc3b987650ee2337454191718d1e546266ec049050620d4615844b19ba28f45108343207337545964cdd9386393c5384c2b81ca0f543118cdc98370a543b28c1b150a1d943b98a49106a542260dc2950ee240e43b98c2b183627e451f8a7f26ee270453e8a55097e0c341d885f11e5e19d47af4c1b8de21dc460d87731c72227c39d84bf106a343ca168ff30c5245c2615c2950de21dc43b9873b106a53fc5348a3f14fa096461554ff852a1dcc81c8771106a1ceca9686f1113e13c4a7f95c117721f34ab695fb147a300451055fb931a270c512556d87aa18a4ab695c303da1ba2a16c6f10ee61b6c5218a6d2a6a2964a168a2aaadb13c4378941f148649bc536541f86e608545a45039852a1dc481c95010de21dccab688351c9e507aae0c5d529fd55b6ab68b70aa0329fc53e8f831505507e5238a7125cb13c49375039852a1d947ca4f838d1e317a45bc6510c36507cae086008ba314fc32744e18f8e217214ac5d12af20a54544805f116e1384a8048b78ba255e414a805f116e1fa43f5955916421944327817502d6151c4c5806904723b6245bc29515a22a2402f8b2115ee1944327854722121e54b0045d19f06174402f88b72071461e59092e4a0730a542e8805f02122b2c5448a6308120cf456287eb0fd255640d487cd0de2285439d8b210ca205d44c581f7106e29dc9d58445230e410c81c55f9819a45fa2e8c05f0c9e151c7c1865115ee2c84084877b052a11e4b008af910b605bc4c585d1033a08cc1bc45d1852a017c7c18795151220dc53b85d1154e2b1450a89dd0e76298c9d5840906861bc4afd95f90e1157ee61c80c52bf55806a2c942b2ab157ee61c80cd1a9557e62f783609f070a54562810915962b443cb8f82abef090c39055ef94ea270c52555e784820e02aedca8314d2325c5134cb99392280465c8a6c9e6f0f045114295852a042479b877b0f6655e43908c49138e1e442a395cb9f321944adac2e9033e01a2719ca87147e0ca471955ad9e762fc493e4f37852a3cdcabc84e18f66138439082411f3210e40cf8650aae3224423c54f781460bca79bc05f1e6e0a5443c8478916f21e493842f38916123417981ab116d51fe2a3878aa89b1584ada4f618de2297a79bc05f052a3d8414a85d11e6e343c9c1944d0ca205547c88a5f23122962a26d383287211148c48a72a82f11148dc5383950a462453f4f618ca22c8457b864f0a8e574c57c878702d605bc589801304ca4e0a79bc83700bd2fe611e94468ba3194440c8b210c9e05ac2a38af928b10a5602f94170fd61f342e8829517f236dcabc873b106e3d8479b93b50e420b7411c8b0725c93d8600a927d0022004c8dc8f61126e0eb41a182591b862ca437c845708b21cdca1f838ca82f017c2e8829517f25134a0b94f6a89b) (ReplayFast.packedGroup 6 0x2f9491e8bf106c219d416a80c51e9622aab16c7ab2a9d4d9eb1687ef052a0cf42048b33076a3ccc4f08a190baa2fc41b08ebd042a03145f38bb5158d2f9e39f8e2d25423a746a54b339e662b424dbcaa7155228045508a59076a103c19e885317ca40241af83610ce20b5445d88cb11f623a447695d501a226560518f6890c70f249b3899510c62aa441b8b32932b29fca6f9377144e2f9c52a486390c62af455f8a5d263e26dc5174863932a218cb16ca65199b19b4a784863867a218a4caca371e66288a431c9950812447c56843c98792218c66656139aa6424a8afc7b30e36457c38e4ccd999a20ccb09962d106a583c5418a690f9e530ab16ca872c4b4d8c6f4522f8f661c6c257922f245a29fc5138b7314a958862048c7eac1f54ec9ca522fa6f62a1a666c8332c260f2414a8ccd2c46588414a83c9199a588cb09960f245d588e3d98c490e3948be4198a39106a58945464ccd90660f24b0982952806588cb158ccd0f6648ba666c8332c262b3c14a83c92c4658ac54e8747106a3332b15d60f0f661c6c38e962989ae572ab07c62b0c9e31bcb07402389ce008ab13ca8d14725896af78a7aac472aac8208a8cac432aacb108acea6f7112c9bd504194724104533562195922b04b0bccfd1539584e02e83c8aa331ef442e551591ea05829b3d36715555106a20874f0e8e292aa20ca970e9229029b3ca6715aa2a34a8a8a38a3ab0904a234c218bc23082424c23b23a90f2614a884907922a2c55485d526ce20cc56a94412c0e32f2a20c89f2c3620d4b0e8a9b14f232d451b53678792584c41994f89f574d9c7da48198c52585a1e4c8350792212440c88332c423eac9c0d44115193eae14a83c91092206441996212a323c2c9c0882d245a3eaa9c0c44b197a1f349c05621852a586ca7f50978896103c245910910de0c6c3ca9096ac3b18a41ea884a903320d440c4bd195562f4451c4819ac2620cc42483c9103227e44e08a8d14aa29a41e6c45107992066b0e881914c15876b0e844b245a276450883cd14e9587614a961d17a2354c08d8f0b147244243ca871b0e3a08d411f806924fe19440f693c71ace4ce46b1561f944a26c44f483ccac3b28044e48aab14b229b4a1c83cca8bb1baca2e8652ac272124b0983c89f6b1eac38d871d278e3ed2b09c2952c36584ab0bc3d71095584e3d593671aa61c6c38e84dd138e2c1aafdc39f0752288aab6c21506f54106204833d208154661e991d0a9ff1eac38d871d278e090c11d927ea8c745b48b753678f5648be38d871d278e08fc11a927e97a32dcc5e89106968708ec5a1515fa78e3feea4d951899d7537ca784c1b834e07140f94be3888a2892599d43914da28ac1d48aa11eee28aa1e4c3c91552212414a883315aa457c563889f2c363fec54d43cd873e2f721e4c849079a0f2472f862914622a141a193af0752585a1e4cbe310920f2444a8b3287932f8c14a884b183620cc1e44c1b873a2a14539950b06864ebc1eb95fa879b2f8c1e68833270d0f3641a86f1079a48bc5f1884926ce22546758acf14ea510c54b840f068612fc3a08c1aa6cf0f345f18849052a518c3149366a8c755b483288332c250f3641a83cd10922f8c14a9463112a53fca7dc64f0ca210f499c94faa9ff1bc4a7f54fb8c4a010c6af86e30a65518e1e688490c4a2f8c14a936790960f5c1ea883326cd0f3641a946287930f341e49366a8c753ec3788be328c60f4c7d5883320ca3c2aa31c83328c553ee424862517c60a54425889529f6518ab07c43d0a5212ac2ca84fea8c744243cb8acf146629d48ae8a60a45f2f8c55194632c1d38e627385a30a512f8e41a884917c60e7471c8a8526ee29a4b0e83d507ae2954687922f147d58765138cb514fa586e31296189c732f8c71c8a73088a0d0cb0d83d713862922b0dc39d2bf5585e31495fb965a28c271cc84917c6585c3788e390baa57ec1ea8d0f106157eeafd9619913e1724372561790922f8c71c86250c5257ee8c48d0f06860f4c53595fb147938e653f8aa32c2e29fcb008aa314fe0f541eb8e38ac2f0f241e68e3897c7212414a8be326ee227c425862514fa18a45138cb52c2b20d45344be3906a2f8ab09d44b269d584665a8a7aac1f20cc5554be390920a5444f884b0c521894b008be314e628c4ab58a9497c7212414a889f109618a45f19600abdf1114af74be3913e212c3148be329f753ec3284be38de2227c42586291a1e20cc5f1943714a52f8e5f1839f14f628944fa89bd089656d25f1c40f17c628e44d889e908962f72b00ca2b287229b4af7c34307522cb2424c833109147a655f8ab923d22b02adac3b317b921264248a8315822afc20788350ca229c40aa8d30a9f703ac1ba8377274256d286bc2e900d12126a7d8849106a57ba424c8351092435c546484996e22122af7c66d283a568e5e18aaa9ff71bc425f874127723fcc38487cd1ff503ae05b819d01d5556e4178b3706e9546604c8790aa2b0cf44ca5511951a540653494e197862a0a86bcb7115a921265e18a688a3b393c5554295852a14742938d0b1092180432885fd033a2be40874527852a20cc2934cfd89e233f23bed5ef150d149e14a851d0a4e1df445bc89b1cfd1df628e82950a4e13863b2876d0ed61cec27094e128061f3c1418a7d150613c4347900e89c320f443084e12125))))) (q (q (q (ReplayFast.packedGroup 6 0x593478394f889c30f245338a591f560a0c7b084e122be4dec917484387921a0c41993fd10862f4441a91eb1e0e39c29feca591f5654647b04cdd99ba4c6e41a83c90d0620cc6f28a8c99bb20d441983c90d0633748f5cac11bc629c2762c4e12c4533768f5851d07923b1498d88330d063374acf51eb8a3a0f24762931b1066556c8f593fd07a60f246ef84e10482212413982a122460dca9fec51d07923b1498d88332ab647ac341959f2c624ff43a3922d153958c69bd922d2c4d567eab98aceaab71a0c9ea51eb906647aaa6eca31164e29caa0ec83118ae556a98dc3c90d0620cc98d884327ab567c533531b906a47ae89391eb157e2df456a51eb8db60d0c7fcd41d16e13eae7fc8a5c9d8b594c1e44bd195563b141e4451d971a14745e886a915121a0c9ea4bd1971a2f443788ac515122a9c28e90971f562af4b278ad097a32e3455e8aa71512147484b8f3315a22f447d5c7b310f62172675cfa9234e184412f89fa97cf0f2c98d4bd1971a2a9c55e8a890a3a18d484b8f3315a250543418ee12c622f9a5c6c51d0d0633ac35586a70d522e345e8927d0de22a14546834f2cd659a47d54bd18d521a0c5e8889b10ba2eec3788ed10f661bc48f54bd18d061aa45e88de92cae59227d5d6711f565372b38cfab15912f4637886830d521aac6f48bd0acdf05bc0d34bd18c4a2b54564876b17a220d4785811b1ad2010c36e91f2acd31eac5eb4b8d8a3a33ac35486a70d561a0c5c6927d151a29fc1a796691136217443082ed0872068cb36879511362a34312909f0dde2a1c2d187cf0f662a1439e87f8acd359a4b36cc5f14f959a6b34966b98d62a1ab34ca8b2b2a2f5a1ecc84b106a0f6284fc625213d2e3628e8ceb0d521a0c5c69648accf046c4254bd7913e1dc42e48bd6ac8b0cc4b22566595aa598e6358accacc31f3c5194fab8eca3eaab2fc7b31e12597604c878cacb731ac560564f869e333205ac0b51471410600880152c9d33ae28e868319d641045438833151a20d43e7928314d1596641b8a68a083147467596530d060d3c419828320824dec6f4965798be2a729bdc62b00861ddc70886bb03a2071c6af5041869e4104916937aacab004400a80131301594e34188332c91593e00989ae99d71474675964f00ba2a2ab28c7ab2409593e28e8ceb0d0620cc02e8e70aa332264a8c564b963e352a675c84d069e33ac34188332c963cccb26cde91581592e34196499bd22aaab22c7731041149e931872d0c2914761e48527069e1474b2286f1158a3c247cc8d252b9514761e4964515a20f243788a89154e277450a851d159648f437c86f70de2400c204833d17ca19d4b23451d87922b14544851d0a4e1eac9df8ce915a536ce31385c91b65591e46588cf115a242c062836106ca0ec411553bf8f56225c3ef888b103e1e2c9df85c9278d59161e48aa7171a2a22b21c4491f215906066866f0be558fe716963b119a3abcb1ec0cd0be558ee3cd8227168d14761e48a89069e14722e9c82b0ba526263a18988a393400c8e44cbb8e9632ea9cac869272952b60ba94aca0ef226c83b512b812244aa973c5d725cd4d0e1c5810302024d0a4cec743133908463cd821091b3162446c4c379c8630da80bce43202d4ee63a993b8a63b0ecc98e507d812a41f2b1cc0152911370e3a68dc29b5336a403451b3812646ca8a8c03122a158de03192e2a95b36d4a5650778c3641da7dcc73d1f711ae600a86b89def1e1c77b529384b24a4a00fc2c1003d58d639f925a88230d3c208425d8df20972864c015219156fe3a195be8273019c09c5313a626053287bc75321ed4a0600992809d2f196474b4e6586763992a9dc3b5118942ee1f190ba91031fac44053f5a7ea2cbaa5cc1712971516e19e945aa5b71abc96d4f8f87723e3a893c3e32a7512a62549126ac6723344658aeb04ba22b2a57cfed09893c9e3cd80031eb217bc348808d1e4e111c19087ff0d8a1242771c2cd05aa2ffc36288009a9f112477148638122024c249451d90c614741e48295154e2af45319097067a1024b198fb3295e1bc46a78ac4ac67298cb18c837275558be348960b83ba1b2a12ec7d304ba1ccaa57c409067a18d45f38d4f8f66353c38e4be79596102419e8aa7142a277456c8ac517ce03141b0517f8fa6211c3994be788120cf42ea83611a06089c10f917f17ce1e646a54be7919625044568b3389ea26da582c7d115d526de25286110d1a14e228ec9b707922ccc28e8be7157e27445048a5d263e2aec20783b50db6441c86983610dee1be43ce8b0497cf14745f38ff99e0e29925f3c635067a10241da8f3313c228641b08ebf1dca03142ea833d0db61bdc37c88b511f60584b058f908a3b2aa452c851d076a20dca574b33954e2af45998a6290c70f2414a87ef10c650543d68ff913f22a2453f8a8326ee2954546868f076a38c43088ee109ee4d9c5f3833f06822df422a89fa97cf27044fc884d17ce2a1438e82151fe12f9e5f392a1000603fc77a536788a61f6c43a4ff98792218ca0a87ad052a425c28e8ff914ba33a45604ff99ff22fc410a8b8d19d21bc438e8ac88a3b1474550509795a6536c6f4486387920a544db886310d2228c7278abd157e29741da9096936f33ac545486390c604541e48635136e4d9c55e8abf13a2282452e931f076a103c88386db0dee) (ReplayFast.packedGroup 6 0x13843aa858f102a21d446f8b0914ce2b3c3b2873896131a3c7998bc11ca1237e41d84e10eaa163c40a87cd1d8a1754b03936b0eca36946ee87ab2c5a43f438e8ae90f1a2e3c26e89c7106a30a453c937b164e28da43ac7ef0fa61f443e7960714ce19b450e89e52c5e4374575879f0f3a3ecc46648158f9a1ecc40a878b0f1a4f1c15c82c1163920563d991ea8b1f1d542c78a5d1076138440a8ac11a122afc6da8af0902b2c2443747398cda2f7a2c7c83310ea163c762873909e23e0c5288e870e9e096439b47399d8a1d5439c88152672530c33690dd153a1e543b588de8e73163c3aa883b09c21ce440a94c314a21d24a618a51153a310c3ca91eb8ed6452638d84d72581405e4a387a88b1f20cc2c748c9889a0c84248458f8b1e21d6533868f10ea1144728458f8eaa3b1480b858f106623225efc8df0f2a437246fc8df0e3523263a3873911923ccc99c48df895e45ba464c5d523d62fa239cd519159e4d8ca4f88748b1f20cc76287550b1e2f7c8a482750df647ac5f6866b16e61754b2081e50766032c721812b0082232445f88c1000e13d437b88df119a1ce420d884704c5163e762858f0ea9405e7629017106652caa1fc5b1287d52ce7c1883514f62874278940d0e6e317ca9e8d40a02f1d5476290171066163e2c7881598623a1a2c7c37d29861db42ea8a9d0c56205456a95190b1d2056426916f095e2052a1fd1990ffd4ce656a936b2505405e4198bdf17da2dcc33581e50766032c13a86fb281a23240954bdf94721a3c94190168b1f163c25785f5017a4ce22c7c04320b214cc2c78bdf0b9d503627a957aa6730f5c021937b0c56194499c814ea3d71a3c74348c9808223242625017906a28927a8c8ad127252ba6dac795110236d49c48eaa9da711344fd4e5f82e210126eec7651f7d20563b6862b1ad2010c4528533102a1c6a684c88d257531863ce8ed28eab3774a1f875513e226e452c8a5d14be29845338f2b0d1e50323aacddd287e1d54564935528ee4a0c72f41e183c21b2a61bc8352ae51d566ee943f0eaa2b049ca8b0988a247aa3aacc371ea21754a1f9017203e318468485d5203e287452887550d1a1a4458487d315d631c43cc879b0fe23abca47d4f511992c2619483b10e7a31c43ff87950d8a463a3aac5d50e7a407c7708b090fa61f4463887552c761fc4466948f0d9d2c2677086f10baa1cf480f8c711daa18443cd84f5119620c48348b0898c33d442ea8c37203e50fc6308d092c2d31867a885d5186e407c6ee943f202e52cc6308d098d1e1f3c77094b71fed318651c8c6101f63a1a61bcf51287e405c6ee8c3714960ec455d93631dc22844567884d293e31c490a8e9d0abe15946844c379bba50fc7a88abb26c63b842ea8c3726c2184261bcddd287e4d8c567936713b22aec80b8501293e21d43ec94b3146607946dc8fa1083630daa59c77726f658aaa4fc83512f13d466ee943f15422aac55287cf0d1e3d42a33c33b08a20e7c9a14f51a5063d42a1fd017107613844468e3b9c762172a16c3210ff5405e6ee901714be299453090651066299a80bcddd106647a480b8aa913c22864b038ac7159a2b549b5940d9dc23fda9fecb8f271311bc9c94b1ba7124e4c9348881910205e458d539382ee326c98d538988da4e5c23780152c194c6e04286b329b248be2a6954091031fac15f88810a9a1e4a8e1c46d2725469627a84c29fef175439e861109ee46949b38d4711ae3fdc4655017a3d2405c799949ea02f47a45558ac9159e19b420f91469bbb20ec2708ddd1132470a6eecddd107613842a5865502e24f5a6eec83b09c220cc80b86bb039a07440e98c9b1f4a15346ee8da3211a302405d50179066405c52e8a671786394280bc8331076138480b8ad526d650b42288b2f1642269443a87cd2c6e37d280bcec51066405c79989d114120f348f5c83514e142f6438886d08861f347064ec5906620d476250178fde2b247438aab1582107c336944b143a279461c8fb32c5e216485c90170f42232c34688d704c211348d3501798be1b242af8d27202d425eafc835e9f570cec36d4f078a9a0b0403f4ec59542568c5364e61a8ce29e2671c103287d3376a4f8aaa87930f243548cdd14aa2a3467186832cd5338e1e48ec507921aa453f86a70d064e2454593872cda1dc47384cdd99ba338c1e486831bd23982762c6a70eca53fc738c89f0c4a172442591c723d939861e486a9106a3c2c6b1c3d30eda4742671ccdd07921aa43418ce30de23982671cce307921aa434188350baa449c438935914f5338e9c483c90d561a9c82086a915562aa4a4f9109113e1f8c3ca9645106a503266ec3c90d52299c3418de31ca12f463368ce322dd14763b791d089c31384544851d212d210e1208849060f0aa4152830704e51476270851d14c6210c5688cdd0d0620dc54494b3151229dc5e883d1193357bc51a4bd194ee2a245e895ef193228d266ec83709c22a9c28e8a631512210c5688c5f153249c42ea8a77164e28d49fb8a4d19ba1ac4359887f1ac6035c0708af9286604d44c54d6387a24ccc21b9093217a151c6b193390ca9337655385d5164e28d41e885d5164e28d45e88c9981c22be4b09886497a3584c1ba484389c22a9c5448f071579138698d8cdd0de21474421883309c22f44762883519312f461e4868317a2)) (q (ReplayFast.packedGroup 6 0x1b926b6c107245e2f5634186a70d56595462f9040973b0c4409c801f020e227c5ea88351a4234244d387cd245e2e745c64bd58622007c0838139113e18a441a8bd51a4330a423e4bd597aa342619a82db05ca0ff25eac9a70f9a48bc5c685c10dc92e36aee945524d1269eafe88208623007c083889f0ee620d440c8047134e1a0c35386ab2a0a0cc418883d310960a9c3698315104d0c4600f8107256a227c41a87731032269c34186a70d56541419880470622110c7b9933b2c8a0a9c3ca839d29462e345548af114b12e365c687c12182587c5114311a56a227c188424b85d6092a188c3310ee60c44b228d7917aa455a4d3c107003e227c3b98819008e269c1988d0907a60a9c1548265047a2cbcad14d09803e269c1988085020e227c3b98819008e20d46848f732676591415182eb25c5342600f89a7020e227c3b98819008e4ad41988773062259146bc865117ab05c403491eb2aa90c4604280890622285c20283fd054605c4aa249a7820e007c44f8773103204e45ea83d318522cbc690823d046652744b589af1302269c6844bd5820e007c44f8773103220d4614959f173b1704a2e4b8d94f227d44de8bdd14a5046e08d8a668f8350645324139820e007c44f8765106a2e3435386ab2be23ed4ab58d6d02723dcc184830f173a20843e091ae8273584c0b880eb174604e403485c717aa2e72b09c3ff080a475c1828b9c9adb1aac3b2889f07b21b4c6b68f732c1b0c244134fb5abe2041c00f8765113e58747da4d6da56a58340b88b452a8a35b2b06c405057619549e38e8aabe3007c0838835171a1aac353889f0eca206402388432b3e1eac87e545d8dd652343284b8d820e007c5c6945c85632cbc15d82b12b47527404049a7a3ae10b42e389a6aad7595482091b92ad646aaacfd30d237246acabdd15d1e75517644f8ddd0f564f1caf884dd0b8e1b94314945c971b377491793c72719007e083883b003e0f265c683c89cfb2a145468a8720ca2a2a00fc835003e1a0cab9944b1cf9554644d8e3aaa1f36bc51c4c4191364aea38fc71f0e3615b4034498386763102401ca3320ca28c22b8cb21165e543c4018652803f041c2b88c2913062cbc32794c725c655ec009801f239a0ba4aa84983906a30a40838571130611f49028fdb8f6e4b8a4c1ce51165e5734af28b211306326c0b890b72a8a3f6a4c1c97f134a26b40138937079a260aabdcb212a3555867d1848c8e3f1c7c175871aaab7398453d522fa45e05dc5978c9b00fd48be0428087245d15c644d886110ba10cc95f857116761bac37295250c5207baaa0c0eb06f14c6e043931aaa7b2b3c3cb8ac8aa57299c5328f2d9e5a297aa94c9d5141a2c32a8cc33104d20a9aa83d507150553fe5328a4f209e29e2a7ac829103e0c2c19a536d95522b1c54d84bf26d953664a985b4a9872e8c38d54b38a6214bc2b785cea83f28fc542902514d14b4e3788b470e1a1e5425792d290871db41e98842a7e701ec97b53ef873e0e9c51d536f90ca15d495f533d873e2fea99cc30b054d47ae1768440a1bb544c40186549a131bc43a0941e93372b24a3b8c30900705c485b458f868e22ca083c83b09c2163c401880b1066041a405c2c126f64cf43f0801302ee100c40591d6820f163c4018d091076138441a937b2672266c0bc93cb21ba041c9b791eb16614dbe8ec854724014ce641d84e10b1e200c9bd883507a604dc4cd93cb26724dbc8ec87af0a8e54a299cc179020e4ce41b78da325c54ce60bc80bb1bda2cba083c0d7020e02ea4cdc83b09c2163c401937b106a4ce44cd5393978629b29bdc7e3057e4cf299cc54d0b1e200c41d84e11f4a005423e956127ad200e4198802a41f22040099397272547ae0bc91d706d6151c05d8ded0cad4376acd824705d2483a401cd09107613842c790dd0582200c10991eb106a09c418983151a7547ae41d84e126de10ac21691eb162d200e41d84e10b1e342486e82c1046608dc40191af0ada2d048f5cde125c5473ea8b8ad4a1bb20ec270858f106a43748f591cf06e60de41ea80eb08060ffc15f91f508f9473e8eb842b0a8e473ca8d8179167e195c81094d2a3d720ec27091eb048e566c17582e928220ff28f5c83b09c208f48e7951b02f22cfc97190210d76534c6d1854723ad2cfe59f87caa39f15348e787cb0ae62c847d28def0d75473e2a69512a1bb10bc93890dd22c321041b950dda1ba091c175941125c1437611e8ba70f7236a27c1c6b329b13c1e3df8d3e9a1320cc6844ec580c6090c5a24d09907613842c788351a121d946ee87ab21fa1c7411d8ec52bca475c9f7847d1b465362762c54709a248044cdc99b135a2f0c4c14d098b1e20ec2708d63106a342472895e508863ae47838ec527e62a92783d39515813b162ea8ec50d1e530c59396609d8b2b3c51c8e5d14a13ae61ea8db49ca31ed42a395129b6b475c8ec8375048603840344d0994e229ec5efc68f2ae52f163da91ae963b1ecc5d34b098e42043c38e47558e8e458239cc48b0922101c3638bc510c9163e3aa883b09c2163c39c8b0910662b02584c7cd0f9e3ae455d87ab2c5a1c7487e878b0f1a3aac16e81771e0e4cfc6148da303a254aa39cc8330e71237e72186c90afe21d68e787dc902b107c3e9886321ba1fcc3f8879f0f3a122c36488cd203e3dba39ccec51076) (q (ReplayFast.packedGroup 6 0x1a43ca8ee728ea1452a8dc7eb24fa4e8c79d549d8d521acc35886831102483c7da8eab0022595479d8b8f126e009c00e874b09e234b41da827b19da16c463380a1032e19c480786111fce1f44367882b03ba5272a87c87b1cfe21744308af9033e06947a08654aa0b0694a0b55038e964c54a7fd3db20db1d2c2788d2d1fce2fa4285900f015a040c415857f20d94f6e9ed8a74a9f71d143a58a96a9ef2a543a58bb8a98713c407d8c0120ba3664415882f0bc21f4439a8b2d2947113c577549da1a658caa3dc6eb0c3a5232a30c333047a0aa2647d109191e2d2aa2eca6527462a2aa2ac2390e39506639f874b1529505e5b5806910ca0ba438e471f8c0a17f4a22863301c61c7aa08c6050bfa18cc07194c2a7e70ccc15482eb10450aee00982bb272e0ff29f5c3d123a14e8e19e840928f54dee8548860a6db2b1c53290f1149d4cee3ae8a948ea71d4c5625339959a310c527531babde29e2926cac515a229345448a772c12298a904cd1b14e1480661090049f0733c47c151f3a41217f28e7c7570eb229025f1cbe3144d46be0f28a3098cb3194566518b96de47ca8acc1e5144d437685094b29f6b1ac435980149f0730844654f2da636220479d8e8b8d621fa41044e71802200540184b6fab7a07c24bfc8811f0625fc79d817916dd397e008801500393946465821f184136c637892e49af307eca7b4d6da82e49f26b0d5dd2372270c93e4d21a7e6285c99c4cd781b2180a620ca8b14f211146204c65946629d455d8d2f150d31065458abf146e3c445324c299ed61e4a5eac3d324692e965188a732bde2a12005c00b0bf92dbe3588b6e973b4b94278882b1801200e5438e1714e91b8e9ce81f08ae3114453c43c994be0c665398daf14610c5615c87b10f190c4e52f833b14e50c4626b92be803f20cc00f429b913e1dcc40c427180ce4b8a00fc1071076007c1e4426f900628da00fc107003e1894137877104e239c4353961884e3041c00f826f0ee2227c41a85c904e2586c3558f732c1a11f2138c107003e18941378771113e20d442585c90622586c35391ed04e20f640a1909e84e31dc46b4829b2b3e1f8c413426f84e220d413781072aa20c4c18c831523ae1f2c031947d17390c562a395251ee611f418787928627394418c87b7235e0afc3c3952508f909be41a831304e20c541378407085e475c8e785710dbb1e5442945718a8e4804aef81352a350c561388e512bc90c4e1388107003e18943bb883507a6212c6b1889b062a0c6436e831706120c4c18782a10f2608f42a387ca86334814a08847d0d564b8a18ac271003e20d408386251ac61ddc1e9884b1136556caf280670b86151c97194c729a61a0c2b9852909ce2f04a25861084e3041c00f8271106a0c542b886e3088655444c193eb2ae60c645d2886f15e23caa5d2c7952409269e1e68a6086331a0c69043158dc620d41388443003e041c18a83190f811b8e41a82710886041c37189a7171b29ec5338c0d14a1269e22186dd240a1edcaba8870930753fc56a47c194f6543c53346e3820e09c42218835003e15c43719205216e05c4328868310e2528a371c10704e220d436ec47d0d731aac61445718c4a010c1eb95a908fa022435c42b18e92310a138c2b1106a09c4083801f062a3374aad857115aa299c51c841f130515c6083801f04e20c5441a82b10633556c18c880308a236bc796427184e2021404488350562007c08385710d72473c9f595730d060afc1fe8b2f1642020436e8df71c191ae63128777008620641eb91ed0dc647ca2b8d551020d0c6622887c084e3041c00f8271062a0ac418886b90d4e152c59783192a36354464d8bd523b50c6608386a7164109c641a82b1003e041caa8955b063209c48e793eb08a20c4435c86a7165e15c46a882c10dba084a2b8c5bd0d4e546c27c8cd71b610c660838777008620641eb92f729f6518413943158c4a226c4308433257e170c83a42b1820e007c3b58c4106320ac4042831486330ac415f83190ae22e9404045718a9a437218cd24d1c190ac6083883505620c442b8959e8563041c620801f0ed60ac41888319062b022415f8811062a269c5d28b8c934f269c6a84b8d9d16133404049a78dba4e6218cc8350622531c18c45718d4e152c2b846dd938e397caa24319802a004c986801122b246e2188c6ab245d0ac641a876b020e1894021881907ae0ac404291f30dba2cbc08980ee85634bdc13982351ac2448c154401f820e20ec00f83c882730aac18c401f803e04e49bd8b8c84df0ffc1fe817102f2566ca814139971a007c3f18b8d0622007c08392b5027209bc158844308ce4db49e68c6490230afc69d42b1971a007c15f878d1cbe3682137cb8d003e041c44f826f05620c3c4d388110f19269eafe930a856309bc5c6808909fa007c0838139165e35b49d18d7884df2e34188801f020e227c1378309134d09be0838d6d0b8e20d495a889f056219440b88069065e208418c91eb1ac209ba6bcce0d13a602026b6c89f1af12f560b891ea973b0baca9b4b8d820e2f5441a8d21020e007c09c831117aa2e743e6922f106a1f845c64b9d820e007c09c831117aa2e7439d8d6d1a123ed2632cac914f6299c528841f27de0cec6324fb5820e3ed42d185c124d259548c590409f6b041c5ea889f2bfa20926bcd45d0c52) (ReplayFast.packedGroup 6 0x21a498a8457152e29f45ab8a6a92c303ec1d7905f24cd115e31a8e51191e1bec98a93db08ae2aec543936120da402428586c10b56215442884171f9d115e84d8ccf0686400c98a89d127f241b42be85ad0d4a25844b3895f119a22f48e48419031a115c1f6509b999e2a0a7c3c1750cad394698a8e5113b22aec5439361158629d45ca86f106864d4412c825f10623e1c84d8c21227d39462f38e51293a400c55c84f10f2e321487b885308323d8a8b2d6550022004c755801509e200742d894fb1ea73d4c2854e8d906614541048d97052a3a34a7d8c8f297d3a36b1194272a95365e1048fad0a2a4b8c033842b2b9a51f423794fb1d16483c00a801d0a2a4b8c21580672b9a11bc74596551d5616c441984f11b2d323e257954a8eab16c489487550de24cd476a873105ea232c27788d698c33b7455c471fa20e1e543c58b210ca2151ca2c42098a2a082474691bb29f61f3431a93150e3e2a5c54d8a9314ae29f480691e508122fc4804833d11ea23b432895d502aa3da238fc515041246eca7d9315191e06a43e6829522ca1c7c88487951642193c328854702d605d4034807f106e515476e95b28e3f2a0c4e08a8714aa1c7c630868d1b2650fa8b2c51504123a3441991bb29f61f345328a8b106e29e419e9011088a4592647c5151f5a082474691bb0fd20a5493e8b8f1e760ed48838c8f219146ee1048e8d106622a47d68515106e222c8f184749d1b145414a84790ca22c843278e8d0a8e0aee0b58af910f25162104cfad29f608243e687e9241e4e24796801513ae004413d80272caa3aac98a9011281a32ec3469276841320cc28a92e322e622a40319565111647ac85b82e705d611bc10482bb0ef239c403d82a3269945ce3dd95269f5b20cc3f58515010a220414a8fad1d1a22a4a8d888b240a1e548b991091ca145ce042851511020a5474694fb1ea652fa7d6c83329f64c5428a8881052a1fac0428e8d115220dca8d888b15b6343c22192050f2a3eb48b29109296227045438a552a761a4434684f10b6230b442891990ac2142a8b2d4fb262a278455f94bf1ef629e434684af1d2a49dc2598ac69f5b14540428881052a3a34a8d88372a063d4e25783fa9d1b0feca1384db2b963c22728d4fb1506527454349818556530238fca8313822a1c52a8e8d09e234b48078be91fce3eb42d887d1105617843679137035a58ca2d2c82f07d9145641986b10d5214543ef81090b4a34348b28d1d282a2b44359871f2a9612bc4c081351ca221ec7a94e519ed6137c3c7856f28d91c7e0849165153213c454484fd14c6394438f516595321d3c3a08a4d158a0cc43d58e89104539462578a990212260428585a31046274e182878c93031e543d5916515891c7e19e8a99142a27744e99411158a1bc43a0883123e646ec3ca8da1030a1c2c1138e508b4b20cc28a86b102121c7c25785a50d661a0c68f89812caa4c548f84d1fa8321d2c3a687ab210e29024c0c9810e9645ca4c0c6830d6620cc3548515282a1c7c25785a52796347c9008a7d22121e54954898101be18043199537106e54b28b9c6a910661a0ca5b86b30a2a505438f84af0b4a4f2c68f87df02124804a8787952552020406f868309e234b428580f10b4602ec411864d22e5543e884906d2cb14f2e50c8a9b20da501a68fc8330d52145435887df0212153409a8fb50f26347c182887b104d4e2e8848a84a4031acc35886831102483c9e58fb52caa24dc8f8d06d13af20dc8dc45a58e3e12bc35886a90a2a20cc08494150fde13f435986830bce48044eb85a527163aac93e80112caa004c79d9597126e009c3a584f11a5a0ed419e885306c202846788b9117e2142c7f38e8d05aa1b1c7a591f0a71718d4178950f13fa2a4c52b8a7d076a102419e8c8d1a9e33c49c58bf106c219c416a8f5911a622ec48f88fb05920584a2d550f8fbe18d43a58c8d2a1e1e543a584f10a16168ca78882325da213c363831b1c3e124aa87d31515062974afa93f917e20ed42ae8f9705aa3d8a2d2ca1913c22afc54d8b8f15162994836874b09e234b417883b508120cf41b08d4f0142142c28785a50232341a4ebc13513ae53fe3ca945d991a4a7c56352018d521acc358868311023ed4900471f8d621aa428a8833282a13f4359868313a6552c90084fd13a61c7c54d9655191a1e548f9d2a923e51c7e084871f28324c5427e89d328ba32343ca92a923e63aac93e80111e7649a4ad690091d1a009c5f4906b1ca147ce8f98080a8db0c1441151f3a3e61812900c881241e3aac00896551e762e3c13d8937004e1d2c27883b5083e0d7c5f4882b10a61cd416a81f92401145641986a90d6213f428a8a991a1a2af456588810fd613c43a385b11512144428584af28da20dca5a82752a9629dc1a1844515a228545318be5275619c43399003119a23041c580fb007951b630285fd13a65114319854701b2038c0408af928d9145635488330a2a552c257950f2a4a546c3a58683262a20dca7f553781ca4ec464393a10482137aa92c8330d521acc3588881241e3ed475580112caa00743a5949d89e216c46cbcd772a95145628a950f0d525274a8d8683095e20dca81451590661aa428a8d96aa372a5c54d89fd14fa2d5c41b8a6a8a2b1ac427e89d30d6620cca87949d16d2151ca8d88370c0a517406c80e3191a)))) (q (q (ReplayFast.packedGroup 6 0x4b2c3f5878d0f2a348264cc17503b613547f480690c4220cc26c82bb006a132c25782e5052a3262172c881241e2c6c1729558857705d40ed803509aa132c23c86510576358276ccd030a2a089451e95ef1441358601a865103b605d426a84d9095e20cc0bd81711fd2067c4328795106e34864c58521a53e14563bd8a5e82f701a48b9817a806b20cc0ed84af02ea136426580350a421acc35885150fd60204a19879528ba262a64cd0dd0062010c0098837249a53fca3a498b9596338456245218d661ac4440920f16363434172d487171d00d6419817503b6136435986b1095e3c7c76c8521106e0f7464c86010a4600d43f58d211ac100d625784d91932180429183dd09aa132c4c5806915f22194a1982e505d200d4040829f1ac132668d18ba510ca1e5464c498b8996136425785fb0a462b641ee8eed15962b144c5943320e71e546704eed9a1e2b6c77691ab1ada2cb48dc4eed95b6343c0f98081057a50cc3c987950c9a069c2038eed042a2f4c8d0929f0ef53bb6388835f14bd14860ed8ed902ea148430091a310f6218264cd29f19313b660ba84cb0d661ac43108fe915f22174087887f21ba50cc0184e8b842a43e24b0ce8b27120042209cd0f159a286455f8ac7151628dc5328a7912c23b541dd84129d4f28dc5328a79077641ca64bca85158e1054a4941db83b605d44198af71642193c328854718de3bb49de95851d4e181403480bd20da325c1fd807f046e0adc14a84ff106e3b649bf82130a5a093c14991d325de1f345d293351931325e4198177192e5562836c085110205ea776c1db1dda05d27d6cab9150a28c45398f5392c240325cbd3ab15b6298a28ac6b30d622e3c93e8f3b2192441a0edc1db1f5a05d425093bd2b0a3a9c30294450a9a151c6378b9700d240ec35986b102ea20cc28a8f2d287a2e3a796c081056654ba22cc45912c1381e03280631b821f2c2a6948a8c1b1dbc96c44a1906e076c30280bd02ea17f431088331ea5076e35986b10d0620cc440920f1a1a3ed40088eab126e220490789d702ea128479693bd03b60ebc8d544a19102275c0ba83a503b717f43028621017a46ac5938e07192a1784250860d09ee076c5774fad82ea20cc2fe86050c423c7ca2285471f5a561457c95d29f5b02f441b8f539ea632665448c9914ed3d4e56d95db274629745118d5314a53c7e43d8e3a9ddb3bb47864e9584761c82728c46d2aa9354e0f283a91929325e75591ab13ae0ebc64b4b97895637aa454c5610ab61b223bdca73275e0c6228ac77b008a14b2104c275256d05d645481750fbe2e5c1048515106619446a9889715ee2c848b28f1f2ab2509c3d5942a915305d43ef8515172e0a5445487ab2c5a3a243c68d418e3a208c1828098915314540ba87df22ca35020bac515172e0a541048833115205d472848a9915214545cb8d5315ee20cc104957115a219445908a892ab21faca07942a9ca320cc10488a90a2a55c45688acb172e2a24a868ac4915320cc1048b970a2a0a5472888a902eb2c8432786510a8e05ac0ba8069216e51544c548a9906608245628e51153222a4746c7cd1db922a61048515164220cc32881751316193c2a3816b00d20adc0e5888b251622a2728c83304122a645658abd0b621d1c2788515172e20cc1048f53153135068368b97841220cc44088039d16115e9c4955884131454419865115ee2c84327854704121f7c084916512ce3eb43d5942b1d19082628a82091642194422b8803172e0a546a08b97106e1454327854716422bdc32883fb1d2a1fac7284e9595ee1454590957110660044a5d4e51a85642dc38c816f21cd2e5e28a864f0a8e4b8caf287b727cd200e22b851504122c843288803052a2e5c6a0d3b502ea1edca2a807e972f1454401829508ae08243278af72ae219449d386010c3a2e5c3f58783171e49f479d91ab0e3a0eec10a8b4a972f082428a864f100619449d386010c3a55c457b854716421afc2f38635172e53ec98a8d410022004c93e8f3b235600748018be5220e0eeca684d41a9f650ac3ca910914fa2a1c51394cb106e530c5344b97951628dcaf79406900720cc28a845716422bdc32892e311024fd40bb920f13ae0ae43db9655126e0df43c694fb0f9a13c48078d410e6e503465d8b392a8615f46bb8e9488af082457b85150c9e151c2e68b212ae219444198ad908ae02140d49389276a05d40e09421058a01fc37381f7056e187498a8e51069e08dc41b887904264dfc96e878d049e09d43ca8b972b661bc4385924b172a56bc1148587120e235c3e9830310052e5e54d8b97158d394628a820915ee193c2a385cd0ca2115c0e086e70c3a509c78644578a2a0824590942710662b6457b845729da3a9c7d68881241e275cb2a91ab003a24dc1d594c288af14547d688330ef2082428a8b2115ee55c4971888108ae4fd4907897f1636275c15c807b2caa39c48648937003a09ec37883a5188a2bf4aee8215054658e476e82e509661f441fe84432685082628a883304121f7c0848e5122ca426c3d5962d1f7e369438e878d2a621944a158098a2cb2c8432786510a8e05ac6d09458a1370824728906d8a2a3eb6a1383fa9d1b597438e4e518a2a365e3ef8967862a4b8a22bc51525c62204745917327f90826a7d8209106614546cb8fad15ee3a348b288370352) (ReplayFast.packedGroup 6 0x11141d5840918fe0d84772914301423bd445587d10e6121ee9bb8a690c22184c080810313f61be41a286da8a47220401a84e105e21a0c28fcaa515be29fc41b851b93922804536943907560d0c70b838b04be040408189fb201e18443e885df24f114568848a7e894319b4770962f23f5104e2f0882f0756528c9a143dd89ea040c080963313f61e6c10e870a865f48245414139863604e2172ca9717d62b0a0bacaa118be2a4a01ac175006a0b943548319912e46f2172c2e5006a1f7c8b2831915ee05d420993bd23564f740098b211066556401b9415171e24dc0138eab02120f041ee81e5065e49f45c8910920123ddc3389257119a111c7b7441395ee0c6417280350fbe459479d9415171e19440aa832f24fa2ec41fdc8371ad90cbe1728d9700690c6617280350fbe20dc440808502ea551c4198b210ca24e9c19793bd07f6180418c816f033e148c040432f865e0b943288155006a20dc440941510662a245688a77088a104a197c175065e00d4172865116421f7c41b888109b212bc04293a72a8e25fc300831902de020428a92a90f2a4a7a197c881010a0fec172c6b30d621a0c4198175006a04243ef941505ca0cbc6868fb519ee3aac5c780131ce237ac1ee91ab01ca18845b7814a87bb004c73883c1189a079436785a30a5a47b425784d924d24a7c3ca884f1c120cc618d8492865f2204172883302ea00d408495470fbe50549de887b106e274c07395850c02146c40f8d150f2a0f7c1ba8d451ef50c666d08069065e3822172c2e502ea128426584d9095e20cc01a94150d661ac43418d0d1e7600447558b8f002649a413d873f004e24dc378929f0e1a1e843d1821f1f0620c2172c03502ea20cc08495470fbe21ec4e98fe9006a1f7c0ba95471066042443d89d3106e50544b0843b0942132c26c86b303e60f744c5808125521e545d286f105ca345419882650a3e0a9a172c2e50631274e6d08069065e208240bc81713a525fe9528fe92ade02024b0c1750942132c26c84af0d661ac43418833006a505431a8d1d1102483c4b08b1b12fe275c7558b8f004e24dc378827b0756107c94f83611e461e843d18e6d1eb2087c4658941115a3084599498b82de3e0238fc0432265104ea9f93c087ef188482b431994c62b146388a4c85cb32349b642938796010ca8c429193e240ac4f641db86620fda01ac0350d5205d4328861903b602dc30041db806a1aa43278547106605d480995710ca22c8457b86192b3a12bc0ed9389038220dc374887928b21e549b9929f18f5076e62080850fd6381c836403582ea076c26c84d5006a0a4417282931316104c3e54293802e461c18c4291906605d40ed84d905ca00d426a84cb1b6e1c7c51082930f9a31d49c4807f052220dc15b823704264dfc1278c8b18ca325c5448ac52a1a2b4264bd33518f756cc5634c7583b600d41728a21106605d426c84cb09aa1c7c6db84af18810a4e0ed803505ca28840ba84cb09aa1c7c6db84d9095e20cc620938900fe0a4414a8063056e08dc58b837306f2084c9bf85fb05264372620d6392ab128860ba84cb09aa1c7c6db84d9010a22043f5808128661f2c17590e70ca11c7e0ba88332ba6424c9de8af91626039c41b852386f20dd411983de85cb00d40ba81db09aa1ac435982e501be00443f58837254a37b405d864d02de01a470a841385da0bac63d431981be05d4ae99093254a07ccb378af885cb1acc358803502ea076c26584d9095e20cc07482e529123432172c17503b6132c26a803501d21acc35884d910661fac0409433106e1f2c17682eb23a63cb463a40e990f649c201ac2e501d200d49ee80e91f7600d2172c83303b612bc0ba84d90a4603a401a93f50e3e135441b8d0f05ca104c4c58795253e283418c498ba95a1942172c17503b6136426a8523106603a441b80890b9e00d49fa82950c4247b402182e52a15148e074803502ea076c26a865102de2be4a5642e5895e1c7c56c84af0de231b41728521808647b222cc759149503a641b80e885cb4a7c38685211846089415dc79714c103a60ed84af02ea136435880350d66004444080e910660aec172871e86332b0c4ea8ab914be28c45638a73063211648064521949e1e5c5254413950e2a2ca428a8485cb319429085150f2e310215dc175254a00d2074c6b1006a1acc00888810d06005c0ed817510664a9441b82bb1a1e13642578adb0a421e54432810f080e03a417285231e7d0b965308a5d242e288a074c3dd01d20aee55e8a63151228d453b84451e2103a656d85210f2a21942039299060e468476c8de6806b00d46db883302ea076c26c803509aa132c25782bb05ca4e2403f88370522018c38f898b01d2104a4c5c17503b6132c172807f106e0aec9c480351066325a38fcacb158a2b443cb898a8827135414882c5052a06a426c8ad9095e1c7c3e68d21049e00b42098a211932148c3004a21805a343c70292911c02374412c89ed14423d4c5254c9984623262690cd0f24963a9c5618a0d13aa3eb264cc3dd05490a461488650992f0a5426c8ad909aa12bc3108fe921ba01a4021924d0e3e1f3464b80bd21b1325e6878c99192e297a64cce1b1a1e1bc46ba870d06c237c420a8c228e3f3b9c3ca929f14be2a1438f8ac685cb326415d883302ea076c26c84cb095e0b94a908013106e)) (q (ReplayFast.packedGroup 6 0xbc01591529ac34ebc539475388de4e5c72f44598ea62b2c22c8ac28ea7375c8228a4c8b1713b42c544a189422b2c5618757152d12862508753153131ee54c84bf158903fe41980fe936b0d0c294c40f25f510f621e8c6f18f6422c2944875964202023f3ca83088a29c2250c751267503fe01a80ff1102138207fc03501fe03a431a8881052a21d44da84a10fce20dc6b094631aeb2a0c9d98a709ac317541788a1913c22afc5458a7906860eac22295ef1a320e2c28f911504be04044fd8e850d1a235c468887f11f6232c683cf5d07d1128631a803501d203fc44089b510ea0a5441b84a11a0e2f4455d4d0797a2282464cca8316ae29c2510c3ad074a0ebc5278a6527d628da4b0c68d0e8a1bdc37c88af0202555c8a9872919c512865668a8b14f20d0c3a28abf13c2286417895ef0756270c22284a11ef646c451b838b222a097c9f5860f12c229924dacaa1155229fc41b943914da103c1d591b7166521d6440803501fe0bc443486351932341c3f78837144221d4183c3070e7e2a1455c8a73081e0eac22291b6860f17546b0866d261e45bc25c84c1097e19b461c85d5203e1a443468b71217227e4534910f117a236c1d580c31292280c18389b490eb28644f08abf15162b1c53c868d0d221cfc43a8c969a0f32642ea888101fe0bc456c88371a0e35843368855222256cc33685d5203e1bc4aaf8b51081e42e4b1789f9161935865418d21957229c468ec6f126b1341e2ea8ad9203e2b3450c8abf15162b1c53c86f10a3e2d4457583ab1a0d3266440803501fe18d45508aa914fe2a8c64c883714da50e42078a211a1b0eac8db4c99806a220453f80ff155202140748aa50f2e2dfc4299107042a101ca1a8a589883444446582d705a61c2a5e9c74515752b6e5a2823f00d126de30a83850e69147e348912c81ff03a464c80fe860f1a4437885d50c1e040439a830715dd03fe0748881052a03fc04280890fd61ecc6d2947526064f3a07fc51f006a220427085d505e221a431a8ad9203e20dc4c280ff14222a1c53a83ab068634643588c750c2103fe01a888109c22b6441b80ff012a024c81889f513f220041d58445242503fe31a82f1006a147c44080e9052a138456c883710d2261442685230baa407c04480ff0d221a3445e88db129221ec3588a7319fa29ac0a3c0350c9e31bc21e854d0a8e13fc8498c7b0a5218bc09f814706e91ac6346844524f20014358487b8baa2a1453486f11c5a4e0c8c18345140627ec183c4b9136d03fe31a886905e200d428f84e101d220dc4c285d5203e0a5430986111dc221ec27384f509ee49e453994ab0de238b407f8aeb233223343cd8709121e20042578a3d0b46426207fc1dd01f203fc3678a250b464b4c10a8991147a0f440218bd3060d274e6208aea930b175480f8a0915062ae44e986f10c22454c5a895a48a4726142918adb012227c44fa8bf313f12b6e346869115b6343c2ea901f15d64e0c6868a5f1a0e294a686caeb1d7e2fc4b1f8ee314e63bd412f8d188a47175480f94b70c22148c43d498595b6175480f8a0915062ae452e8a7113a61bc475f84450e6226143f993e29a0f11146324ce38d2222f4575893f295e30fc36091291d5d147e074851f1933223c23c451f806a22040748295154e147c01a8a7f2c463c2441b8a59042a29b42048f22992f503493c451f806a2a9c56f888114fe03a414a8aa10a3e1a3450082f113921a4446d88c301122a8c41b8a6d2c0250e41d589c32bde49e4acc803d092a309427f8a8f0086193c63dcc6f264d147e4408035154e0bc4a0a851e98eb13d427b84131672184a632c5d51c5a310688a86b28d631a3434885d50756407c88a938511a22bac46b88fb02c21ac41a18e1707d257bc43f88ca87d3102c24582c707d121fe46888e900aa19ac2f98f21019e07e45f846b3a70a4664466840b09151ac65438a850ea238b476388cd1dc61e6c38540e9806a007c35986b101d2004c7da80111d5600d43418d0d10fe2e3caf189d707bb00d48208013002200dc49b80270baa00c42f9916f188e317c7428f591dc21b24b1784af1faa22a4b2a84f70b4614b439d8109003a0f7471f84c504ba3a4243fc0e90d621acc7558d0d106e00d435886b32082004c7da8011126e009c34191b910fe00746238e8509ee13d401a904123724c9479d83a506764d0c0818101089a174c36d487f9f6a1acc3588011002600d482089370d06311c74284f709ea009c770927924fa0f7493487b32576219495f887f28fd0f7608084f709ea040c57787450baa1bc471683dd0fa6492a5d2c02b1a0d2dbe2ea88310df23a146718c4681d300d40748683110213842508635106e28824bbc8b312ed288659987ef05e22dbc742802f09ee13d4a5b8a2096df2a0c4e089f91516537c74284f709e245bcb1786c9117a22a4a6c4b33955229fc536840f28720eac1a192451f160fac1f68e1704023d1c17944a185e220dc28d8e85005e13dc27a94b70942288693c897f9ff229e2250ca83150e2a2ca6f8ee122de58bc36488a91fa21284800451b954a2b7c28d8a7e81d35054074452389ee13d493c8a2081d3148c41b897f005e00d434182f111021384a5b887b13a613dc27a927901d228866238d0f15b6294c204911f06c23b947ac8d0693a700bc7bc8a7092ff1a0c74249618686) (q (ReplayFast.packedGroup 6 0x20dc53b8445068614a214ac3a91469056601a888108ad00d606186a91b6e0d240ac883710f6030c3548753052a00d41ee87df11164efc43f93b52a3e01f423a8651061e0c24902816f104e1e5443a85c90426506410a8b47271521fe3d88dcd10410f765528a1113b22a1c53a944306860eac1ee487b81861aa41a4803508f21d4c14a81590d7e21a431a8acd155228644f08837151629e47bd85d506860eac59093bf09fe2b1caf78c1d23621bc439f8a37020609845a88db3243e50c23a9c47901861aa441b8d970ea505661a48158902b090c38e415988f2205406186a9052a00d431a883702b120563f78479106e1d4a1a4c0c30d5236dc1a4451b8b7a35621a4c8370691138600a93ac887b445c40187f88693030c44888970ea60d242708acc87bb49145b88f8b0cea10f21a4c0350186225c44887530c6a1aa414a81598d7e21a41ee851b14d226f44fa8a6d2a72103c3a291092006042439c923d0f2a1e5c4a08a7302b220b41a5834916a222b429c84f50e3612bc252415992be23b447a88310dee1be44568f691eba3d1c0ac95d68a37146c43d8343102921ee1d5887b081e11148018d19183a49141f583ed040202a4179487b8a3620564e089f903550f7653c8aa91432278454587450baa11141d58343222a46c41c5826104be040c08089fb1d0a487c7988997281a0f74401c5632b911d4e01a8881241e4e245c79041002a00448dc8937004e06ac00e46b18cea23320d5d0d30d61061e0d581871fc514a606186a90a511ac63a283ab0d621ce63ce912e8d6348f42ea88cf087a280c41684f5136d149683e8cfa8a47079c248447981861aa423c44e1950e510c270451b940229fc5ab8a6c89c3030c3548a87136a29d221ec5d50db61bdc37c8de700e614921f4c5d5074a4a847d98e2d1bae147c58642f58ece172a061c833018509ce98d8a3681d339e406740c3806a030c07484e081ff425c2f840e981d236dc41b80fe8213400cac991c881ff03fc08480c3006a03a414a863505ea09cc5e88c991aea1f7c55d4273957e2a2c53c8a2107d103fe41b80350212030c07f88690c6a09ca183c7d31bd909ce17a830705ea09cc1f483ab12fd0fa62ea897f1ba2375c28f8343088a34649c291150716098412f8aeb020223dc6838f16860f29c455c873f07d109ce54189c113f22a2ca6f8a6924fa2a140d4873f0de230fc26090b91bae3ccc139844d15d6235c4668c411dc2451c18342f595422aa45998a7f14da50e42078d0c84e7175454189c113f22a2ca6f8a69150a0eac2f98e7122dd04260748db70211051e10a9620821320dc07480c3006a0a5408487b31e12457cb14871a821303a4a0a810915b203fc01a80c3028e374414a87cd10d218d41398a7113ea29d453491b914e6375c76e924b03521bc4535824f0e62139c21e84471f72097417a8257147a146c1ce8e0925b9146e9f1879b0baa38b4378940d1bae319488a87392c6652a47938c38887b03a42ea8b2114e229cc71681a914ea27d46e88aeb11b6235c4898c41087a0efc28d443d806a28f4131843d03ee3e1c03f451b865234cc249879b03c62332139c3e904e6175428f83ab0d6109ce2ea851f13f22a146eb940d2496146c577834724ed051e01a87cd1402272453f8a6d15461bc480a410981d2505442680c3006a03fc31a864f052a153427f81090352461c0fb82732cbe2b643a98a7114ea29a45398cfd14d6051c21e852314a6111c73d47538c6a21a401a80c301d2505432782950a9a13fc07f81090352461c0fb82732cbe2b646e883e907561d4c358c6b1088a4e12358c3ab1bae146c70b8c9704c21cbc3588e848ea7505456c864f0a9a13fc14a8035150e2a1467e8a7d028e10f46f88e328a3711142268aeb11b6246443d43e995061f9c4c283430756452a1eec3430716040445a8de711f605841f442738a6a28045508a7f14da0eac22283431c2e56641c582610202146c4fd868d0c1632e437b84a5095e39cc551843d09662a3a084cd6d237249f4820801100263aac1a185d5003a009c49b83ab0e8a4454af78d190716375c28f82610202325c43f89d2818703fc401883701d2030c44281090a96502c3c94109818611bc221803504e603fc8e18b8f2372004400a80131d561754af183dd004e24dc08483ab0d221a343a985f30e8a30fc88a91191c361f4c40a8aeb1d22397c4b0410988de2e3c01a91c322de12bc1d58443222a17542f980110026005449b802702123ccc72f8fbf1635030e57b827301d22cbc917803501fe41045c791b9002a004c75580272bc624dc1ee86910d1a3b643e687df003a3b8c37d87451aaa503461c8c3f075647946719115018632ec7a84ce38e8a50347f6868d0d2250fc70d844d19c53b8e01a90410e8a2e3c58d90c9228e108c7004ed9aac634ea139c0e91c764b8c43e92e0841b08341394de7919e232c4598de70202417a753c16107e13a461d591150baa147c6eb8aeb11ca175436d9183068a0cec4fd93449ce3445472fc5d51c5a42e425c88bb119e23a4501838b165a04040674e1ba81a3fb494292769933282464c8abe9c2b446c77f4e0980864bda703c24107a20dca6ebc4f71bad380681887fb0ff2445c8cc4ded84c2492a6f5c2150509379e46b88ad0202267a6ebc68d1d09274e1a184450baa363c79889d29ba3) (ReplayFast.packedGroup 6 0xb54465437184ea00540098011126e009c67b807b0d760dc45c783ef0886112c22a845308a2255c4d6839b073a0f2c1e291ab1e762f9420f8af11e5e416c2b288d715d6248448c88670fde329c7da805110393ed64aa8565119619e416a9226994f177434c8e23194e1842433c869002a004c008801d0fda31ac3e7898723fd0fbe0098015002221bc9e4801500260044013893712ca55641b88b8f29aa21c434188691f6a11ec43383ef1e753ed67da8fba9f8b27ec30a4fbb92ca21a441c4fb586e22e3c00a8013002224dc0138cf700f60e6c1ce83c517ba3cea40ec1df24c90dc64348015002600441b8801d103a112c4ab87ed0f9e21b434c898712a120760098011002a4f941b8c6bb1d560054009801114360dc43e6881c9437112c50d43718d763aac4b2955910d21eb49688f3b076a0dc4433d17d140d0dc644e805f10ce20842038370903b00540098011197a286a35dc869103a514461886bb0d7e00540098011126e009c67b807b178221c44d6844308aa114c1cd83cb0d6e46ac79787cf03ca235c7d086cf25c2252c2da92e3195e281a40ec81d18611aee5c786bb103b21ac5be46bb8f9a1afc434801500260044a288bc1135a1aec79d86b717ca1f3c40e4fb38b921dd42984e31969e1d142ee8be909e232cc34d8b3892cb004c00880151c6220cc98684510026004400a896527c93b4e1c6838f068e0d147694f879066004c008801512ca007498687cf18624c32718c835135925960098015002200dc01889652caa3e0c3b8883523721adc718861f106614bc986847d09aa3ecc4a880150026004449b80270ca218040ce93a702f657947c38b8e9f670054009801112ca595401880371f063aac419930d106a160c8dc4e3180260054008803700622594b2a8f831d5620d48dc801f1066281c2c1930c99cf03ec7184965906a0054009801100623ecc7dd91ab0c46339c4b2829b1f69339e2788835237220cc986926f04b20e9c6734fbb906a46e47dd8b9d2bb93eee3b98833261a3ecc41a91b917863aac44f861b10960f4cabd4fb587ae462a7d6c5d71f593ece7d9883326193ece00f9135140d3eb625f8398976b1d945da4f838c4a3e0a7c3c3cd1e753e0e3b890a29f03038c0f6814a9ef745a41768b0a9ef3172429545cfa026173a686c69918d5173e686808300fe020426c8eab0b9e019403387c718821c843b7876b183a57741228a07174e1a144ab9451138609422e7c08309b200dc01885cf22a214b430f8c1d0a9e1ecc390936f1ff53dce00a8011002626b45038cf700f645f443684430f9a0e6c75d87cf09c21eac3c584a90a9e3efc39080650ed205f4122836907fd237e50385dd261a1a2435f83e30022004c00a8937004e330446f865b16f645f41cb8cd3060606e457589190de213d441885370156388a46fd30d1d56281c6608b6706061a240088013002a24dc0138eef0d9606bc57588f7072e177471a86448c871b2436588df15d616bc47b89191c6a14dc3214ebb8f6e467a50dd2b512ad261e01a930d088634ec15c8a1b00d2151c4c34a1b806a4c340b88fc48d7721a435f8cf7002a004c03d801116fa110c225839b12ae0f1c8d586bb0d1e30c43e78c4d0f9a207627089671b95083631180431ad20f5c8c58087010a47b440e8a1b041a0aa259cc10116721cdc39a87d31d753d4e30e8f449ea32aac3368ad49e5b03242f94f2781ce46fa790d1ed1c221b9278fca05006a2872644c5d722d621442f882d7032a158c46588bb00ae23a449f89711e3e32240678359197332e44184c89800a02946444f1f8bae17c42b184bf0f493c3e00280a325ce412c2c0c5810a6d3bfe347868514f600d45374eedaaf2580a771c61b0c0139ee53d8a8d068639ea76ccad50d122ad222bcab70bba115a748ca71145e57bc5414e739ce629e273dce0914f640e451c4e799bfe2b52739cad526d62f02738c5d5154139bea258e5f806a350a722d1e114f138ce20183fd03963dca70dc44307fa3826722912728bd37b670b93fb071d374613f85f51b9b2a6c25f8ac69b6f29b46ad838e9b2f11445374d438baa350a6c2d1271c2d35d612c84ef18131f4439b41f1a11a30241ff41c1834607040f84d6d94ce29ec6728ad49ab351ac0344cd78c46335a69fc7992491346612180689a1b1ef46634d0789d613bc57641e18cbe0782166cb470ff6497c1668277294933f6b2d8aba99c7330c55a8abf0cb22aa265cd0e90f49326626a8606992f3c3c2fa4c7b83a21ada632caab289617d2620c06916d634fa35bc6b7006a1aea60ec03500bd2f468a98cdc9637175458d85f296671964011c68500452c6e661865915692c06119826705492bde1dd83411b09008e61f8cd30d9212bc0114a218b26167c37649d3814a065458049b58c3e3d320a9c0e707aa188c94d8152930b2a7453d8a51269e25fe41592e492c3175c55b48819136217243dc3d3023521d64178347068a185428f89fa820f1afc0838753914e38ea083c1e50d7e29ec07d83a9020e187c30080bd02491aa63a394c28a5329ec54684450f8111e61ba91d901ce0bac03444758f72219222bc6bf07bb38645934349883e39ba187c89d23790c260d781ad0715056655595c11591030e63d8aa6806b20cc06186a91b6e00d4184847902b10c2601a80c31122056656881591512))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc21f7c7d30c8500764eb837d022e259400e840707de107c10a92b71e750fbe21181172bba09644b29559075a1d344f98035140e00540098011126e009c142828706520c7423f848909c2501444b882d1d56372c59e87351aba1b442c392550a0e443a00ec1172bba2594aac89d7006a281c00a8013002224dc013885510a6199c6e58669112e00745a783fb0f3e4ca43e9907f11950dc64b29559006a281c08b95dd0e9a00540098011126e009c4eb83ad04b20dc400e85dd07f61f343e983ef088650141c7882d068a0d1c93d8ea487f709641d6874d0e6620b41c6838903721bdc39b8ff5197603ec08089fb115a407476043ef93ae179c01a8a0711161a0c35b85dd17d22c9cb2a90531e990dc601a80150f561f7c3c6878b0a9e15a499742059cfe005400880130b9e595401a8a07112232bc755411786e24c344eb820512ca55641fd91a704be09846778371261a00540098011096a045c9348035140e24dc0138fa9169e04044fd88d719a60fbc75589a50e3f224473f4205802600540088205135e045c9348371261a00d45038f3b04821c7c8dc8c8b2356177407d8cb3170e595238fc371106e4c3225ac371261a2594aac80150026004425a411786e24c344b29559002a004c00886f1022e12d61d58250822f0dc49868035140e004c00a8011022e2e3c4b29559096a1774429842107f6491449b88510cce233c48589d704ea1b8e418873f136512d61fd89652ab2045c5c78371261a00d450392450022004c00a84b504ea24dc01387a1242a1e5c46788cb119a248c39f86f10dc6213c4eb871f068a355a38fc6f112e6242c1148e9f0e1a20c41a388ad092e126439a87310c8209842c487dc8dc7122c195884705f21cca25ac937004e0ed413d914317ca107c57892450cce0d7c8d688cf04b7087c74f8830822f2594aac86fb0026005400883fb06e24c3401a8a07126e00c403d825b096a0d3c08b886522d23aac12586bb053e1a1466986e323560f2c8dc8c75234d1b8e1b8930d006a281c8a789d68d770b9c19b411786e24c3400a8013002212d413d89652ab20ed41a7825b003a1bec1fd8035140e24dc018807b080e4a648918361091612341af82a3017a0c8410f86bb2356416c08b81d90bba3f1235dc1d7002a004c0088965040a26bc67b871f0ef112d60098011002a08144d7803119ee3cec25a84070d7646ac1e880e5029e052430e86e28d772594aac83fb06e24c341e0848d03ca3aac293c89124e112d679d928110c9096e1b89415261908161b8930d002600540088035140e081433189a50cb23aac448825b24e23cea12dc9652ab2096c1d58371261a00d450382050cca19842eb83fb04ea00540098011126e009c13d91a719de450c467890b096a0d8c2fa81f90456040457f44b586e24c3401a8a07040a199400a8013002224dc33083fb12ca556412d83ab04f6450c46688ff19de198c4d286591d56224406590ef1de1096e1b889d7261908161b8930d002a004c0088251002a004400984b512ae0d0c1b8930d006a281c4b295590756096c2eb83fb126e009c41885f117221914320849d1c2e14d42aa82050de2393493482c50f6649fa25ac9652ab20eac12d8371261a00d450385d704ea00540098011004e0f8c25a827b068e0d142f980bd0be2149c322864112d6062424c84bf140622d445688f911d222fc0af80cf008207640d98128896b005425a8f3b04b60dc49868035140e175c00980110be602f4293896b0d76269421793b1164e46aa35dc5d721e5149e79d824122f20de462b8b8e896b096c1b8930d006a281c2eb83fb002600540088937163e469c1308cea84b70dc49868015002600441288013002a00441b8930d006a281c2eb89652ab20fec49b83ab0be617c412d8957185e0d0c70b81bb014220c424e869715dd096e4b2955907560dc49868035140e175c2f980bd002600540088527134a0fec1f184b5091a122c0c781b104b60e1c1938c7f09c23cec21792d127623aac0f291aa84b70dc49868035140e175c4b295590be20eac1fd80150026004449b80270d76096c46588cf11ea235c8318d6f0932280a35dc371261a00d434b8a06896b0f8c4b2955907560dc49868035140e175c2f980bd002600540088527134a12d41b8930d006a281c2eb89652ab20eac2f981950a4e0fec00a8013002224dc01386bb0d2e096a25ac40706e24c341fd841b059e3cec24893b1235607948b48eaa84b7175c2f884b50aaa192483180a3036e23e447b88b315d6280c12d83888d7717cc0ca85f1126e009c49788cb04f6469c58f8831040a1274456452786e24c3401a8a070bae00540098011126e09fc2f8923d16e2214442a82d70ac6232c47a894120c612642c043fb86e24c3400a801300221aec4d2852707f63cec00a801300222c4c5d3452786e24c344eb844d089e0dc498689d7002a004c008827b12ca55641da8035140e177449b802710621bdc37c8b4f15d622bc08085268d770dc498683fb06e24c3422189d7089a113c4b2955906e24c344eb83ab006a281c2ee8013002a004449b8027169e235c35d84070842108c1ff88cb02aa207633386490ab2214235dc011002600541b8930d006a281c1f78f3b126e215442986690cce1e5446590d30f4613845de926887df24dc5f2827b083e2bc4334866706be) (ReplayFast.packedGroup 6 0x2cbe5908b2f00fd359e6b381f09b970b042014d758fb611744374d6f8dee3a62306c4d90c19356e85b8d578e3a1c6c12184db00d133f6073860099ef0bac123408181022aba675c6891bc5020e4288ad481031d44558407f80fe020c040801099cf1a646484cad875629ea641c15926b905ae0b58654978f198c5554b9195562e3e3318be4970f1ebc2e3881e842306641084b139556198c55b4b03954e198c5594a1b8d322ad2501caeb227623324ebc55d19f526f65588a3315762b3434292fe935f2a8c3a88aa4935b29d4a278a4a934b039c03449878c4e010c7d94977a05241d24b5c21f0006086c1af81951c95255e3b793ea92a300ac0169263137924de3b78b9e91bf450453d4883952e28cc6b48a4a90cf1fcc249447388e60042420c89b1c7641dc30094ed10c22174071903684e31804073886701be14e4138823706e61eec420885e90cf01a443286b18ae617f229cc4cb0bf9045e5e38899111a226c0bd842f022e14e41ba80eb07fe20d4221801f1c32350c67e80b50d622a7c5368d5b072d1ac6358917d14dd1ac66738569a2fa28b229cc841178d13863e78ab087c31c643034117978e2e9c2178841022d0dc62fe86010ae6283a0bdc42f10c210bc1ea837501c242cc00f80d702f60dcc10782dd111a20d41b8808515f209c4034808711321514641437182fa48ac9a042718106020403f896482f710bc0bd420598722a7a0bdd2c523bd045e3dc847880f718040738af8806f10bc5a940318f2e3572013cd711fd63b5a00ac6891bd1004e39c88cc802300540098011003a4c3401b844b12ae00c48a0895100f61a3c7558027134a286c3f68986804f2594aac80150022004c01b8443003a4c342258957004e045caee874d00623fd4a06845308aa24dc03d86a115d622bc2f0892b0d0645044a8886725c609c43f782c52bca3cec5f28af104a2159471487a480f700c400e888280630054008801306e200dc00e930d0896255c229845512ca556449b80270fb21f3c4358aeb09c224640188a071ee60e5c2ee896b0de2237c4188eab0156286c653913b171d00c603d80150022004c1b889ad006e110c67b801d261a112c4ab87cd0f9e138418a8d3b022e34241cd896500624cfc03294b92bca4d2cae681f10ca219541f081a30d6e1e1c9db814a80bf22a42f84037802a00440098965003a4c3401b803116be21bc5be84e11d5614e48be895100be05ec39484f10db6595410289ae82f700744b28011002600549868b5f10e221bc5c08b7d0a7245f44a8805f0fb624dc01386a315d63aac2708037006205ecb2a85c9040a47b44d786270db6454c8d586f90dee03d4457417b803a4c344b29559022e57741df874d10de1f6c5c0801500260044013893710e22d7c5be86a311a2240c8be895111ae3aac341803119ee190c8d58569135e1944a76861d0c9e3cec7c0854717ba05ec4d24569877e445481381e711960c8c24845398026005400886b1135e2594aac81172bba1d3400e930d10de15a4397882f105a0dc45be8eab0fb61f345af84e1170221c401b89370062009c8be86a322a6254457588d10156017c48c88f313de041432196550b9214b498484af113a30fc2528b8f0cea14e2358c9652ab2045caee874d003a4c3443785690e5e20bc00a801100260dc45be8eab0fb621c45af84e1170200dc49b8031004e45f4351861512a22344055805f11e6041410296550c8700ecabf4569905a2594aac801d261a00540088013022e57743a68b7d1d562d7c270803700621cd42b489af22fa13c44a8965500be08122b4c9652ab220b408b95dd0e9a0efc00e930d0e6a0054008801316fa3aac43787db16be13845c08871006e24dc0188027222a45f427884f50d462544b2a825115d6017c2e48f3b0a5a4b442578b8f187e2b5c358437192ca556408b95dd077e1d3400e930d04b211441c78c55105a2f04307873484f72e843ec85850e6d0946416833f068222cc4f788db0fb61cca102c6192145007601a8a070bba0054009801112ca5564102896b0de209445c7883110d2045caee8027003a3db45bf89d70de21d341d68259167a0d1c1a28999172a161c24b89770fb9007600a801300222594aac820512d61bc401a8a0704a22e3c418827b1e76045caee830d0e9a24dc013821504320dc44d789d706fa0d0c59e89570f9a007495b84070856475c4298855066a1e548648b031b950dc6331827f2abe17c425c870713a6215a128c01500260044102896b12ca556408b95dd0e9a094479d83b904f608941af89d704b2469c23f828484a34a0441b81172bba004400a80132372270c5d38956840b00d450381172bba2594aac874d002a004c0088205135e175c1b889a504a2275c1d682590ad23aac32c85f3017a190c2179179042a0a141948cad09c1190e0098015002208144d78035140e175c08b85691d5619642f884af06e226943d985cf0e42153c03382448b9f1ecc7db456984a2004c00a801106e2269425ac8911c75094600980150022094400a80110026255c08b89c32bb90dc60098015002208144d78035140e198caff8013002a004410289af006a281c4b29559022e57743a6916b04fe0654331885105ae24dc2eb85f10ac6234c4b788cb128223d4467893d0df60f8c4eb9063093213143d28d750a6d08161028b8f003a)) (q (ReplayFast.packedGroup 6 0xd43d9807d216e06143ca902113f22a245458a8d0e8a1f3c43688530e721fec39b886f059e472c83350218f2a1eac3d9803501da1afc8849020a06b212406d8374a0432b544f08a1915a2581c3a287f910da265c39b886f205e117c46b911709e240d215ec57b0e6d09ae15e80ed006a1ecc3d5807d0f2a20e41358213047632349e14fdb846a525a768c54d09a62da26b4ce85155103b63db80ed002e385c00f40eda16e35a4076801f01ce3b8a6b4c7b70f6a283c771801e81db42dc3288683106a007c9198ee300fa00d43d580ed0c363bb49e88bc59da2299a03ec7b7216e05c45e2807d003e35a49198ee31c2e03748d18dca80fb3f6c3418bc5216e05c401a8d690d561a9c00882bf0caa15343c1922b1a7622649a3840700fa40845698a6714f642fc03f80bb01e2044462392f3155542fe9cc82151e4540867ed90b702e219543418da89fbb42fc91580109b531e1c6ec84049ad33f6c85b81710caa42fc3c3903708092f1685b81710f6e2f143c386570f6e42dc0b887b523ae48ac6d18d6900212f165e295ec9ad340843da8da899af17545bd4c6d8cea107c7af88d724ae23f47da81e68bd317a438441538d7e1a140a9936298573e848fc41c3875a0fec949926f020620ac41690b51e62363c46d417b83220664365410790662b3c083801f1562527c8be4107838630ac55881072af22b0c3788c6c820f188c41a8a7522a229846158ab119ae00d44bc8107114a469c425825907ae292a083c62318562ac49be8035038605ec0834cd7806a2b3c50889d9079a2b3444d800a985730ac8b74c818dd21bbc35685cc985720d486a8a749087101c95641c38c4617f20a9c0351561044e07283d50092054c0898c2b09b642cc86b83768227210c1ea86231902070c66b811298fb03949f849a79ed637248bd878a911b0cec37883a10e8631f20bdcfdd02f62ac41be8833159e25e48be417b911a35a40bd884d1422276401a801f159e2294a7689a6911b20cc41a897902f62b3c5258a75142227644468a61110637168be8ab0911b0e9c5ee4883a77a007a0bdcacd0a0204540bd8a61111a35a444188351b8a29d412c916522df20cc5675165aaa62982446c88d11362b3c9b18c3682f705ec8b28a87111a226cb128acea2cb05ec6b488350ef9455e0f186cea2a3188c5df514b84620aa2899d5fb144a0ecc529512f88a2299a77fceff14e1399e5608a511cce2a72896c1a505d20dbc21c4bc994ce3cac5e4510f8a6a3fea137c26f1471437e3cf90dea1cf1fa43f58010a1bb05a4202427184e22aaa864c2151e11277e53489df14a5428e098839aa1372df45565099905617745488a4525ca29ba84bc5dd14dd422e2ee8ab6a0ff2fa45204e3794ce2b2471b8a8ca0fb53742ee8aaea0db112c540505fa2fa296a82bc0bb00fd0436546833d14cd00ce086803292c3258455550538d322aba783c7671e0d411637c883104061cd2820c4470892102c97e503987a25262713ce270d1e400601a8a669033226c40c4feb8d0a317a5a1c01b16851f263b587c91fd610dc800503783a61ada815c335104540a63b38f08a03b45a421b8b6b1615405607083c706e9036e06d807e8f931f2440a46af8d5a1aba806c59f0d6d346668c8372a0030f549754ff9a57e3e627f5c76b18811abe35780109fd3186c44f96669da32a3437d8ed10e36136c7f48ad50c0254147cc4fe98e3a08547f48a51151a0ec45a54fe99fd21c6c38e84db09a608fc11a806900fe03743004fe9951a1bec768c7951da2441c56a4fe38e361c747fd89c71f8b12a42cc878c81a704a409580a101a53eee40488070dde071c3724fb78fc21f8c0084f67a4d63e92660c02506c6086c1b38341083a43125d5cffb0e41084606583bb0f3633042fa8bab105e0842660c0cb0776086c3838af706ce066486244b78e7a1f44aec87f88027446491e801288ef296c9018a58838b22bc25b88cc801b1f7c3d687830fc61f84008800d038a1e140e5840308ed07160e284690f9a110c4378a8c838b110c3ca87cd22123d9a006c1c503a61f343ca938d001a33027b3c86f15a93bc667188509983101c4298ad5156a330455f4e4b8f1a16643c84d5f8f1a1e4c2b6854e9943107c9134c4b8c2218543428dce9133119c8ab48438c460f54072814e8a53021c044847a87bb079435f8e190d95009e194876119f61e5401342718cb22ada083caf92a2615aca0b8f6a81df1ddc1388a671f6e03bc55588350c3e599c44c8843020e010c8c5808721ba17f2083c0ef1556187c3bb827114ce599c44c883514f63edc5608a3907ba041c294484384e2046a1eec457158103be43d85e7003e179c737877704e2299c7db8e1901dd09c63bb83d304e235a441a884b147229ec30f86251cde007c1ee427190862aac30f8271170a424a421c89b0bce392c44d8ac10bce045c546801f156e19647b385d5008620d44218a7b1a3a2b22077c5e7003e1ddc5338fb71de235a444c8ca10c56010c3bb80ef1abe0064625808709fe52ca778cab7158219642f38ef09f6f226c3129666859b1cf4b1d879b05993ece54b8a9b20ca2a527b9ca671e564502499c40307fa072c23e45558aaa58bc364815f0af224ca778cab70bae5002755c46f08da004274ccac119562b3a725c01f1c31385e30d92f50c023d146f1c0dd00fd) (q (ReplayFast.packedGroup 6 0x379243ac875071941de8b88a8c96c72a349c38a8b16c62a0441a89c11a16226ca804b63951a4e1c5458b6315062a1c3e789c120ee20d48e1941e96c72a34344966a9383585400f8a8110662a345428a7f06fa27e44e091e300ba2a2c3318851247a4da43d088cd20a23794a2b869f16c5478e1be9380a3c31a6462f51c9995e29f28e1c29b150e20cc54687cf237f20d4a2b472d905a1cb41c645918b9a021c2c894e49823087c6089068a377172468ac7751a2946e6a268e2aa3631b5430051ab8b120be446b51a38a8a027a039c5d70c8a1904787815f00e614da8d0c6771e59467e33a95a1187d462e34191bca30f44ecb1a8b0ca2df1e6c20d822720f22bf2695c4551a5545963eb95a6a26700c4543512f83ca2e2a872c2af0415438634a8fa30d953226644827ea17f0ee43ac8ecb0e1a3a7416b91aca16b0d040628362982320ac4178c10838b3b1c3858709043e071282ccfd50989059e019816720ad40ce30e86011e8a0362810cabf0b622b323aac73f0ea93d56ad796329673040c59c48d99d7e2362166c0550599104e2ef84129db321349e94b1b8bce2c6a769c8692ae5361641690b4896f1bc425b4d1f806a544a22bcbc308ad2166336885899430df46c2481787663282185c30b102d0c1e68f94fa83031cf4b1d40df8e7a0c1a03fc0df00fd05b60b6807e82cf059c03f417382e601fa06ac0d500fd036606c807e81af035c03f417982f201fa05bc0b700fd027e04f807e803300640c0417d803205f20c1c0190305005e00b817c93c30ef487249bd8cb2582a1f7c5d70cc2156c2f843af937a1ecc1c98ad107de28dc03e8ab50bba1eac5668745216e1e545a78ed914f20ebc59380fb19661a6c30a8a9b146e03ec50c89e1030a404c7698aa90e5e380276cc7b30f562b3403e8ab51a1a20dc56a49bd8f660fbc51b807d156a17743d58abf178a26f4593940687df3d543d9839315a23b6403e8bc5157e1eac55a85dd159a1d1450c89e1216e06143ca858319a62d3c8bb94310a3e13d493c8f7d157e2ad466984f5169e177450c89e11552338c1f78e009eab1ecc53c8ed90f561ecc03e8bc5106e599276cc7b300fa2ad41c98ad10f5642dc0f681850f2a48cc5668d0d15aa501c3a28b4f1552177450c89e1075611dc70087d311b6230c76c8f5522a61cbc7694f55969e17743078b390dee3a9276cc3ab0e8a2aa408a8a19188e317ca18861101e200fc31384e718ea313c527804320b240cc0a544778d360e560818c46872701f43d987ab0f2a0e4c38a8833072a2bc423b4bc5956a1a1455f49bd9db2599238acb8d0eda42dc3d987ab0e2a188c07183d710664bcc452884a8e2b2e343b6839300fa1edc85b87b30f561e5438a861b1c2e18041b88835106606946e5839520422f1238ac835136a0e4c03e90b7030a1ecc3d58795226626f485f8715140a296c55a89cd14de2a446e78a2d067616c420f81e50da20e2c338844f09263d548cc47158bba1a1438a50bf94ba2bc455f5021aae61a645788a5a9de321b46f493c49da3068c0cd8dca9bab041c5194c0d817a09fa5c6c83506931ecc41983930f561e541a49441171a3f6c5788570971b260c5c68a611496303453a4b8d971a37548708a3c9bab2bc45e443498f5620cc3d9839300fa1e544da8dd506923b442b8c57115a93b467788ed09fb744bc5294ef18f9e11441588a3c9da3299c75ccb91156d0d263d587b3072620cc4da8dd500fa1e544c18b5f08ee294453d93ef069137564ec8a11159a2b3c0838a61146629d494a95b499772afc0f28a3693172fa4548495f938629ba38ad4ab0c262fa407d8a28872720cc1c94417834606841bc43e18fd61aba1c9c8350726358c3da8eb9008a475c03e87b7216e1eac20b83e11a86257c2218e1b07fe0afc5078169002243e438c871513164d3c6cb8c8d8d3255ca4c5c6250b7a14ca4afc95f16be29ec5288a3901f609646ea838e92bf371456746d78e9233ea1f0c0e70c360f8487c44178f6a0e4c3d991d71ce601f485b87951e4e3bc21cacacd15aa343455a43939ac620d403e87ab1c123c2c6e280bb8f9e515a03ec0bb0f6600d43d59483017603743d9807d216e1e544298851080e3c9c9e9426b9ea22b020b7cad52c0e21ba06ec0350f661eac03e94f90f2a323205dc4170f6602ec85b807d1da209ac03f816f01ba194430086d70876262a135d0b70f6e531c1c98f6700223f6c13543938f0e05ac96540bb80fa105c76880ed183a00d485b87b52b0a039c38c80bb00fe21241bc8839033e0e4ca3486548177039c01a816f23a602ec1ca8838887b0eac53a441781da00d43d987ab0d7e01f431a90b7030a1e54810802d082e42fc3ca87ab0f6642dc0c2803500fa03b4810802d082e1afc31a843d24722b4a21ec5d5087a2a3456a8f1f0e72400c0848745119a257c4a69165132e1a940dd86152aae32ea8b2ce8518be13dc65dc72f266d10f62ea8b7b005a1d143e78b5f18d640c421e87f90ff606f417f88d711b6252c46589130b660c9465d84f1208a098a810c0350f661eac03e90b7030a1e5481089d9082f28445668acf154a2a1c4298851082e19d44658d7519ae396c69588d6a1af05bc03f50218f661eac01a80ed0d7e01f431a90b7030a1e5481090bf954e29fc5548aab14022b7c3e787f910a2400c9a4502181da) (ReplayFast.packedGroup 6 0x1d0c533822521c629ea422c8350de238da3b0cac1003e09c45f2434994a220d453d83a704b2044c08d834911061d8408b8d1b11251d8684583d50c560e9c56486f115aa37fc93488930ec25074555476181ca42cc30184d523ad0d26528883514f60e9c12c8ac90226046c5608a1d008a28e407d80b51cf60d2456787610b8a475cae68443071d1d863b8801f0c3e47b48ff8530869303ec1d38259069102d670c908b01690d2606f887482272114528883514f6471c0898a670692017456a8761044a32a23b0d1c706922b2441a8a7b0226299c02e8ad5176a0e8610a8ca88693046c41a8a7b238e044c5338a510742188c5608a9d159e1d842d8825909e22234564834925fa35dc39052fd94a20ca43b08deaa5f718042fe80e324df2be495e51ef9582458454e51c7953a046c5609161803e42ae6578ab6982b12bc7584c098506224a44acac1175e2b3a08dca5102362a746048c15106a044c44a8a38988b171c83a4c1582362a745288399159e30243a78a671fd21d942788835182930266048aab07322b3c02e8ad5113e046c00f8ab70cc6311453390ab15921d94b3350abaa122aaa71bd2fb14f531161cc8acf113e20d408d8a9d14a21d3c44a84f1147258743b28c149813046c54e8a510c5228e441a8894930b1c84269807e92ff24040f3489594f625fcb084845906a26121ccc11b106a2a742788a7b14a21d8450e89e524de20b41d382591b0a2ca4227844d1812236a1b6c6fb153a3a344d341438df62a7415f8e8d1851046e1b6811b113e226c1cc8a6715922b54567879716fe0854429840722c1046e08d8771159e0db4564814314ce49c456a8625106a3c2c5bf8215108a50248ec8373034a170c44a94ed20e922565678ac90a5f007c5558ad50f2e2adc33180828287046c3b8836d069e0e64aa88893106a050a1ccca51159e2b246228ad486db1dac08d876b11362b545c6871b112a12bc00f8aab156e25841cc42078f1a1e442cc854e8287512471b411b840e22043128835040e050c2de85c3109604f4419852f003e26d4b018ee32ab6132c08d951706da0f645e4810715e628344ea83cc86db33f41b6807f00d22cc677389839bee1fb208dc8351e16046c8eb8b31239a0042297c625106a081c0a185bd0b86212c09e883313063c2c08d91d7238e47343f691ef0f1612a42974983827a20cc41a898312f237124c1c7cf106a0f3e8a08d9710dd081e09e82070c4a212c1e7961d0f2a20cc08d8b8d2156260c578952aa1575544790400b8016007a790d4491125081e0a185c30c4a04f441983d9106a081c5c682eb8f2a1f2c03182eb05c20bb41bc8f2107fa38cc49984032736273c04280b71dee05f2790c893221248a25ebc3fd08d2119c00841438c4a1b94312884b17ae18940a14bd7a5fa01120a1ce110c4a47b209ec771113e1724855813d00ce15cca7a413da15604f479086250ee2227c42585c9213e1b940a181eb03da38447c18011094e2f5c5d184e2a157227c2e486250ee2212c79090ab25fb050c37748779c1221da09ecf210c4a1dc444f884b0b924bf4301813d21554bf644f87711e42189442585c925fa3e0c09e92f2a607022404286bca5fb4284044859d26113c862e4889f0ee218940228f20a5f70cec4184aed81f203d457652f792761312977c0d720ad4bae078815520ad325e64b870c9f3703e47cd4e999d322a72972c4b90e194b6606d90569fbb3f74598c17716610996044826527314b4e2128ffd20f14b2e7ce81f0932b03440018994a58b13a424e905d0232143a954c6970d36236a952d5e51016151c3d78655026a05e294dc4d30e413c9e5d38f2716d539663428e5922ed4a663cd8afca5271974aa6407980ce1f1c03c52919fb645f25e4c86917914a2e56a8ac902b24fb25e4cbc914a54a1633488ce960b1f4c582528194de198c536527d8cc62dc293dd35914d549deaf78a2ca4d728b40658a9ea4d3096468d5267913e186c425524d8e8628f2414c7710b921894414884b1f833f0479052498bba1a6c07c8612a483198c644523980862c042e486271b6614cc25380d72b1a053a913c73506021cc290bc4552ac1484e1e390b2821f043cb01520f81b2053a904c6850cba215416b85dd0c2605ec3658f8d106219140d680ab11960f9c9904d918cd23642900c5dd106147fe2cd85950c9d47ee351924083931abc44540b98172072400b40b9817207240be4c058d921b2c2af8c04811b1f443f8948f011947ce52a8893151229a46879490a3e31f645ad43a586760e946c4c4271b1221528f1c45129a9470e34f845510e1462e378883116fe0d5c42950c7987217c458f90c6a2e31c74121823b1c2d41de0ec84909e6b1d8467d4b63965220b459e4893906a224c00f8a8110662a344e0ce0922f922563b58b9e912720d4419889514aa27044498a3f14d226d453e8113173a289a44ac893147e29a412c8a691c12469a449c83511260f4c52a83d714d2289c8ae8f34912720d45b188951126227ca88489596c620d454390771506225405d8a8ca0ef20d4534883317862a325b1c9c1106a29a43b6884b1066186ca708a8c938320cc41a8a6916c62a344e090771506186c44f91710ee60a6c4258a2707a6457452a5171947e45c4542883514d21bc49728a7ca2e32d8c83b8a83113e270441a8a8d2316)))) (q (q (ReplayFast.packedGroup 6 0x441c2b287ef169a0cf41da88311f2e4b4c8d68fcea0a7105442a91070aca260435f803507422d3419e905316060ed45f883611f2e0b542f58f63119e272473d50538bce3fa64c086bf006a0e847f4841510aa441c2b28b4d076a2fc47cb82d50bba3d8a7f4c5dd15653f8e5518663155d3c0e1d08a77088a3c0cac34fc9894e168273dc63b1d3e07eca2d4981882a26045ae8855220e15943348b4d1fc62d2c16a88cf11ce234c48f833d06c22744426803519c63f246e985e70742384c3ca899520b62cd425784db09a613641038a9305560fc431d8831111a3d2c01d84a31cf53f8e20a8855006a0e841da8e12930300d420a88550742384c1da8035155a364c426841510aa338c7e48dd30bce441c2b28795169a0cf45a5836105aa234c46788cb123e239c47a899520b62cd426d84d31302081a7e4c03507422d3420a833d1f922acc556943b1b26441c42a906b0aca19b446688d3119e248c48f88e7076a0d8498e89949f9300d41d08b4d082a441c42a906b16ba1594709866913a2233c12dc415067a0ed45f891ad04b50e8641983a0911b0b549838d6487433f8c7e483a11e7210544268ac90226441c4468797159e1dcc7f44fe39f923ce420a8833156e3f668b58aaa9f933ce401a8415067a007c7e48601017a0d8441a839f14f53f2679c86231472186c56088351a5e29ea1d0c8351e7220cc0898a7b0eda441c3ca83a10e3935ae0388160969b2d3450a8d6b1f8b20cc50e4d6b8126024420a844b091d2d3620a833d1ad60ed45a64efd8f2e20025a6cb4d140a013c025806d00de01340358efd2a520cf45a592010dfe441a5a6c04f009601b4037804d00d63bf4a948b4d140218d478f91070c0218142578fc516963c643828a090c3241327e2c3bb13d243644fe873f2af93c663478e429e2702f41b2821516113bf620a88530f2a0ed45a68a0116962cd410a84af09b21c7439d904c969b2f942f38663140a2d3400f8a14969b17545a6833d082a198c8838795107628144188efd018a0d9410a86ff141a307475a87229dfb0cf4418910700da01ac0258efd11f2246c0b0809d28b53bf619e8831009a242c5f88d658dfe3f225a6c6631e3e441c036806b0096105419e83b908960d84ac38bb1018a17ac0b0883111f62d3404e43b7876e105419e8361017a3f6482d8d6517ee09d41a78f4b1392275477e89d1005e39ec4e285ff89b218642ff4efd8d7e0a0c5ae8035139939ee3b1850e8937126c77e4e798cd221525fdc4e722a5180e58f85f12c824312118c03500ba044c30f8ac115aa1dcc53d820d147203ec1d48d2f151a2f545338bfb088642447ce8603099605e41189423049e498a733c77322a2011ca30487b90f6044a6ffc179080533d62578c3e973f044c52883b915a52b9e1e08a3892c316a434386c88f93135499847538f922c22360cfa50d6e193a151c75305462a744b086c115922b9c26c826b01052b9e5648ad51582357455b8c1d00fa1c6a360cacf0ea60a8c4b08ad515a633846428ad5158209ac3608af314cd1b0633886730cda12bc3a88a9d143a2b9c51c86050782079405e93690256233c461893d0082130c67d86c11fa925861518753159e2b543cb8ac90f3e1e743ca8a9d173e258460e871b095e4d724b0c26b15562b5450e8ab712c221542f8840f0846232c467827f11ea24f4831849909892e7e56a879715921e7c3ce879515a62b0450e89e509b224dc5cf872114a21cec60e8215077e0ca455b8e7910aa108c142808d04ae42142d48fd10d163012151c75315aa2b4c5678ac11cf62b2415187950f3a1e7c7338a6719ea2c2473c8dfe99eb2b543cf879d15821d742d88a1d13ca09045288cf5004e28e4789826b01193c4e0728f190c09399e5698ac10a022b5450e83b5083e399c10a836706be36745f280bd0682233c135866d11ce03443008e99822a18ca733cad5083e2c2444642a38ea62b54abb8e7b15922b4c5608753159e1d742808e6715aa357455b8c1d27d639ec5648ad315821d4c567875d0a02399c1208ad51aba2adc60e8c2d063628744f2804714720a8c15481e51d32093c1e288950ce619c453d8997233206ec0de92309cf71d4c5678ad50a021bec3cb8e7b02b212bc578954b14cd39ee3cb8ce09c6f196473549bd8d1626f26bfc6f523891d4e9308753151a229c5698acf1582299c905810d081235fc5558361017a39fc564860526ae12bc8394e2f8bba38a26ffce1918cd35fe546840906c203147898a8d15a63afc5f88acf143a27943a8916f043e2bfc607866b119643a47174c0f981e35fa624c82f067e43142f84b8d9176233c47d88b30932418a446ce7910aa2b520b5c1a502d6153482b48838d5619420c8c191032a04aa43ac2e9034a01a23e4c235047e01a486b865087bb1f8c3c682b3267d0d26829869920ca2ad2138ca332bde29d208dc5c309ae14ca04cc099011212a208bcf090f66271c38d8fc50f21044e08d8ac102260d243b589b510ea1c74441888d0f92045c6248a3904e20f72446c11306921dac44188750e36135c4da8ff9003e3f8a441c113069226d400f811b02260d244da8aab0ed621d438d826b095e25842f84875971a0d223b0c4d91f7d0d2608987610c3e2b24528834914ce22347434761823629441a48a670ec22b5402e8acf076220d452883291592) (ReplayFast.packedGroup 6 0x85c2fe8f6b0c9e1954a8e8de102e22d049378178846302d45678ad50f2e1cf4378815d029a33e42fe41b58eee0f5c9be804301b2452c034415d822605741eb8ac1029a007c55580b51c3206d44259161153a03bc45241b582261ddcb2b40b5836a007c05a81b5003e2adc02e8aab15aa1fbc4f28a1d022a49020dacac1036a08c451c883508ae29ea118c1b5156e044c3b98e19106a083466a8a9c836b044c0a68ac10c0206d4546951d0a8e15341648a3903ca0b2c53380e7046201a2165c83517e629ea118c3d3106a08c473342c980ba45449be80d90876368403483332bd506d60a68601158206d451c937d1b4204d459290fd01b23e1c160817723ea10120dac83514f6053430080bd1aa62b020c6ce3b1a1505360c68623036a299c41a814c842f42ac56041b5836a20fc93841b5958206343118a3903ca187c54e811315aa32bc55b81b5106a29ec6978a8d17aa4b8c3418894836b2b5441a81130ee6063430f8623008e0f4ca308ac1153a28e46578ab714f634bc54692e3254a377c5c1418da3de18ac0aec01f016b20d405a414d947229ec5608a1d0c3e2a7427880fb0746498c600905d26b6465c9ec40b1a4662e8a053c8d312de232c10b8ea3018a32e2000c3a104b63ce45698001082a0cf45cf836114a23ab4a1d815d169a441c81e88548003096c1d08f3915a60d3c13a818d014e482c00040a7831a09d412d8f39014e2d3420a833d15822d74883885505aa159445d888d11f620c40a680b1000607ecae8418d84b63ce41d08ad3082a0d3c42a920b1f2d053620a8855014e561c5d881fb0c7602c6053910705aa105442a8565169a234c48f88bb11f60cf47b480b102c201c40da82c880030cf45a680a7082a21548838565111a20c416a88d3123e1afc1b085eb1ec6053431d80011ed10536053910705aa105442a8565169a0edc94240bf829205343138048814f0cf420a836502ba2d3488388550aca065c05386fb1f9e2fc419e8f8b04b60e842258ad2814f0cf420a836510aa065c68180bf0bd6029c823841510aa441c2b2825b169a0cf447188e911ea22ec83582cb1f162b241f8845f0c76058205fc33d082a0d9442a8197220e159468183a1169a20c40c683bb017e277456290e92b55063619e8831220e10541b28855032e15940ae825b169a06344ea8ac91f9e0b2c7c583f101461be437b88b5117223ec474891f08ba45ac068418d882a21540cb91070aca2d3419e906b20d222ec46988fb11d2247c4ca8f690cc618f20aec25b07422d3420a833d220e215489b85650b16179c0c6866902ba340c1b288cd1176234c474891f132a0eec4ee8ad322163e248be415d831a10541d0825b0fde44dc42a91070aca2d3433488d3123e0bec0ae863b121a22ec474858b0bce1e5c19e834f07c620c46b2827508224e4414189e5173e2b243af8f4b06c2128c24d80bd132a17fc66c8a9c831b162c2f3841504b621548838565226e2d341a7891b031a09d41dc82831f2e1afc7b1418d92361fac8838797082a215489b818c92370f8c1a783a104b61fbc88387950f2e105442a858b0bce159489b8b4d067a2acc5629391126e307438e8f13042a3d3c1b281971176234c7b188e9123e1afc74c89948b172d341d0891b04b61fbc553810911da23d48fe8ad30b16105442a9107067a10444dd83650bd6031431e883108ba0fb248dc58b04b61fbc8838797226e105442a87eb16062aac208818d93760634a2d82fb03f6433448d49bba20e1e5c20a88550aca44dc5a6833d1176234c44688fb121a247c418822b05f602c44dd4b038fd6441c3cb841510aa159489b8b4d067a47f408488d311ea23b448682fb0c7a0d841dc822b000626ee0fd94bc8c7b47f420a8855220e0cf42f580c5106205840da863c8fd7105412d8855220e159489b8b4d067a340c1b283bb032e22ec46988cf11f623a448f89950bd60314418863d08ba2794892445d88ba117c04e8ea68c7b561c5d88d6b0139162e20a83a104b61fbc42a91070aca44dc5a6833d0c6a45ac3348b031556272445d88d3119e23a448f8411076e340c1b283bb13290ede20a88550cd2441c2b28b4d067a39ec839425b969a105419e910710aa15942c583b516960d847cb82d51176234c47d890d123e096c17d80a3076e05848b5863b139220c46b286f71e950ede038844905930b24ac3425b93023c0c2c583b5082a21547cb8b4d220e15945a582d500ae25c446786bf0bce3d8c1db89d904b61e921dbc41510aa162c1da8f97169a441c2b28b4b05aa234c48f83b705f7105419e83ed28b60bec16443b7a20e26042c583b516960b5420a88551f2e0cf42b28b4d117623a4469891f06c2179c4ca87970d7e3d8c4868057127e18ec4188d6503fe1bdc72684c700520eda2c5cfe9082a3c0c1d08855220e159401a8ab30cd22d345659137119a1fac22489dd088e2bac2bb8b030f2e2b14469891f0f2a0cf45a58b35059213644dd83f115321f3431e86370b4e162a7f4c3a1082a3c0c42a8035156619a48838565169a2b2c89b88d3123e22ec474916b067a0ec41d9899506ca3fa4839c88d10611fae78183a1006a441c5658797158a1e544c0958717620aac0aa878d0f221fa43f584a900222cd41d993ab25b628d2829caa50f2e2a8a781d053220e1e543ef88371e05414e829841510aa)) (q (ReplayFast.packedGroup 6 0xb401790131a462752014c03513ca0e64016802f003e117430d802913b21f3c09387368017007c30d889b0015049e39e874713aa3d344e24029803e499c1ce8835005253b44a889b88053007c933839d1dc602f4014802b024e26c222fc89f003e3b8c30d85c9213e068483a445d806a27944e8868f005600bc30b4399805a00bc39d8399172a27521ccc45d13ba1cec3b2876b13b20e6472389d0873311744ee876513b21db439d802d005e20cca64839888bb20ec60e8457939a177480f443b868a163a20ac4991c41050e30c81430c021bbc03480e324490ede86b9056874728c46008a72874311bc1fe83ff02d2094c57c8b230f150e7e7138a5c86cb1cec38d8ad884a70b0415c817302d215140344095810a021c5eb893281232bd4047ceff10d901be3cb8ab880db19d4715406b81f60e341c7882f037a2c9a027c04b1fde0102026c04b00522c32025c04d0096013c035806d00de094c4f68091142a0edc50c83a1140a3c7c00f83a3011e27f43bb9013073e0d92047c3a1140a024450a801f0746580c257808f012a13c4286439f8122285412989ed24ce20d41e9839e874302441d08a14873f27d44f883b71432107c1cf8862876f024450a8415140a0edc0c6889b14123c7c5e18fd6882b024450a805d142210546868a1c882b02444198a14876f024450a801f140a0e864198835143a43544fa4365aa524194508435d81ce43e2148c60509b6424c1bc409181220d749c2409382da01a2048c365143a3c7c04889e901260e845858a19052227f43a593148743282434294b68523177414889f504a627b4037806d00d6013c025804d082a54a437883a1076e20c45088a0907061dd46018db2882b094c4f689370ede280438d8663197d0db659d92be8127177414889f504a627b44d4806f00da01ac027804b009a1e54049882d06760d141c1834713e2185465984f513fa22e44ab890d082a54a2049c795012602547148a0d0f5628443a2880081230a444fa835d011e02441b64415852227d4129804d0dc50d9614883648823187497980e325e90a461ae829113e20e8c4318411081228644fc8837143a4ad450887451fc10e8e504843b1c850a4612989ed078a0e8c1488a0906ba024404a86cf10c6101c9098a011d2e105221dc685082b1a3c78f43a393d2094c4f683c506ba023c048812b017a0dd41ae83a287af0f1428e435d875627d420a835d1e3228221d0c75107410ede32e8f8c86bb0d741d589f486bb0d741e089e886bb0e7414883b513e10a4612989ed29da0a441ae8a0d23a21cec98a429184a627b4a768291017a28042ea83b70bea12bc1eb8775142240c43e78415906e28721ebc04d009e01ac036806f0096094c4f6862700860f5ca948093012a48e42998a110b8620041d087952ba628621ebc76f0236090496f8722876f094c4f6873b24721d1450842919402094c4f6806f00da01ac027804b009a579ca94835d05224fc21aeca0113fa1d5c25f904c852308f41198627008636ac0a7806901e256342e184c917f614aa129c3d7142a0efc20a8291143210ec1eb8a150e9a218c20789f9082227c4129809101261244221808f05121cbc6c192a51409094e049808f07ae28543a6841505222864144825913ea3c1410a825313d2218c208840724a227c2129c04d009e0f5c50a874d087610541488a19281a21b4049808f0512094c78287ef135202441db81290142183c4568731120e25a437887a5045a0d744294415882a10ea148c29113e20e8c049808f07ae28543a6828904b227d4782821501220dcc1bc83c7017a04ac4f4429187ae28543a68275069e3c1414882150f7a0f5c50a874d20523bcc826443b87ae28541df8a1d07ae28543a68093011e0a2412c883713e9105681f8a108823107c43143d787ae0e9c7eb43d7a70a20d44fa84511f890ede0478091078604aa1d1c40710c50e8604980951df90db607d812886cb11444fa43059e121ecc38d8ffb0ad6574a17dc78d104221fc18283348597563482b42c9a8e2220a118d0db0d95085e03e840305c22cfa0aec15d0cd2199c469415d90aa214421187a111a5050e30c8b8482272e1403440ef82e23f7205ac113028603bc56a815d083e02d4555801f22d62ada05ac113028603bc05a815d106a29ec1cf834f0c4a180405e8d6c82bb044c0a180b50c4a299c1e9883514f6057467e8217246a08f45468c8b2bde28e210bc06909aa580a0aec0b50226050c3bb862514ce0f4c425889f1ac62b2456780ef0a5d050e089815d0286358c533414382ba050c10b8ad5003e3ae210bc8b7016905760a1815915922aac54e81130e821bc40ae8773159e3fcc5dc87f117c105765648a9d0e82050c737883514f602d4089815d053620649458ace82bb4abc54e4143816a044c0ae8143046220f410b814d829a1c72118c0b50c36044c43d884b0eda085e564815d016a050c30d888106da17f20aec0b50c36044c44f877310f6212a0a1c1432116085c5338e8702ba1bc437d80b50c36044c4188343151a55445ea86b10f95085e422815d87262b220a1c0b502862b240768113016a2c240a6c235047e385a0a1c0b52c06186c37d8f6b298e54747d2814312c902d60ae80b5159e2b04089814d15921db438a89b50e362a742578cd0829b057405a814d02261bec11880ef153a) (q (ReplayFast.packedGroup 6 0x3bb47a284db176a05348b882c880fb007c30d807d05361dcc933845f07a6278a03ec01f0c36580c03e937d0dc6052c79e407d803e580ca6390a10c3601147c189e31ed633f47d28fb71be501ee00f800d106602d441a807d136a187c5c280ef00f6024411a85fd0c02132c073807f00d2368415b823707ba4d7a048c01f00fa187c3bb80ef07a6212c4198b8500f6229405a88350bfa180426580e700fe01a46d0880b1dce224c3e6809080f701ecae940ef803e01f430f8b85106602d441a810f00ba03ba087c01f00fa26d40068833016a08d400688351066007c03e810f031a1ddc106800d106602d411c915d145d08e60068833178602d20c6c0b517862972087c01f00fa187c5c289b5001a20cc05a8835031a08d4077c0ef2c1e224a077c0ef021d08d65e191e8831b007c03e861f0c0226d4419805d0506224c0c68fb702ee47d40f8408f94924194525407d811e007c03e8b09047204d459286c10a8e01a411a80e704760edc86b8c7b0ca108d600f808f00fa08e459286c10a8e04d4584823500d220cc1228c0925c605c481b8c9a8473023c03e8b09106608fc12182dd04720ba45838dff1811023e04782b50fc21b0404782b51f6e1f3441980b50f120b6c0bb89bf08090b6e15a87cd001a20cc05a8af511250ad6047801f031a0ad4360864f0f162da43928872856b023c15a933f003e003441980b5031a224c22d8f6b0fd6561407193cd1e190ad63d889cf0f1a3e4c16d8825107a208a0c6c01f062a4cfc0b886551fba06943f5408f811e20cc8f48833016a1a3c61b408f803e01740c6883f0bfa3dac68f86550f760dc2006c833016a20d40068a7900ba29d43e791bf106a003453c805d14ea20cc05a82b5011e03be21980ee856b20d40068a79056a188c41980b514de01746868a748c47017457c8d1e856b20d40068a7900ba29d441980b5011e151c087d17300d1023e6868a6e801b20d40878a711dfe1c5453790970cba188c41a810f14e20ad453a8833016a003467f8df2801b20d431e82b514ea023c3a98893001a0b0415c810f14e21c54537865d10aa101c20f8a5301ce3f32006c7910f26368400690dd1f6d1d4e41a810f14e21c5462d8a6e8e2b20d441980b5021e29c467f8753106a20cc05a810f1dfe1e343c585470e2a01a415c8de48e2b20d431e82b514ea023c3a9878b0a9a1e3438a8833016a043c3b588930fd6039c6748a528fd71814300861f1ed51dae4b382c118f6378c1db47538e2a20d415a8a75106602d40878eff0f2a36843609109112605c46d44715906a18f415a8a75011e1f8438a954f27ae36f42a587af0caa193c507817106e21814439861f0e4b006c8bd4715906a0ad453a87e1021e29c4537865d0e2a48ec3c54715906a043c5388a6f0cba425c77f86238a6a1902047c835056a29d431e8833016a26d45358393011e553c392408f906a0e4c15a8a750c7a26d45358765021e20cc05a8e890e4a023c6b186ed102a039ca7a883f0c01023e41a863d056a29d46ee84d309b60e4c5da8833021e1b0411a8283138e224c3c68fb723ea023a11ac753047e08d463d864d00d2378c82b410f821e0e4c0878715106a0ad453a889f0c7a186c4198da10f6217f430080e3034a068491f86ef213e1704402917b13c61af4614801b2606368c161410f906a0ad453a889f021e1b8c414410f821e20d438a82b514ea18f4311871b0e3a053426d84d30593271c103878d1f6e0b24a2a8f668c4720d4535810f056a29d444f863d0c461dac5c3887f00d11dae41a8e8d14e5188e30d883300ca018c2fe860109be3dac0d2819d0342006c09a8ae924fe0ffc31181d30dd1043e41a82b514ea18f4419810f0169052e41a814b1f6d1cf679e96028e2b20d415a8a750c7a186c41980b519fa368438a810f8ee2043c5358725a26a29ba38ac835056a29d431e861b19fa1bb46d08a73113e53b493383d3105231149268a6b00d213c4a39887e8ddb1d945d18d56856b18f44268835106602d43f78e61290229c430d82b514a633f46868a6f1dda356a15ac63d106a20cc05a884d0fde3984a408a710c361f3c1a786ed14de3b8cb018eed1e8a136c437886d0d06194405b8a0f033a382415a945523d6386a376c8331a1a02d231ec833016a20d400f8a6f0d3218f46358a748c7b20d441980b5003e29bc5368d430c7a18ac53946e3853604f231ec835003e29b4537866319ea3772315c04b00523cbc34c914126ce470c45e89491d0a1bc434c86630e4a13d4aaf85370c8104b63a78bb8811f20d442687cd106602d4047861b2c0618047a284db03e202dc50782b5047237dc096462394421af4374414b8c52012444f805d10661f340f5862302961ba20e8ca5f17ca2b1a0a5c8390c5201240f580b50d06074c0e881cd029607c443b462383d6227c31483d52c3a054440481d10dd9163e76c88508b17473c74d8a488a5f2694943451d809600a427881c28a1b31a454444c99d0a29fa251c9ad158511762eb8e8088af1d745fe4399885e45a2093c61d11223dec8b494ed0bfa4df48548438805f1efc6d3402d90963f04413402b809619746ae88550c82191416b855903163f3a014c457005600bc01a89e5005227443478616805300a44ee802b005e00b44e2812722a62722016c02d005600bc3a58735105632ca093c02913ba) (ReplayFast.packedGroup 6 0x2421b5c82d075a0fec38a8d8f041900b67528614801b2ef41208ba3082e1baa005c02d1066002c70c800d178202d214dc237041905761b7836b0551053615a88fa827b2ca403d405d8bba296a016c00d106602d4228805d0c4a002c41980b5027a1f343e78dc5113e1dc42e486e3005904f643780b4820f08d4048405d80ba003441980b508a2002c2b4813d001a002c6a18833016a435465a8a9080bb0174419800d02ba041a0a5d3b9155d041e14d810710662d7c05a405d8c52002c0068833016a01741ea814d113e212c0068833016a11440068833016a002c0a5876522fa2abc6d88a9083a306d4048414d820e5104228814b0f9e096439b92b125050176005800d106602d441a805d029a2f220aec45101690536228904f029745f4522405d801604f40068833016a20d402e814b029a11440e8815d20bd07467f181d082bb0cec6a18e28829b15c48be8ab482972ed41c98765113e04f438d814b05c653d412285c7003613720a5c89f0eca052c410413d8c36057409e8765029a02c4208871b28aa134c06c8600829b0f3c0ae813d0eca227c30d814d07b10f3e09e815d0c3633f4376413d82ba0f3c09e877307a6499a09ec00b001a20cc05a813d21aa291209ec15d027a0f3ca76800d0e4e28c45ce8a948e4f057409e83cf0c3633f400690250f9a1cf21e7c15d1066002c00680b500ba2f0450d8699079a296a1a4c72722721c320aec00b106602d441a8349079e0574ab9443b8d6201a21e7c61b10810d261a4876d029b0e4c0a643499066002c05a883506920f3c0834349936a5104419800b001a02d441a89fd08760d221e7c7cf079d27f65228d0d149510ee84c8699256230045164349936a20cc05a886d0f9e37549b087ca82bb1a641a48ab0805300a421d404b80960572053c0290096029a446c04b111927ee0258fce8c0700a4025860293f3012c0148c0e93eb012c0148c4893e300a40258b8c93df00a402591e293db00a402592a893d3012c9a449e58052012c92049e38052012c576408d809600a404649dd8052012c60249d9809600a486349d58052012c58249d3809600a463649d1809642fa0e2c04b005207124e6c04b005246aa4e4c04b0052461a0e1c0290096070a4e2c02900963222166c04b059926fe0149040842300a402582109377012c69f49b98052012cb25496b809625aa009c04b002526c602580291e9126b6014804b1a0d26a602580291981269e014804b14050fee014804b07f5269602580291c612676014804b13a50946025802904a12656025802929a926460258029194d2626025802916712596014804b218925460258fb48c8700a40258642830f00a402581868eab012c0148754925f012c5b7491b80965292209c04b0825236e0258c7491b300a40258de68d6700a435948d78052012c78b48d38052012c90f40ff809600a407f48d1805238521f4c02900960fa2467c0291c01042602581088357012c01481aa8d53012c35448cd80964d0a465c04b174922f60148c20917700a402596469173012c7aa48b7805238fa45ac04b1d3922ce0259322916300a40258ff6915f012ca3343cd809600a41e648ad8052012c8cc48ab80524caa452c04b005257e244dc04b2015225602580291a95220e025802924f1174e02580290ba52206014804b1ebd21fe01490ec90f700a40258b6090ef012c01495ba90e7012c014957e90c700a40258e4c908b012c0148bdc907f00a4874483d80962d5a41dc04b251920a602580292159206602592a29017012c4974809809600a457d48058052012c71147eb80523a7a3e5c04b0052432a3c9c02923651dde014804b13211dae014804b15fd1d4e02580291339095601482548e4b012c01489888e2b00a46c246c1809600a484046b98096401231ec04b13f5188e02590668c3f00a478d445f80523a8a22dc04b1d5d0f760148ec6876f012c01488d885d700a40258ef485cf012c0148e5a85bb012c7b142db80523f42164c02900963dba004c02900110ad601488b4847300a44574237805222ca11ac0291159085e014804b15d50836014804b11b506d6025802911ad0636014804b117904d6014804b11a101de014804b00ed043e02588ba81df012c46940578096015a076c04b119d02de02588cc8123012c465407d809627ba03dc0291155007e0258aee801701ec0058833016a01f404880ed01de54ac00f80b719d2224a00fc09100f601f4a63801f0c36580c00588330ae61f2c176810f0fda1e0c18b95cd2a39043e03d807d0016024400f96030ae61f2c17382ed106603b40778ee30c3602d441a89a71b9206d47ce86511fba1a0c9e840ef803e186cb018cfd07a603bc2b98f5723a503be1e9801f0c3633f403e94c71dc6002c41981351a3e01fc2a3823326e247644c195c281db024403d807d298e007c30d96031dc6002c41980ed19fa03bc09a8d1f00fe151c0348237166103be41988350ae60baa076c09100f601f4a63801f2c063b8c0058833016a54ac45888930d72004415f9347016e15cc03482ed042e573477b83171b8102dea63801f0d72004415f807d1dc6002c41981351a3e48148e6878d0a8e07c443a8983016d024603d807d298e007cb018ee3106602d441a80ed1dda136c0a68b0922e2271c43a878d0fda4734790407d803e186cb01807d01da))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec285850f28ca04742038d1310a5277e3ca90b710a6039c858431f8de22e549138a00804f002c53b89df14e6009c3ef87ab0f1a331c535876309e20c7c51286330076225c28885a3265d0c7e4ef8a73004e1eac6638a6b006a29bc30e8c70804f277c5398275006a29bc0058a7714ea1d7c18f8a6b18ea1e543d990b714f206144288d5d0cce29c430e8a251c0a00ec924802718863ffc5f04c75806a29bc4ef8a7314ea0c7c535800b14ee1d7c13a8c750c3a28943c084f10e3612bc66c4c75806a29bc4ef8a7314ea0c7c630ceff189d0c7e0058a770ebe09d431084d90c3228947028a711dfe49248bb8cd303c203d46168721042a2d3c27a807d050a0a1c18f8325023a0b6c3674c2d8f2a1ecc6ae8a7893bf09d401a8a6f001629dc3ac89df14ea318419c8c2d0c42186451283df14e23bfc72b81e51cba49240f084070d9e26fc9568a6910ca01943ca84791886294c181916f05b530b64ef8a7518c200d45378a6b185a1e545858c71995e29c2616c00b14ee0ca43ac8c2d18e229c42938a5298c3277c53a800b14ee1d6401a8a6f14f232143cb865d14e2187430c8a2514d6425c01d8c2509e22d3c6598fb9208a278a4efc03514de318430c8c73264a223c71d89de98e729c453c8c6d9aba31a63d086f12411318601a909718c2289430e8eff2955318653587ef001629dc3ac803514de045431986bf2492313c34b86f109e2489c3214c4f806a425ca55485f8c0217f407184db282d1f9626d909487eb11bc23680110fca1eb43c683f510bd3126522803514a111ee002847a986f214442a923d05ae158c4fd4c219842199c05b4c21953e19d405b46e3845e214a184c44f06121232117c00b1566275c5228a9f0cee19d43ca884f0f3e1e5c11780b7155e24446048c0f14b6090439084af0dc630760d58a6e8dc7579c05e86e2981f1d14791835f20f20cfc8bf82630e6508be54f86770cea1e7c076890b0f2e002c55989d7045e2234115833f19da17ac4184c098fe627540d7c48b035e124a602d1e50e6603b40fc90cc97fb2a7c33b8675106222344294bfb95ae0c8c2108453160e124a589c87b012202dc43789cd11fe148a50cc2592461275e1df8d7b0ebe0ca44eb8c0317fa122c88c84911432213c05b9281188633ec47f894d0afe16cc5fd8fa3106e2c4a5fec3bf0652300c3af89d71af62ff47e99085188602dc42788ff092606bc0f38c05129a09542be82ff179216ca602c3bf06521d7c6018bfd1886213c24981af13ae3f4c05b88ff1af6079c04890851a861844309857b023a06d417f8c4e9807108ca754bfd8ebe275c5fe8455089e2c4c41b928093af1e744eb4bfd86061f440da90d3012128661df83290ebe35ec2459119223612444278c4319f615742bf8525016e23fc5fd81ad14312fee194875f03ce2f841808bc897c31fc42bf8853036a10840484bdd83ce124a5eac79f13e6214a5e4c3c31db52ed61d5833b06c2450c6778db901da02847de4bb1875611448da8bc0974b01dc4934b9f8e7e48541c38b46973b4b2c3004b8d8682057a5c3d1c320a206d24a2c237128920ce34c86f10f9656fc724921b0c8213d44194b6f864e437a5b4c0a1071505460f5810b02a12d8634c8b7b1662191447b815e96af033c15a88e888f711ec26242bb9aba21545f282bb273d2d363ec8b308313028c0c4815e9697160c5354b3f8d9607944f24b3985ae27ea4bbc1a103e916464bb856f0b212cd62608661187d2cc68e19367042d2c9613392b2960f2c1c0f34b2397122c22586c18d12a52c260da95ce960f04d44814b058b66015c4a94b0382da415a0a9c153157502e60cf80b895ff22b42494afb818a033408348cd9ade233257acd010fe22faa577cc6115252bb60d282ed08752bae1dc914494431dd42e28532943b03bc49345b991e20832171c5bf0a610a9e20f836720f202f4639870c812f010c1e585b900d2025c26582a704ce563490742a7854a0b8c15345b989aa16e42994a1b9c2231ec35b81c702a1286612c838e93a748f45f289d315e128564e68490942334ac91e85d516f62f944ca8af108a6274a097c12f153e172431383cb00861dd40a78533017a12bc371cd430be904be54f8d4301e2172431386e3155e311c30a87670d06139c298812f0dcd1b8e6a180f10dc62acc54f899f0c261a0c5088897113a2adc55a93691a5648f44e44a118b92189c3724a0d8eea48e20bec811039102561ba83732b36100c04a80eb033a005c0be80d694131f5410b4a05857238ca501c9c71df52806106891304c526de41789b68ca71a0c3298e1888f7015c49f447188f61fa423849fda42a2342419c8330a6d11ee98b847a936b2a443428a92870308cc1c0489f80fe1802425c6b3042d21069be8af8906b3e1482b47c38f86458a419c919042d1dce07283d104820dda325c4db0c951dc63b48473878a4742238c47108e51db613395228ecb171c2ba473d81ce57dc034472789b224dc2e7472383ba22b238ac6210c0d1bb652d91df150100be12083c5005e4762325c7bf0e4518a68eb922a8c4b066416e461b95a64cd4564416b82ee0ffc8468547193605ac0344569892a01fa20bc7d328590f66127801f2566027a1eac50d10610f4e55e94db0d0a00d455943cf8c96191c3f5865f01d90eb60f181dd2a2a02421c9d369247a) (ReplayFast.packedGroup 6 0x44ec1c98a9f0c32227c52d8225054d227e29c889e805f06344ae8077124e284452d8dbd037e29143ba8503090e002c5598127156e1fbc34183c5141a28b46f48a81005e2abc9b4832b21062722508cdbd037e140c243800b1566049c55b87ef0d7e107c5088a9f0c32344c6efc85522764da433c832b180536f6281848700162acc0938ab70d062a445e08d2b26ce3f9c6de8a5b083e262c3a584f1174220ac2f0873500fa264c5004dbd824e2adc3418bc114de34ac443892f9522002c5598fe7131634b43a584f1174220ac2f080f10e6a093c03e839b078a2912281cab5024e2adc0df86831bd236f2093c00b156624bc52d883714de0eac35f8127156a140c6548ce517ca2bc46eec1970aca0b5416e41279bba2a4441b8a6f0d06262c9ad81271459377641b8a6f00162acc1d581bf112e1abc44383e10b92345452282591a363772497c00b156620dc53783ab037e1abc44383e125a22ad409c86af110e0f846ee4503906e29bc35782f10d063a146238103125e0d142814139888a04e26eec811150106fe0df8ab7106e002c5598683156229bc6ee8a910eba26267f384f1201e185c3e889889bbb2ac45378ddd156a0874557901314de377454f8ab500162acc0d58ab09bbb002c55981bf156e1a0c4488db1155e02043788aed153e350c7428b5109ea220c71d8a8095db45a4585861915da18026eacd7b14b5372697d80d8837f06fc5584821978229ba36cc8210db2208a09cc343081e346c70783eb049e04e205ccbd7017210126ded2b51501221e3418443110e36f2093c1271a8537160058ab3090e0efc1da83c1156a291452d8a2d1b8310bc9994dbd90e22ada1f0d55d07c22ada6d8d01d257636ae52d8d01150136a62f08830840f56c410342538b921d9c40f4093857e0ae412980110a8215240494d8794de28b46e78d869b0b00ec27886430fb63b044374d3f80161d3455944e58f4202da21dc06708764b5c2fe44879a7e121c2728d7b153d2db65b6889e9af7002c55983c11ad9315e81781b5021113962f38d3f073a315c2728aaf04820ddc05e8d430bea12bc76144e580162acc6bd800b156636a408a8d3f090e315c13a85e70d7e0e740058ab31a8632e45588a0d152212fc3ab8c3f211219d49b480b709c9315e0058c571565121e0058ab3090e315e1df8a44890f002c5598da91a7e121c55782411b0a21346718c57288d121e3828aad1b0a2a7c4268ce31a7e42e442887970f4221541ce84070846121c6d58057097e254c1184dab8be217e405e956d1d5136160058ab31b0a36a61d58a6e9b0b002c5598d85156235ec69f839d0ee642cc55784070f2e214a6c2cd3f00162acc6c28a910ee22abc3ab86f1078228b40728c8b1b4f085460c870c9b0b34fc0058ab3277a35ee1e08a2c9ad71bc472489c89a7f002c55983b514b5140e080863c843b002c55983ab0ea21e5c69f86f1000e097c1a2929f168e35545ca821d0712113c4ea893b1af6451c371944d1ad6179c28184c29af7108c23f80b70ab620026b5c79700162acc3a88cfb148a20045a381fd24be1bc46b58a5b042a419455b883714de0eac1c6838908fe1b8c6bccc8b1b9d35b6a768a2c9ad71e5c10f8afc9ac7113c10b4d3f80162acc3a88c851a7e1bc4a264d3f80162acc3a8879715e2296c4298421080e32140cc837d1a7e2d1a6a5d25f068a0e2269fc91b042a09d495b89d69a4f51343124d1f8de2344e7a68aae98f3503403d87330e6207e431e82391f5231e2685c37d153e03143e7807b0e6639240fc8a009a030f8c680906d156e341e2228ca69a0310240058ab3076a123419e8361031e450c5f883eb1af23e4267cc921065533d6a668ab499df07945164c4b955e018454886f30e1a125c2ef86190c422ab46258fd5106e3862382c00b0e7e2aca37fc85305aa02444a085d519ea33bc38286ff0bea20c40fe80a5134608d267ac2d513f533be42982d50e0e27ea674c6f9046d33466688675254d33462f38d4305a6108c076841f080e085438085f529ce296a380c4b90e0200a44184cc180160eac5594cb9997217540369369012220dc55b91651a56335c0da4cbf906e2ada414c3ab0ea203bc414890d136631ca65cc6772222451a4cbcf31132e349c3fc483d806a002c559883d194f20dc5374c89806a002c55983ab03562a7c644824129da28b435489df126e2a42644c03500162acc4348c490a3a404c5484c75955e00d45644c7382060e2c630c1bd188d30ce2fa9089019d30b65bd919f03a12f865f28aa8942f1e443c693170b32285a581c5fd0c0213546f1806888cb0a442fd872081f301dc2324027804e18743108c60804f002c07c863301f2009c51e8aff9dfe00d45388a2514de002c53b917719a649245a781e101ea13d458183c103ca3e845f08a73185a2194619840715fe29d2616c6f1001629dc39f87950f5a2d1c53a8bff11712f866168936960729c453c8c731aba29cc3ca893681f3002c53b861914d61d2c01a8a6f01f229e458588911c761ecc9388d0f1c5e29ca07cc61914d613c4512800b14ee009c1e08035212e29bc65980f101f241145a7831f14e62f84529841f00022bc45348795160631c639082151fc92c0e2fd84db09a6081c15c82c1160601a25f0c00b14ee0f0430c8a6b004e28f45db8a750482277c8438721095e)) (q (ReplayFast.packedGroup 6 0x1fbc13a8781153e0bb45579085188616b412a8795127604b4278940d105620b411c84c70e3a32cc0508cd9042a28b41b194ed14b5050e13b8b5f08aa002c559916501722a443ae814307271f3c88584f117721cdc37c8a0084ef2ac41768aaf00162acc0a18a6f04ee29143b88a5b1a022a0495a8ab501722a4435f83931a562114229874b0a773cbc281c4f109d306d489f887287272ac41768aaf028629bc13b8a450ee2296c0058ab31a022a0495a8ab5083e02e454886bf17ca214c170856508a611541c9895105ba19e40da925705aa25645c48367127a04843a58d948727107c02881df131e362c932833f124624241154277956202e45488a9f04ee296ca768a2d299a2ad41c9842310aa077c0cb8bda8727002c55980b915221d8c0a18a6f156209dc52d82ed153e1afc1c9885510a2101c2109213145a00ec27480ed00ae24f44a98eeb1b2913a63b1855f0ac63b5a1c9c00b156602e45488763028629bc54f86bf0726214c20384210c4a484c4f485611dae28b21c9c84f0aca0b8416e867908aa495c19182d5072509de0058ab301722a4435f8d0115024ad455a8be515e221142b2845308aa09dc16e86790442495c191839392ba0f6c48281e684ef107c0058ab30ec6300c0cb8ced06ce3e3c416834104ee26b439a42ed8726002c559848701722a443ab936905da2a0435f86f1227647c4b1a906509d2101c42a82e105ba11540cb8217036a24a44908ddf18a6296c2158a9f00162acc35f839320ca121c05c8a910eae58d437891f109d2101c42a82e108aa06d449082171252377c9b4913b05ba0614426844129da361451644e987264194558800b1566121c05c8a910eae58d437891f122764da41768a810df6050c5378a9f0d7e13a442a885305c20b743ca844308aa06146018d5107fe0ff410b81b506360ae40498929124201a46ef85c704ea15d43bf84cf104605cc7db44e9a0ca002c55984870eae58d437891f122764da454f8423083e272407680ef14b611547d188e7124e484c2488a2d065612f601d80d287272ad41768a8100162acc05c8a910eae4ad455886f10f9e2ee2187c3291d9608946658f3485db02e4548800b15661d5c54f86bf1a02296c6bd82ed061e103c2058ab51a560e4c4838091097a533455889bb0b5a1c243888f3523ed0e4e2258b81036a40bc1a6d4cd15610c3e2258757170237a465e848d091606c43c982f9036a246449488fd1242079c187834d01220e1c90a82c7259a1c2a1a6c2f900aa12f4195950d0fea1fcc87b867b0ace13a429d430f8eae2e041948d8485db340452d8a9f1af6112c206848d03be35b20dfc0650c3a038c30392fb09bd050e4708ab119ea002c55980b915221d2c0058ab3153e02e454883ab156206fc0a18451248a265452d886f0f9a0bb418788510f2a10842038b81069a2abc3d0809101da0e4c1bc821508c601840da80291b1d0e4e07380691bea171c03f854515d215d21a6c37d00161bec18c80e700d215444fd431986f20dd412094ce861f10842038a9f01722a4435f862513d215442b0806901ce0de47f9800b15661d5c69f8aaf04822912176c00b156611441d586bf10aa0b86176921510a5050e0058ab308a20eac35f8a8102860d0c2078f8b05d906fe170840f037e2a02170c2e1058a002c559845107561afc176d24527be0b720dfc37d10d206fa170c37d10d2050c42a81bf880e281418a414396e22a0205cca9f005e002c55980b914de0eac0a18ab1061e2ad40df8ab71b2e26544378a5b0f9a00bc1878ab50b92186444f86e703ae12342078a811da237d20dfc02f0631050e53781bf156e0b840a18a811a0257bc6b68a5a82871f34176846f08da00742de82ed08de21f45768143156a3aec10e8aae85db18647068d3b057214e2170c6191a3e002c5598745075635542808731167a1ccc130940d09ee104c418833b068e296c31e823929da230451680412b022c9a0dfcd9716bd02e654f81bf069a2abc55888210c322ac455782e105da2c2c29c8ab710ca48b45408ba7257e10cc16091db09aa2c5c50b85990c0e084cab387ed193e093405c8be685db019c03186d9156a4ab4ae984311b550b865578ab10a061eec17682e1156a41941c94503955e2ac42818821956a1b668328cbe8a071e5430c87b915f2140c29cc5391605140e1f08607095e33821f0ca0f034a039c6e58daa87272adc41e907115010d368098a9e837f2a7c0df8fc3155d06fe0178a9f061e2ad4243800b15661fbc1be86190a021afc39f86f1037e214c42a87a30f420b748de92450326300c44b82f7156e392422a906d0896083403b893d124e49941a6822504ee296c925889f10d642f21a6c2a70e1a130c002800711aa126a0dfc6bf001600bc54f830f156a2acc39f86f106fa1404203840f0846108420f8a8114b6349c42887950f42024402b893f037e1c342618005000e0d3424d41bfa42628b40058ab3005e0c3c55a84870e7e1bc430c8215288e0de4522804501ce06fc7bc883709ce2adc39a92271c9209dc4d3845520ed06fe26584d5040d049e2ea923d185900be6de81bf024e2adc981888707c21a0c4108de91a562e845409367005e09d46848393155e1d9c3d586d88727002c55986830a06049c55b8ba11a5620849b3802f0e9a37a454083e1110e38340da8dbd090e) (q (ReplayFast.packedGroup 6 0x346e28a81014e2ad4585922d156d04be0538ab5024e296c0058ab3003a175409783ab077e0f045378a45145a579c12080bd01c22dac0a5ceb50e4104be0938a5b014e2ad480e8ab7005e0074006911d222a34ac456848b025b101c7cc4127814e2ad4017800b156600742ea800d076a34045409115025a04bc557812725761f1c4488865156e101c88e848d091622b435181ad0c2504be096800b15660ed400e802f001a445405385d50d7e45bc44d906913b104b60058ab3003a00342a88127155e1e64260929e824f340454080a71ff22ad208bc21521c5029e0058ab3003a003460e8837001a00bc243801d22322adc6959165024d00be006801d005e2ad40538aaf1972087453740a7801a002c55987450016007400680a702521fbc01788a1022e113465341298372318208bc117005e2ad400680a70fde002c450883d10d2007409485d50bce1afc1178675132e085c0da88d301f223f45938677115a30842108bdc822f00bc55a923b005e2ad400680a70fde002c450801d025230fc2578be514b61c8410a8241148a0ca41428259194d00be0968a5b014e224455b906d08aa114c228884d003a002c559800d0252175435f814b080e216c21892bf086615440178aaf025e45bc176889b060100be00681b30df6154452d800b156600343f7802f0f9e50340e1827506523fd484284930b46075c37382e10a021e0408b42e1803a2a443138a2d16e64a5c45b41c3801a29141c98a9109ae1dbc38d41b380162acc39d875d18822a420a5c8650f2a3e64097c12d14b6029c4488ab708aa114c6cb801d00162acc00681290baa1fbc557808122de265c1708217222211fc05b9117100104b60538891156e41b422a8453085e21943ca801d00162acc00685d50d7e1d143e789970ff206d44679117129606142d98b6b029504a62438ab511222adc6e2906c814f002c55980a7075629bc6e2906d197d029e0968ab5003a002c559800d088617543f7802f0d7e029c55b888b1b622c2c3e68aaf01021e5441b87fb0de2265c53783210e661cc4227812e814f06cc0e1812d156a00740058ab3001a17543f786bf1b2e114c22a906d257610bc95f8aaf0102296c2a8916f05c246b417680a702520c0661c8b1f13ea03fa176d089019a1c1c4d442e180162acc00e800d22de17542f3899720f606d4106821f044a342c03541c3880e06ce0968861156904b600e800b1566003422185e7005e04b420384230842103c20f847f1502296c0d989d7045e19d46108a45129a070c3e687d1111621ec55b41c380162acc00e85d5001a1fbc01786bf0ffa1fec2d180810eba1b941208a910b66189ca238dcf133d06ce00e8443187e30e405e8d5107fe0ff40498851095e00343ca87970f3a2abc05b80ed127a1c6c390878b0e76519410a87cd148a0a143ff828b05fe09542849058825b04b442a412f91a6236a096c00d003a179c371400d801a29bc65f8ab1001a29bc0d98aaf0f5604b4243800b003a179c35f8ab3247a070c5de8a5b083e2f94578867513f60b54170874b152204bc935836685c32bc4168841f25a6336c0d78e4913a5070e558812d0016007491e81b3155e1eac2438ab30d7e29143a68cdb0baa467c66b8d2b185a2fec21083232486361437f8a9105161d9c0908eb50e3506ce096800b1566007491e81b3156e4da40b0ccd702c106ce0068ca682c334ac4e4414386b617d2096c34d156904a62f780251135029e2f8870d044e226a035cc39004a17d42b084b9012208dc1a08ebc801b2ac40538a5b001a4b4455a400d9562029c52d800d08a2002c55983ab003a179c35f923d10de2f045c0806b0842118c8cf812716260c048ba406b891a214c2458855242a30843c9400d80d62a4400685a300162acc00e85d509e2555c3a581c3208a30042858511020212c401e8239118100360358a91156e225c0058ab3003a00bc2ea8cb309e21d2c0e18ea5148a1bc40068aae80d72adc44b801d0b921754280800b15660eac00e837d005e1afc37286eb0c4e075c5168dcf192a43040608615133e04a427a872d0db60d14014823912c62304352804104b201aa05cc44508120cec75e8e651a360d844c983ed018a06cc0b0883111f2176411b40a79562340454080a7256a2ad2053c41f0676002c55983ab003a179c5f288530cee19d46728c7f0bd60b540538bfc803b1afc0058ab3153e050c0968ab7003a296c05c8ab5083e20dc5378f2306762f944298ddd06c102e600e8a5b153e050c0968ab722d222442038d0115024dec41b912114dd007654f8143025a2adc00e8ab101722a0441e8527156902e605c8aaf153e050c00e8ab1025a2adc1cc82ec81732a7c0a1801d156204b455b901d017229bc6448ab481732a7c0a1812d197d007654f8143025a2adc968801d155e02e4548800b15660b84540883714de13c40e18a450ed20904325835d16890b8654f8143025a2adc9688ab5112e00bc35f82e0803b2ad454f8143025a2adc44b802f0d7e007454082e1881e2dc41708443196d007654f814300162acc05c8a910eae04b455b8897005e20dc53786f11dba13c43e68d23005a222c209846f08da15dc00e42ed956a08746534277a3ae136c390836f0c09050e0058ab3076a3752096c2770f9e21b443782770f9e050c0058ab301722a443ae8ff508a6) (ReplayFast.packedGroup 6 0x345568d0115020ed43a281070716110c236846f08d636e4462848b091a48545038a6f06421fcc0ee85770676355499e821705d60d840508ec88717041c0058ab3076a1d1455a8c1707161f3487381a9073220b419f834122fe18f4398439980162acc6808a81156a4afc2a883b506be08443e48a9e84230b5475e809111661bc410f821087172ad40058ab31a022a040838c1708664afc3ca83b51c1a0cb41b080bd10222c5c3c583f90a8215142b5905700224cc47c2926a865b0cec65342458e5a1852108c45f106102ce0598107880e1e544328ab48167002c559800d155a1d2c55a8ab70166041c2d585631fe502ce0058ab3076a0034556874b0a021e5446281e30886124c18d82f704222ac42d88baf10ce1b440de819706c220b419f8341016508463ef888f11162094196915b0b95041e0058ab3001a2ab455a8d0115022adc122821115621f7c44783f5020e222a108c3b50e9616c4108838b116509160058ab3076a0034556874b156a34045408ab71c76223c55885b1048a0e2e90a832705aa44a40d78c7f0fa61f4407c42458b6203bc02b80b712de257460487a90cfe1d547d78c66841f002c559800d155a0ed455b841f041e2f9442986730ce21d2c122913715e616c407680b7122630248428c0f06032234602424580162acc107874b001a2ab45f286710ce6107c429883714de32a416a80ed00ae02444fd89490de20e2a083c00b15661d2c28083b50d06262c7f384f1105620bc2f0873506be264c16a8106841f0bb400b8d0115022a445788795048a0034556800b15660bb45488d9317ca19c4557906b00ae2524077892701da24f404883b515e21e5410786f106024c745168621054e0e2e10f8707117a268c418835d868208da180caaf0bce002c55983b5044a3db41538c4b098509161a784d9126e1c841228a03110a3aea107c00b156634fc39f820f14890bb6426800d19c62f9212dc093219d084625f86f10e7e16c490c929f044a089c10f89f90a26084422d8934841f24dc5574209965a0e3c416882f068a0d1c4db82610a3e18f20b1c0bd01ca354c516401782c6082400b820f1502340452d887d24e1083e43e8e3a84132ad40b1801704122abc41b820f15020b049cb87e916823aec3c6856d00d21e541f0885315e2101c0b28a5a841f29bc243800b1566058c00b844304b60d0c52d9405071608ec6bc8a448413121c0058ab302c6005c22186f104122a0412d8a5b106e29bc1a18dc3071629146e78233191508260058ab30e7e121c0b18017088607dc0068aad05824e5c23587e90f1a49145cf879510a2214c5a38af10ce2101c10a891b0412296a0e1c00b1071058e00b8443156e04be006909a802f0034556800b1566005c557812f156a058c55b8cb103862a048c08d8d201227220e1cab7001a386485e416380162acc00b8aaf0e7e04bc55a86f1003620dc53781631c1a1f3487387df24961cc4a0681a9156213dc50f83d882c720dc537800b1566005c55786f1150234046e18a5b148a08cc6459276825f00340978e1902c604bc55b81c315621eb4a37878c838731ac55b4163825e0b040e18a80825f0bb452d830115020d740b1820f106e29bc4e195ef025d0d766608ca682c70bb452d83011502005c557816300162acc378801b10f220dc6af8a6f0aee0d0c68d834d882620c2180c2c123bd0bb60b18d01150221e470641639c7649c46d54017802e0bb45408d0114b6058c11d82e1156a0c044ef8ab1177a291441b895e85c31ecc1704301801a2ab455a89df0e4212bc26c8ccf15210bb600b801b00162acc6a88c9b080e067c85b820709b609dc3908a5b042a3c8c65340178036070c5408e0d1aa2326c0cf8017216e081c98b806709b609dc7df8807257611020e1c1c3156d0b8611d95d309b63ac20e1c3e3001a2ab48368b7c836746044e4416380162acc39d8d3f0e7e0c1c522860d155d04be5168c8b1489049e1da8051083a3af40668367105e0cfc1a085f50be612fc2588193046a124c4838329045502ce4d68730814f085490e8afc805f32fc537401d83b203dc092400d824e296c0538ab5001a2abc017855121263e62006c12714b6029c55a802f0aa2424c02a800b156600742ea800d0ea21e642608c3f0bea157405e8cfb0ff21c243888a451e6220b437a821504524ab4a23837b120e40e4537839d1b9e1b02017c12714b6029c55a800b156606cc01783bf0782291451687b921264cca017c1b30f2a002c559801d001a1fbc0978081155e029c0938a5b005e1afc88a8163148a070c059870b042a0e1c44d8c0b187102ce0058ab3003a00343f7812f010217540d98795132e00bc88a8aaf024e296c0538ab50d7e20b437a86f32382224455b91651a5604d41068217115a23ec48182370d6602cc248416380162acc00e800d0fde04bc04085d503661e544cb802f222a2abc0538ab50d7e0ca49948c4319f61244203822f105a1bd4379886111222adc3eb8d2b026a083410b88fb120608dc35980b383ce030407a8163016508be3858beb070e2c120e1c00b1566007400687ef025e02042ea81b30f2a265c0179115155e049c52d8275078a0f445378a2d165a20a44168387253106ce0d981c2843b0d2c11b41c3803a00340179115014e2ad40938a5b16162e9c55b8a81223a40bc695884a8367)))) (q (q (ReplayFast.packedGroup 6 0x123472b8443148a0ffc1209540838b0714337866b101507160f288c90da232ac2d485af101606542fc8cf3003a126c017d2f7042d005e0e28017153e002c559800d155a00bc51681e5078202cc52d8ab7156a338c91e9243190a2154428820f00ae20dc4a98a6f0462334425f87571e0107160058ab3001a2ab40178a2d03ca0f040598a5b156e0714203842f091a341c54041c580162acc39f8c17002e2a7c0058ab3001a2ab40178a2d03ca0f040598a5b168e08545ff8379017a04940408709098212e42ea88310be607f4055866f0eee246a040c82b21e900be0068aad002e2a7c0598a5b156e02040e2870510b22ad40178a81085e0bcc19683d1148a0b649928ab085b3002c559800d155a0ca46218cfb2652124c0d783030886078c37682db0556088c16c432d86ea038495642f3873a2de2017c00b156600345568081038a1c1401783ab06861114617848d09160fb41f58d4b03c602a416382f2838b1bc40e2420f8f2a15443d08799156a2ac48498c34838b005c6a181c5002e00345568a9f010204540598a5b156e38b4418883714de0d0c8c1834515020cb42268357041e078c770866f21121b4425c823904a90d5e3ca87a30f362ad4558842f18690cb6716848d242a078c107c0ed12ca239c619420583ba04a424641c580162acc55b83ab194d02060598017015a2ad452d8407038a21943ca808125f2083a040c00b15661bec55b8ab50166101c430888f010221943ca8017153e0034556866b0cde202c04882051afe1bd42f442058de21c2425c88aa838b00345568017153e08140e28d431c5908160ca8204838b005c54f80b3015a04540e284b9065a202c04882050bda35fc37888aa865b005c54f800b156602cc0568ab5080e2adc20582d305ae2a0410780bd0be620ac95c8afd1561083e52d93b1121e29120e2c5f10bf220ac2ed80cf11d2043c16982d70e1d02b608a800d153e330c210842310a21e8407688e7015a17c476685f8815b04540068aad10a2108421187a101da239c048884d097202b400180cf163502b642887a108be43cc4ce85f2809f1d6c118803f09120a2a00bc0b314b6013c522801701ca02b42038379042a30647b640ad8166296c00b80e500162acc0568ab5009e291437d8ab710a61e543cb93bd0c0a2ac45488f6b0fbe1e3cacd851d18fa29ba00bc00d155a02b455a8487009e291405985e7156e28b40f29243002e21544e5848d0ce619c418e80ed016e239c069827d059220dc6c34017815a2ad40058ab3001a2ab4243804f148a07949218759002e02cc52d85e7080e108c378820f0ce2213c0768b470e1224f410a81c506f215a4261420f83ca490c6428c4d2b721b4407680570afa239c4a984bd0b69013e0568ab5090e179c0058ab30166296c0068aad0e7e1bc40278c8510a2215485c87a1080e108c076809100ae239c4b9895301fa28b40f28c4d01a61b44118857d0a0e489c3ee8b9881fb03949d8404f8166296c0568ab5001a2ab413a84870ce619c407e84af038a181405e80e5145a07940959243009d03f60058ab3253e1e5c3d180fc838b00340058501191d03f60068aad0ce619c405b892300162acc39f86f104ea121c94f870d109e08549328c8b19dd02b6378800b15661bec55b80b314b64c9404080ad07560f0453780fd145902b655b80ad194d03f663e80e51b4d02b60058ab3156e02cc52d9325156202b41a28343068e2a0407e8383038a029c8bc41c5801a2ab405e80e51e2a28b207eca5b085e0df40058ab3264a2ac437d8081001a2ab490e8afd0e1208541c39179256e02f40728275145a08a40f2812b120e243411a88c709660102056c00b15662adc0598a5b264a2ac437d8081001a2ab407e8795002e02b45d38a80815b1e5441884451a3630bc05681c50e1a126c8ce87990f36078c1d689bb07e6080411a41c5985e02b40788d1b088a08540fc820f092a08d44dd81c503c62322107c07f06f23be482b41c5815a177c45e81030c1608e44dd82170b52455a07ec00b15662adc0598a5b264a2ac441886fb0102179c0068aad15fa1c2410a849b01fa2a042228c2f070e352c0568235120e24e4114860b1cd2041e45484c281fb0034556816322f102ce1078ab500162acc0068aad1a022a041da8ab701664ae45588745082e041c221846d08de11ac4628a0714de15dc19d933d234e450c12f80fd069a1bdc39582350ff216bc04840fd8e8a02b407e883105b61cac3fc4107801a2adc0058ab3155a3404540820f156a4ae455887450166105c083832d0836107461d87b3155e1bc4384870b096e0d5c418849b0bc21bc4385821f0e12071411a821701221a44454432d865a002c55983b51a022a0495c8ab10e8a0d841c58399153e031444a8f99155d0e660058ab3076a3e649988e03155d0e2e0c292ac820f003455b800b15662ab46808a81041e2ad495c8ab10e8a02cc1da8417080e4afc2a881070f9a439c62184570ff21fec0d485a9064e22b410b820d118a242449d891301f2303c19d8d5504563af437887090936130a083cd01150210cc95f8b19156e34045408e0d080e2c5c3c582bf07f215042a2856b0022002c55983b5106e29bc19d8361266202f441a926a8167083c55a8d0115022adc3ca80b31522041c55887df111e30d495f8433167637ca083c00b1566) (ReplayFast.packedGroup 6 0x1682103c33b119903566878e290791026606a88970fbe1eac3c585db006a4cbc2e084a901325944008846f2b21026606a88970fbe1eac2ed932f0b821e2c01a85c70a9e094c41b817d11161a0c369809909361da44348e6f17d254b206ac5ed0bb60afc3ef87ab0f16035423780110b1a21f499740d5801617b430985db0fbe1eac729878b012603547df87210ece1da4024840107fe0da4216836f21a20bcc31640d58bda184c95c85db0fbe1eac729878b012600d400695310ad6081c1ff80d5080e415c078864710aa45dc55f46478bda4ae401a800d19c63f0c2ee8ca5196626d2309c5ed25721f7c3d5878b0a6a1bec01a800d10d21fbc3098e6f19c619045e28e25186e17c2309c00b0bb61f7c3d585ed1ca61e2c04992b9198e0714319887d0bfa0ffc5ce856b23ad1836a968caf2a0d02663d580988bdb1f7c3d5878b0bb600d42f6876701331c7404c8fbe8bdb1f7c3d5878b0bb63e4c6a087690fbe1eac3c58f930a6a176c997888f0bda00d400686070c1717743204607806a00342ee94310cba2fa454945ed806a00345e285eb0cba20dca8345eb8d0a53a22f4cc37187d178e0058035001a17741e98ad11c2619022edc7ab2825176601a800d1552338c82545cb83e2415a2d7c78d01261e2a2d5c7dd031a25f20bec89702f9167e6268a368b33002c56883b514c9164e9b5861083b70afc23381da8af72afc65d8c2a8ad3002c07e92b68acf0ed479b455d94aa2f945454555817a038c42183608a3f411418f4513806a0032283c1e30e450f3e1e7865b0c8d138624c8554898f167c2c986e6897b332454a449b95d217f2126c24d256512262d0801088f3475c23c44879aba214c20f8a5c88ff366c034446d83ba1154246446b91262a2205ac0b515a5118e3f78227043e089471485d70fd6178c2f2892504720ad44748463151a1024932836103ca078c06844638d12115e5a6886c888337243004413a39a1e443c689330b322f5a1fac3b522050fce11290f115d60d7c0ca89ba87c31b248ab944d01210f66acd9070875b1eb45d342918c0a0a4426d87192ba50bce7068d3b0f5609dc3c5809307fd0bb605b9206812b48340764079836a39d200bc6c90c2215ec4ee400d812a296c03c8ab517ca002c559809514b60ed403c8ab505da2abc00b800d155a19cc338884526d24974229809110ee2e840da42ed802e00345568c31012a296c03c8ab505da005c434800d0016228c3e684e1038b1eac3c68cc70f163e4c997407980162acc04a8a5b076a071400b800d155a49746588cdb042e245c03c86f105e60eb419f821f04164a8415743ad802e002c559809514b60bcc0068aad24ba336c03c86f11a460e6631e83411b510bce0058ab300f21cfc0068aad002e025452d925d19b632c410688f1109a0bcc5e0886d18d61cbc1cc8a010f963d6a1ccc73f0de20ed419f821b043e497c9508e6d0e1a0e2e2b188b486af1cfc37883b525422e7c113834110d61c3411c8497173101e6006801710d22abc70c8095038a2a0400b887110da31ac22187cd156242f43d6878d219e024c1ff92bf0ad636943b4807884b7032c082412f8b6a1b248ab867e812b00345568095145a07940058ab30782005c92e812f08a6096c55a8b8b24860b3e0da82cf065b33c47d0809084b7005c0978443069e071454086ed16ee0bcc43687cd0f9e2ac485e825a85e7005c434800d1c3104be0068aad002e497404a8a2d038a21c44378b8105e604bc55a42f3801a2ab40f2800b15660f0400b91b70842124417c82cf90ee4954750412f801a2ab40f2800b15660f041a7884d0922123417c89cd059e2484496894b0852014c0ca81990da21fd492385b4815b02945b44095812a005c6cb812e812b071454083c7012a36d43f2832d156a005c0068aad18ee2a7a04ac2f3078e0714540801710d202b42179213012902b6179800d155a2abc1e381c515020d3c00b80ad01ca1a3c85e89e685e70d3c00b800d155a0bcc1208aaf065a497405693bd0d1e21c4221892e815b2ad400680ac865b00341e381c51502005c434800b085e218497488a685e70f1c64582f306e502b667180ad10a90bce0e28a81001a101c2178ab519c6215216cd093202a35620e2c00d155a393c00b416388961e4c24488f7016e0b1c7bf40b3878e424c80a8d18806f112c8da8de8802f2adc41b801714de00dc55a8487001a2ab42078853022e15945b8401785b229bc0598a5b001a2ab40b180b314b6005c55782d9150207148eb84db0c090716537800b15660dd41bc8241148a07141ef42d994de00dc55a8487001602cc52d8017155e003454f8ce3247a2154428840708420b6405e837506f209041ef81151a8617c42b1809101da239c06780a50142267c36042d9801a2c6c55641c58a3a2a443108bcc806f2adc0598a5b002e2abc01b8a811f32424c2a8840700162acc0068aad106e29bc1d581178686111461783eb07da123424582c701520eb201bcab7106e2adc0598a5b002e2abc01b888f1562002c2178ab314de2b740e28a2d1c0e2914194875f022e10bc1bc80e116d62192107c75f051507160058ab3001a005c55780b314b610bc7938a9f155a29bc56e8ab7006e223c55883e3109a04540f2820f038a0b3c248844307fe03ac8bc8c9d06e9083e0068aad03ca04540058ab315ba)) (q (ReplayFast.packedGroup 6 0x57c5e2860a82bf057c01a800d1c82182a0afc035001a21a4378885508461084428804b0f4220dc4bd80ed0bfa009c1d58029093504e63c585350bc500b60058131282a035404c87df006a1fbc016815f05c600d40068b1506de0f8c729809f034204e455f8ac7178a308c36586f10bba1904322870d03c6138209cc48710aa2f949cf8a5d1ec204e20d0c035001a0da45a781c70801057e0168035001a026406a941502621f7c43487ef03420acc1ec815f06d22d3c0e342b380160acc55e41a1801600b401a80d5282a0684171cad12a7e384c42a41a1805a00d4006809901aa505409887df0fde0b8c2ee8b4f06d2071c55f8bc5106e06820e3c035001a177443486690cce374c0e3906b0e7e1bc48348e5301da024404f823712e6048a1b4ca650cba2972171c02d006a003406a941502621f7c1b480430c421e2c3ba82e30ad62882171c54f24da0b8a1b4c1c917ca2974038ccaf14ad00b601a800d01320354a0a81310fbe1fbc0388369005a03949de80fd1916506420382150b1a21540e4d5690391163601a86070c0a39042b4c4af16b100b601a800d0fbe0354a0a809902621fbc1b4886902be17741ec865d1ba628bc39f86f1078220c45a89249106e29c407d8347005a0d142a9c4f5071f18f400f844d071d148641b8a7087b300d400685dd178a20dc51b8b2714f1057e0af8abf178a167a0afc3d9157228bc39f86f10bba21545b888510846108454187a101222d449248e5311ea25044b9809f02be048c29b864887b31a146268c6d14610da60058abd06d2002c55e93bd195e2a62038c00b006a00342f38071157a2b4456283d3149a384c1ec852121723b7c2a984f519a5154e076893d0bba1ddc5f484c31ed914863d08d5c87b317747a3864480e300d40068869162a0f642ee8b4f0802197433486671ba6291c37883bf061a20c402580ed12f6048c038834b013e394c541412389ea048ca064071846e1d4c7fa80710fb910065a785dd157e2b1c527865f0cb6334c8bb86f1077e13d441880ab0ea61c940dc921511690f6658a8035001a0f6455f8ac7178a293c36586f10bba334c5a891772c5e1b241df81e30c82191427a80a90aa61d4a1ecc00b006a003442a84070a421004729807f292a0f641bc4401a9d217ac2004521a42615a4acd878c895318149de84de89371cfc418914d0fd6097c6aa8d230b0e1f72200cc4d25110e0e17686d086df071c5458e55158d071e01a800d1b5a2d74541898114b904c60e38795282a035404c8035001a20dc098436980160ace5688e13146a0f4c626413184e62a2c2ee813084e744246ae8a8284a720c46b78b290bca08d487541c7838e03546d081850f5e1e54a0a8099006a003441b8253157e2b1c5e28a79253e17741d586f10e7e00b45a3883109ea07f41a3823522ee22a41c18b9f0121094e428848719c6374c07386f10e7e3a2c38541c999a62afa0e3c00b282a2b443ca80d5006a384c42841a183422b1c6e98d5d19e24a4c320855917d22d3c17686c883431bc4418833b14f205f66ae81398f424822098ca791a3a2b1a091d2270fb903563ef8099106e225ca6680d502fa07243f7813902462a2c53c8445075604c493485c91a2a293a091c1230273002c3ef8099106e225ca6680d502fa07243f78a771512111409891bb2969048e3ef8099106e03540be8123106e1f7c06a817d14d2225c0e480351e062dc48848a53250234dc01394ed19fa0acc62280688247225c0e482f1006a003443487ef075604e454285dd0de21cfc1b785c91a2a28fc12c8b3d061a348c2c387dd009625ea088c6f30dea236206ac00b106e026401a800d02223aac12987ef0fbe026441b8897088604447558bbb0262172406a873b0e7e209c5638a8514e60c6c1d58e0e81ab1fbc3ef8099106e225c22181111d562eec09885c9006a00340918a8b14d22a142ee83ab0de249144188345068e035442890b90f2a1e84048881f046a1dd427a8a3f1d4a286206ac44302223aac091889717762a2c3f78099106e04c401a800d0cc6100453f861901a9048e3f78099106e225c22181111d562eec0988035001a17741b4840101aa1864b00866304e503560058035001a17742e48443112e1bbc3729075038e4c0434186af0342345498583df0f2a41f406a812306f510062e488970c4e1bbc37281ed0d5e3684985436988020da2237c7750a4110061a18b711c522b1a1e4c7750086189c8f6436994f22dc45344131801600d4006836904a604c4a0c83c90bba0dba1e4c82d070b2d3c466436f83de49ec53e41ef89e200b2098c00b03de04545398a771c8a425c5348a6b0de212342789201026232cc69181b106961a5c42388ca86d3002c01a800d03de04545cb836914f22794a768a6c86d30eac14ac00b006a0034129c50d1c5e2b120f7c1ef0493002c96e829514ed07be00585dd027629cc53b8e4514d2289453586f1283212342788131240232cc0d8811d1a4635fc34b834b063e309403e413b8276537454286970686233209dc6f1106237b41a18385196629f2098cbe924f5044600587df112e20dc04c80870d5a170412486e50dd6044409881ef0c6248940328605250e3dac7e441318fbe225c3568837049207b4098813b1bea36846f985af0a92415a088c0870c4e04440f7948d244a3b4482b854909f2) (q (ReplayFast.packedGroup 6 0x1f241b481e10ede1afc1cf8cd31666139c52c852d0c42168c5fa8a2283c316e41718a610d7e00d428086fb0a2628ec194839f19a645dc5a784f507de188451181e51cba272c9248c4d03c203d43678fa1137e01f432e89f310150fbe2ee86bf073e2964270865908ba3a5c2f88ee107de0454393cf5911d50da628985b914c21f243ef8a3b0d7e0e7c66984e70a56168c6378cfb0d923a5c3ca83690e4e29623efc5130ede3d345998a588f9312bc26c8e3714b11ede7c2801086d71bdc4d2410382060daa1d3c33909560e9c2a747938ff6157c3ff40038e6a489c500800311951e3e2a5864e8f030afc5eb4111905604423adc68f0eb50b3602882cc87d30cec1f4477f867e25aa057c82f015d1af641689b68d6b175c6e8447183b211c22d7ce530b5d18d631a86bc803318d400c41838c6a060a0bfc63502fd195631a86b4801b1954006464f8c9e0032328c65100191de6a38800c82f305e40064763a1ae0032326c64d001905c60b8800c82ef05dc00645438a860032355c6ab00191a9e353800c8a97152c006453f8a7e00322a6c54d0019151e2a3800c8ebf1fbc0984111905a0442039c66300e51d6e3e788b086931bc41a440ff81fe0d8209ec82d0279128e251849a8eb3198c7874099813211aa04bc621012d11c634d8f9a862f0c5c2384755876a45ba172c2e509351c969b684008e4753dc0af4719ab66057a089c61902251c163b48ada8dff1d8c5e443a987862f6a00ec3a900391bb639f8b468dc71d8c76b46d9878e283228dc6270a351b4e1da8cec85b30f1c16c4265810a0992366c3c516011ab630e8f8085271dd414943078e760c1a049c2c1012510f621e849a8d4b0b546b246918f6e205233dc73f0169195e4d782ec8c932f4c2a44647a41602d2319cdfd0169174656f82ec8b732b8c171405d9c3a153a01ac3b50782288c1cf805d006a295a02ec5b914ba18bc1ce839f1a5a03c41cd8be9088601745be90008b730e7c12785b914ae1d2c278908e8b730f04511839f006b00d4530863118d6482a0b5c657001905463a584f1201e3d6c3ec87db0b71022e133839a806b18bc70f87750526010c1ce803502d617440a885c91b66227479d859d011517461ce862f1c3e00d40b588372416010c3ba8a5d1c4e286c06e863314be1eb42e88a590c8e11bc29980870fc2132c7e58e532b19191e2e292c08ba3179c4048e85001a139c5908b5482d718bc0b5883714cd05ae3108a590c4e29741cf862f1c3e1dd414985d10c66297c404800d188e03c43d6954f002211a40bb816b0ca918ce3d68f0725811746434862701bb0e7c9ea40358b32008c90580350c4e18842e88a5c806b008c90580dd14aa00d4225917d0019174663b8a5881bb008c9058e1f00861dd41ce80dd14ba286c7138c3116fa1f3424186cb06d2259c00640dd8046482c3178e1f0eea0a4c021839d02a217246d980dd1e764fcc27c859b0c66110c8be92e3001900d601a862f1c3e1dd41498043073a4f54341839f02a217246d98f3b0a6613e42ca85d12c5a4eec27146338c5e0e74706958d029e03646b340dd81ba18c641b862e81bb1f34905886f10da32f48a084430d062954006922f1e763edc2a5952b01ba476c59743198e8a1cca005c00b063118be0058b9688b3002c22c461b8016186a1e9c00b07a50f5600583d48547002c151450d801614321b2c00b06c918b600594fc8943002c25040c38016030a315c00b0d99184e00593f68c17002c6cf4607801654fa2f6c00b2a9517a600593a48bc7002ca5a45db80164ada2ecc00b2721171e00592c88b3f002c31643df80160f7a2c6c00b1141153e0058a4c8a93002c55e451f8016229a270c00b0c5d12ae0058a768937002c56544878016228a200c00b15a10fde0058a9887b3002c319436f801618c2176c00b154d0b8e0058a628567002c51a41c780161e020bec00b0ef1057e0058ac48273002c3bf413180162b6204ccd23150900b60058abd15a22a9c3368023016a0f4c76f8b7108d600b4006805b084202642a880911e5e035692e936703690266005953f1bb25792016c00b0cda008c05a8b7108d621c422191410f9a42f42ea862b158a1eac42a85af1925008e3f787df01320354a0a8131005a04e40af88691cde00d4671800d0fde05f455f8aa903920f643ba8043004505f60e38aa11ae605f455141c7838e2ae439f86f110aa30fc418840f0846108425c84c101222d4447a89410a6e02ba0e3cb3f1c821a1c59588550be2108c21084c1138a06861768ca282bf002c01a8ce3001a1fbc55e8ad107a62cfc5534139827200d4006886902be2afc5638bc51552176452789bd19a62d3c59a8ee11e8e0efc27a875282bf338c0af85e91545057e67188550842108c5b888511cde1e843788091106223d47cf80af8c8219240db80ae805b04c4a0a80d501321f7c01a800d0fde00b424a95310f1614d4255813902be17740e3865d0cd2199c6e986f110620684523830d01da00a429041a18fbe026406a9415026200b409c87ef092a54c43c5853502be00d425581c71ba6003432e873f0bba1bc441885450a92006c13a82b3034200d4006865d106e2bfc748833b0b5e3aaca718368856700d40068b4f0de217743038a930d3613c44db851e838f00d400687ef039210041ec81a18eea0fda0afc035001a) (ReplayFast.packedGroup 6 0x10a49098569046618142b584cf2b1a415c0e08149051a0e6c41b93e10a5205fc35b864e8ad306741528377085215a49928715077e291c7278a3e8e2b0efc528466f89aa1c522b4c377054a143641b84758a3e49c2152d4ed033a0a941e0850c854b0ef40328067073a0ddc0ce891d022611d4a6682a50f8e119497a42a5808e05f41bf82a504d2448a286c19d299a28cc1de806500ce24740898a290eba11d42178215225a09043028569146111d623a83bd833a0ddc1ce909324260dd41b980e700d208f448e4297903e209414b813886ff011c0be82a8833b0ddc0ce866f05660ef42a795e7048247540738df9212506761bb837f033a153c1de82b301ca484c3108c99212506761bf8377073a143441b80b50ada039c0898069033a236428f85470f8523664308b3b085e13ba2b6c3750c0a1354849437f86ee20dc1bf450d886a2fe21bfc0b5073a0dfc0ced17d0886112c235842f07fe0dd40ce92ac86ff0e741bf80e701ca0acc1de854f0a1a15b427792ad0a8e424a2b6c0e7085e48d45d38861111e01a42b684cf2632193a286c0e507b217b47b584ef001a48d41b88ba686ff0e741ba86010c0a424c7b58573001a193c42e81cd0daa40343c5437786fe0ddc48280b486ef0dfc1bb824929da236c652851286ff0924a76839d11b22384491437784920e9c0728605124a424c26780f1073a0ddc119905702aa101c46c84ab0a1a11ac1bf83ec924b09241ce90b292470924a7688db277a0eac6278a7a920b0924a76839d11b223841ce824911b253b42a488eba17611aa470c3ab14e242ec53448db87a60eac77f48d9885e42ca46ac0bd02424bcc51c48d18de21f445ad48cd837a3172464c1df1159231e4598f9d001a19442b593189167180430286d50ad6193a458c0ad01a11a2e3458216915311346b148a78d0a236a451c0690c02069443248a1a55a3e648c8467f8cfe043c4ad489788ba2afa449caa31ae61c2a150c29f05421dd4023488fa5aa01fa445c5470f21221e0b888851bea05e2442c54d0f1511862308c6290f3151ca694859995e1522425cd5510961bdc11b484b9aaa1ccc39882611359210ea4d80110d56193a3ebc7d7141120f63c583150a8e01a241cc4011aba1522414c0430ede16f431388279c221b9a410c54b0d4e193a40ac5470c9d202e0b8800c82f705ec16b80ec8e931d243a2854e8ffb50344f147f5a57e0ffa3f9c1790ca11fa65de85c90ece3b14a7a41458dd61b94980814521451f961e38db48fbf471445545318a6216748f647c986ea0de412083de8d8f134c38d46318c621942362c179001919be3f280b28c633e742d2c6050c0213641ec45a3a4ba2e0410b455b885e477c5bb80eb06ea0de41e2959a8a0f19bc79644ef8c9e50bc00644e18c422e12214c42f242510563f580ec87cb078c0ee81d087c33e9c0ab85a4869313d47424289818225920f0d177145d024e32d828880e30b8c0388a5f0e7e008c53080930fa213dc5cc409389de20bc2708a5d004629840388a5f05c618c40f0884d0e7e3d84289834907c22bf47dc8709100212bc2d1855b082a12442498bff08860f942038a5510164b841fe83ff030a01a40498af90ae910562ad81dd0d8e1b1410b84150c810f861a484ef09c229740118a6100e2297c171863103c2213439f8f610a261e643cd83e103c602dc077893103ba078c417821713aa45fc3ff84290d8e1b148cd43e18f2a18c48c781e0869313bc2708a5d004629840388a5f05c61cfc7b08513064e0c8419483e10f321fcc3fb8507266a2e6410187c9041a28044858347003e125c1a447c989c22974289868b0d9d0f861948321064e29741718afd0e1207f41148907036a077434588a90d96197c48d41078fa61f4439f89d5036a24ec083929f0f361fc41f044ef80e23d84277452d906217942eb8d6f0e7e0e2412f82351272094c5a3870d0f3226ec26181e30cbe4412129c38904be0e1c12944e180e23d8441b84e11a1e13be41885dd0a25138625a81e180e2297c0118a6114ca1e5c171873f1ec2144c6428afd0cba198c33386690e12214c25b8421012203b40f084b309c21fac11a8831015632ca270c07105c6297c0118a6114ca1e5c7b08afd0a260fbe0fe920083c303b449e85250986001c48d407180460fbc53281e100e229741718a610b7220dc52984e103562962270c51305c650344d2901314ad0fbe038871f14b907860388a5d0e3e29940f08a610fa61f44289869b042e20dc31783ef10a2214c3338669084202da1f7c7f30f3e1e7405b8423180621520f0c1e100e229741f786270c32288c52c90c1106e294a1f7c1e10f9a01c452e851307de1e541d79203202629621f7c78d1e9a29642898369095e30fc3318b0b14c90da638d87210ede271a0f0ca5719aa144a026c5b1210a1fe43ff8321009a13bc0f0868b041a230c1b4850703ca3fb4b0243698da24954144c65f115901362d887ff064244a484285110a163fb48958baf0da21a2c343865f009907862d886cf1d1e141a038c51300e20b8c35f803514c216e42898369007207841f78a3b06520e7c2ee8289041e334c8bb82570e5e421462182d5002e234432f81b905b50fbe28987c900861dbc51181e50d7e0e7c6698e390d9d07861b4803905c61afc01a81e10086288c0f2812b017a276c27043698a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c464f853885574ab46e580630a710a960aa8619003218047ce800d0ca2152c34186ab00220a946f29626854b024c9154155a99a0554305801905c612ac6d782b283830c3c52841558382006431781551f32101c1528a6714722a745678a7b0f82416c07d833b02fe0e3482e88a9132608e2152c0190549055600c81c102aa0a945338ac914722b3c53d96270f821d54924817f01f6113495f81b5180e154404842a58c5e270420392bf16321544152897902fe15441f185dd22821a648fd87cd06061f5c85e89191322468c3c542a5848e02a45c081e082ab00640e0884d255a2184152917d02aa3822152c62f14722a7456786a914f507ce2d687f882ab061435f85e703e645f44bc86010dc2069c0aa85dd22821a648fd86450fae155c494868083e73e7484e917c838300640e08f990f66024cb138de528ae1a0c3e686510f1a067c16f8438838300640e080932c4e379434186510c9e3e747a041c190c24ab40be96271bca1a0c32888a10c9d05f640581711ed6044698c865081274afc4638b3b215213cc00640619f3a194200cc093106e07cc849817d00c211940499325094253b421780190fce144c1528445195e29aa00cc01903e6101c0e0909302fa01842328093264a53b421787b90a2615440888cd326c24ca428986850bba03942f68f6b1ff6321c83f42a58a261a145438a69131229f2088c5dd09162ae45418abb14e20c9c1a1830910620fb40ab8110812707cc849806108ca03940be842f012631f43dc833685232b042258a82812707cc849809302fa1544217840700323824938851f052245f42458ac914f62a34560834306120fac2ee868507c220c4163811085231ee42a3864f051b00340e68fb70f15024ea768061812620dc030421d83fa246a030c2a500c207cc849821d0a021544217840700320a441469271055a147c5468ac10fde111c6a785dd0d0a07946948b090d9d0a960f99093043a135421782a50c09087603081f321261544217840700320f645b681f7043a0a4414682ab055b45041bc85871b050aae5468a9d1582111c3428cd322ee3f9c27689e285230a348be931109190876152860080c307cc21b843502265334049837d03e6424c0be8551085e101c00c834f05560a44250832f051a05fc1bc8ac9151a2a7422484470bba06d403b820d1afe241c48f851709260c9c19488ad04520ab40ab8061043a0fc228bc1b503be02444dd84f1121e0c7a1bcc45508a6112c10b8919072e03d44c8432f959e112c5434291852207ca155c1f3212615442038019052202a4123817f03c3122c0f0848c848f45f451c41e183b223220bfd2cf153a13b434b8d80815345f4567409383e6424c0be8551085e101c0e080190152144c992817f03c21f9c5f1829f03ca124c1238eff189a17749248d29012507861558e910916123419381e503ba078c8d78a2503c204446f685dd1d250aae55d8f751465091e2228246853f510c543417f8a4e02a61bc81f3085e382420381c1003205fc054829f158102a67048b671bca2e041978a7115061a7c73b83431a6202a46b7801e82ff0de4938851f03e6424c2178e09080e070400c85470c9e003434181cd02aa05fc15592ab053e26ac8ac848c86f307cc148842f1c1245f4b134291a12610bc2a384ef05210a7e7ba8a388523181445990ae83e7145c9de81f2848f453c51342098de2111429641f3852220dc1489169255a039c43287ad0f2a3e6428b81c1003207cc14f889f0c0a009c2578379042a04c412387111462358407d82088a873b445eb85bd104d14fe00f838882bb21840ae88648a7b17748be8699226114a66578a9c8a332b0489a8a928a2f0a448b485ed1f3221943ca81c1052245a428984af048e4a7c286ccaf15290a467cc88650f5a4ab4073806524e2147c0e1837906ea0f141488cf684a72a1ca21834304a509c61388a8688534a7c5644247a53e2ae20e0c1c1048e10bc214909288cb03943374429906e49c405a83bd299a126c686854709de22ca1dec46b016a0dde2258b7d0a910cde3028f6b1ff5091e0e090230a1a21949568f990f761ee4073837906ea0f14123829180364a1a0e0c29129da0a440e08619113e0a7c21a843702250a7e95680e706f20dd411983de838349c414888910c1602d40e0829f01ce4ab4217909322fa0a962a384ee853f224405a917d0c02181436a8f6b0c9d0a4614892710382147c14f80e50a920a94849866f07ee0b866578512854b4ef443292ad00c6039407e8e3d048e006c8bd8604853f0a44938851f0a2612ac15985dd07a62c9a0f9c42f174e0e8495687bb0f7211e40f980e707be069c87c823302da0dc430284cb07b10a46a6693250f5a02d42a48ba711d507067cc817d8f660a44170842f212644b42328b6c80330ddc41b817d003106761e08a2882ff3edc94e417d877a0a94032842f174e21840aec7c50a3d00661ce8377033a05fc48e82a5077a07040be84d50bfa01940fa80670852110c14f839b2942099c03f80190f8612b428f83370a2e14640ae8860803301942a1853d003219540ea8010853f019469a829f09de14fc63d865088530f045178b7d14710a7e1e0828d944e008451c417d808e0f642f68b6d0d62136c13382330d9a0a7c0be881b10b907062b683d90c0105fe1de82a500ca0ddc1ce8c7d01ca) (ReplayFast.packedGroup 6 0x50a414887cd06fa3bc439f86f10f5a221443687cf10e24d9c28085e708aa3924097820d022a18844788f5b0c020e640fb80d8825f37a406a8a27129625540f28fa1025d0706341839f294e1944225905481c701840e08ac91582031c0a085dd19a61a145a784f501c504ee310833681c71bc4030801905461fbc05a8ac114ce140483488310682038c11c8a39129a079409d91f88383050400c8061018e19541098e3b0a3e038c15687ad10ca4afc21984d50b8a07d40e08604854b41a41cc4005800a127c4024213803245f48a0830310d64a4457085dd1b0623340aed0690de20e620a0c0610281038e31084e10c024afc071815c830705c41ff41419c76147c3d6886502fa4afa09fc2ff0c3504ee32d95b882231b2c7d0867e818f0064030813b030604fc0638a670c8e04345468ac9158210242318d02818f060c030811102761eb409f818300c2006401a80c7228245f4a77942910d60a440a084631fe105064178be8827f060c09d806100322eec3d68865080e091c21c8d1105be0ba40df86050bfa02f41ec813f02822c5c40382a9050637c42358a55006a0d9a0f9cbc114e1060e09d806100321eb443292bf086605f432a818303ab14a4560418382fa45f48a084430f9a38340d381830c0218141ec8f6b0ade30a415f83f909f6415c2d087b68307383406c8182834f15143c5418387b225dc7ce92591fbe17f40ea8f6b0ade30a415f84fb091105f62a3800d02d3221c0bb8fb6828b2d2c549413b8276018428f886110ba2be40d2819f0c0a3dac329814482ab37a423541459de20a8a09dc0610a3e38ea088c37708d5018609d8837299a0182063c02114a9026e34c93d480c30064030809b0c3217f42658601017a0dc406380e301b2044c9568af9056e44b450b8212818f092c30080191f3a19443418ef081371864031c601066e0aaa030c01900c202d4031808988d648b424d4063893602d404280891a1a018a042c49b016a0fdc910815e80c3018409d80850c3a3d4c979885f0bfa036407187130e2e171c97a821305be2192042c0850032026c0638a670c8e2b3c54e8a39021a2a343ae85dd249210245f8817f1062416c1b081ff258a08e410b8321088e4f8a063d1411de221ac0c7409b813601840428f99080e00645338647159e2a7451c810d26621d142788361095e031c287850b11aa04642d385ad091a124c30b81bd1159026e09d8061010a39fc0b4854b0032231c7cc87b306fa3bc43418651033e505c034873b038e0b7c13a878d0f9a1fb443782f129de06f4049c393065d021603080850113187415240858276018400c87b31f3210c495f843309b64bd40be860480c7024c7cc406180c2187400c92f30bfa038c0318af9255a10e416f81be80c70c3c030c1550942006409d806100c6101c69281110c0a4a1c24a80850f9a45045338647159e2a745648a39021a2a341af83f5252e087c5fb8237046a26ec0f980ec810b006c7b58c2915d2273c04d92730586216c04480850b9a18d40a24111803205540318d25034a496426f811080c7055403084a110c24ab44328065030a018c3ca8379017a181430092870dc2006c0d38183010a06a41618c290f9a45045678a9d02fe1fe43fd85ad11590de60aa80610032092c1b8ca670c8e479a125c6991de104460aa80190496299c323810d02222a32125c15500c245f46c184f129dd0446204933080c30064088824708722be416f885d037e181498c8060848f06940cf86051ed60032088c86102d23dac450811082d313bc8d8864e82ab006409d816902aa3e7444c817d0bfa3daca9992250022131c3c5417d9c761b8436f86d50381055600c813b06fa0f8c0be816910ca101c95f855102aa10cc30292bd048d05562508647159e2b2451c817f24921bc48bf80f902a9091e7b591db048e415c0788396848f3daca3c41c190ca10cc95f8f9d0bf63f7c44c936f0a8200440c3c46903a905a609d801902fa38ec3ca87bb15f22c643dc81871f3a05a43029287095e3dac253842903820dc43c282bf0dbe1b5424441c1985248dc1fe418f96be02a20c3c79509423dcc44c8dcb07fe1aec1258443048e02a41c883bb06fe2d7c54e81c1159105f671d809302fa4ab20aac0a903c2091a09dd4cd02aa2bb40aa8891161645a428980190c5e061c25585dd15f21ecc58c87b9034611ac64084450c3a04ea0c3c15516161e54448801900e245a457c87b316321ee40d281a3190218743bd8c19253d05560aa861d031e061c44e85c90dde07b43e29060830f055400c862f030e299c53d833b06f1061e0c781550c3a00643178187066e343c1bcc55525e50cde27088412581061e0aa818f022a006431786bf14c23f6c88e92f309c202f407192ad080e4afc24691f31a1e45940c383ec837f3dac3c8418f82aa187400c862f031e3e6420382a51a1e06fc79f8a66837f055430e818f054a00647cc8d250f663d4c30e92f31146036415b878d0f9a515a0c7c155022a006431786bf0bce0cdc5338a7b067606fc7048a8d267a10245f98361031e43bc94788b0837f18740df92ad080e3cfa19bc1550c3a0c3c7048de50d0645f47e3864e861f06fc95692bf0c3a1104160843a854b17f442f84db0e264b020aac1550c32006415282ad2c4d0a9600c82a502aa18644e082ad8c020aae7ce82ab034a)) (q (ReplayFast.packedGroup 6 0x2a1a14cc4b905350a3e19f8a00835b12e41a0815712ca08340bfc1292229024e4a581ac810b024c05a808509361f3c6868141024f32f42354119a2fa0502082c8312a922d22042c08501270ad400c809315562b3c54e875d0d7e39bc62f955709e206ec813812702fe3194844850b0a1e028408c85a71f3222b42038105117e23f401e81e7077e124a082c8dd036a1134082417f824e110c00c809315562a7456782b52aae03c43d984af09623ac438d81c705320a3c1cd8e0914f626940a04127812600645558acf153a1d7415a84f1204e555c62f81bb1cde1ecc35f8127095e4f1c63290890a16143c3c580a10232169c3e68f99115a2ee4a0684070df2123c11b897e824f024c00c8aab159e2a743ae82b509e2409caab8c5f03761ecc758871b042a071c1208a670c8e049c5f88f99151a101c0a0817f09150ad6049801915922aac5678183153907061d58d1a83071bc476e84f115e905fe0bf88ac81530c0c5558e6f211204a40da89bb253d024e0e0818308a2114c225845501520064103915f14fa1cec04982a984ea071a103cd0d028107060c180a909421144229844b08aa110c3e781c105522a141038a7c855300641548a9514d617543788b51281a08341558a57055b055c36d42ab885e156c80a92ac85532134103910b00ee25bc391839309e220b462190270f2a1ea45d3894714bd081e25f85d5040d0a5644c8010842722b44dd87fa840f442c84481b503ff26ec46741fb8ec619420c1c18310dd07d646788ad0f36077658287fe8383006455180191dba2a3a0d6c9bb035316cc456880083071f3c054415d8d460e5209ec64f0a8e153495f80690fe605c46e540a98032057454380a90f66457c65e87cd0f164f1c758821517e22984099c241038d02a60ae832f150e00644268cbd0f9a04cc09e83bf07820ed45258a3314c20b6405487b90a8e1e2a09ec01902ba0cbc09e4133887a04ca0aec01902ba110c22a845325c206a40c191410281060e54b8aa50d7e2b0c25f8aa5109a4de487f8c3f2282422409a895b0cfa154495f818300d106a6552886b18be2a5a0aec01902ba02a40a0415d827a0efc1e083b5149628cc6e08a6082831ecc41088651086151c95f413d909a04ce54b8aa5158612fc88a8c3f0de22b0c2508a9724320b94a2683871169037634d807b835a311a030c6651e59009e2d990848033006401380dd00c213643d98e7f06d204ca030c07b00c203741fb88590a250376013806101ba1ecc73f8cc70a3d037603d813d00c20ef204dc6130a9d01ee00c809b00e221a40308035004e037403d84d92b1e1ecc758893706d20d9410a878d0f9a439c0d48bf115062a1c51f83290562421414285a904ae096407c89fc80f7037400c809b00e2018401a81c10282077428991c9081201ec06383610d0a17746698f5902ba20c20eec0710a260cf48e441418382026c01181408383026c01180dd003201c42898061006a4c7c5418a93157610241b0807b018e35bc2ee9201134a32cc5a786f90142278c465415d8df218f20a0c2e1152d037604d801900c200d401380710f66219420392bf09b631c204dc02701361ef4663814101ba009c04d801900c207040ee806102ba00548e441c182820374013809b003201840e081dd951a500c5f887692191070600c806101ba0504013809b0f7a219420381dd006a07042368de914fa4d9c3a58d2d09e22fa48088fe7105617843ec88af0e6a232c4c989e283bb050406e8061158205764fb8a8282b7067c3284141804e026c3de8cc7027b050404d8019004e04f434285290f7a21c48a08865217a110c3e68431257e10cc6fd8da50ed2280a0abc33f06b904f60a080610a31038e8a1832a81bb038c030801901b9038e0308027013600643de8a5d028232bc6638a5681370184013851f1cfd009e0138837013501ee0ad9642804f01ec04d80270529031e223904280f7009c00c809b00e2144c03085e7006a031c55c8a85067a10241b0883701c500260ff807b001208e4194897113aa1fec3c987a881c72a145f8833d1ac229cc0719143015a04f2071c409067a35bc4188bf106c23e441f585e50c7e055c31d81fb189a0ad44748d48818f026c41b815c809b1bc402687d30b62038c46880c682bb009c00c8d0f013638bc289413b94e21f9c1c240c787ca1b44367865f016e1a2a013c0610136031c01383d302ba144c648813b0565057641b84aa820f087c38640638c2213d408388cd03ba2eca013c0610032026c038803502ba144c8bb8027106e2d3c2ee8a73062645347d48101040e174c41840278136006406388370a26177471480710676009c031415d8a262ae4378920106761482097c41d1375038e3cc8c26818f018404d80c701c604bc1708a94825f006404d80c700e220dc28985dd235252aa088c1e30cbe2f3a071c51319aa2a4a063c09b0a261a14030809b257212842898ab9152617742788cb30de220dc7528efe8137031c071809b15920064086864714ce2a34204806106c202f405a83f517e20a8c3f7940304ea2b042318ee50812179c42686010c4228e40f28f1117ee044493284470d1a2e9204dc09b01c611ac030837681b3139c18f409b8032018407180d9013645f48a0942905220c0c8e18cd30bba057206cc01900c2038c0e093d5018e2134438886d1bca) (q (ReplayFast.packedGroup 6 0x1942e184d71d2a15d477485452b1a0e6c18b8b0e80bb040401380850f6606c45d3805d1c3e0ec41714101820202d424d811d245a11aa08ec101093602d41038026820301ec01380850a021afc00c815b15562b3c0808a8d0e8a05045a7811d14a20376194805503fe037415890850f26077490a85b3088e2c3208ec76f07ae3c24533821517dd01563e98b4f0e8a0ca40ff80dd036a23f44a5821100aa102c0d4849305aa079c14589e1023a1cbc8a94211812206b440186d682831ecc54686bf109a219409e8407212604345338ebd06be08547848eb10ede12bc5288c3f1d5a226c40191170dad04060ad8acf004e1bec04285010d7e21340a087b3174e04045338745169e1f34a0681b114a20ca491190850f2616cc4a6894f1256055c80b41b18f661dbc8a441ada22e2c120adc15b0496056c01387b3010a00644268865027a101c84981ad03621f3c66f81f58e8a08420d8c019245a29fa0d6caa5150e0cbc530817f856e21c20adc0270f6602140a08ba7020204663e6914080f7009c042807b0c5e09244ab83a680f701ec05a860b095604648be815a813711ac4ab809a82b7009c3d980b5010a219409e90930bb21dbca0b819f17b2194209ec5c309ae0b8208cc60b016a0464013407b804e021403d813d14f6051c3b78f0a828f2a341828f09028e299a09ec07b1c12009ca2b8de50f9a1a0c0c787b30f1a1e2c432854705be056c034407b804e1ecc37d80850a021afc00c884d02822e9c03d8aab159e29ec533874506763af4639914d169e06d44a5896902021f3446788030f5216cc89441018f661e341b483111f3102a619d8fab1ade1be411b8101048901ee0138c8d028101ae86a8a6c80831244929848c804f021400c8027016a2aac5678ac91cde1d44020839d0c8e1c541e083ab147229ec313804305b2170c3dc86f1192e12bc2ba852b0a8a04f2020c027016a00645648acf0ea239bc02086f116a101060138ac900d601ec54680b500322b3c3a88aab1cde021428086bf01520104224911503622944378940d173e06b41e2817f192d06c63a88d3306520caa020c0b50ea2140435f80a71d7e422488a81ff14ce12bc2238329041a294446180411e522e6451c84e70c4e0b64021901881532a3405a87511c1229ec88a834318e6029e0fa8799119d01ee54680b500322b3c3a88aab1cde021428086bf1e62029c3e980a914a20ca40ff81a7089212440d8807a83ff10348898492834f06d41728055012502a654686f1016a2aac73780a9089244545cf81a7035b043436d41a78de21d441e28c97097205fe26087df012102a613a86bf0fa602d43a88aab1cde3cc43e6850113aa08340da88c30452010405484af0982024c0c28ebf1e522be45338a390c4e0b6402185c3034e15d4295813d8a8213fa053ca8d016a382453d9115068631cc6c78b9f05c901ae01380b500d6191c38a83c1085e4ccc51c406b87c6009c05a801915922b3c3a88aab1cde021428086bf027a01ac30d86f116a20b340538a510652095c0ee817f03fd029e05a8751059a1bc47378b5114f6140435f80a714ce06b41908847083a07720ffc0f9222a0b92035c019004e2b3c56480b50ea22aac37880df00d504f61f180b50ea22aac73785010d7e3cc40ff8a7b0de21f4c12d8a67027a029c59a8a51065203740da80f9222a024a12dc7d30de202d43a88e6f1e621d540d6caab1cde1b6c83481ad06b63192053c42f014e511a06ec12901ba12420ffc0b50ea21bc43e9806b8db63eac8c183450d7a299c31e84770279009e035802708d632f401381fe845324242ea911513761acc02a84c10e1217d438886f507ba0314114402780d6021415293e902620a6c28080190d7e36fc695914110de459488585d508a2085c03b81b50de20aac484891512960c64418825b0406014c01342a5a8ee01ac00c8f431a563bc434c86a10f9e17545438d7f0fb61bc410b883112320d2c31e8239097212948c9929e84b706d44a589bb0352130488b87110e121bd415a406b80d6096c152830e86571e6c0ee430f85c60064176815f093604c416141dd8f260772172c217036a02dc4dd84c119c10b0e6a3914122ca442c155c2171232083437885d520d220c41cc81570972465425242a5854a096e03581ff8f9e126a035c84d00d60b0c12d82ab03fe297c1da8131042350346a385d519ae459410b820d02ae20c475e86f9119e08e485a8b1f0aca08420ffc25b058601ac04285010d7e07fa170c5470ae907fe6a385d50ea2335c437916508a201dc0da8915129607fc02990890b661fe484286fd10622e4c101c20304c50aae16182a5803204f4437844308a20aac46f425b858601ac00c86571546096c52c8d471ae60a94398412f836a0fcc500925f025e264a152c86d22ca182415242c38f9e01aa12dc13d00321a648be8bc108860aac536406b80322a945619379058629841da806b1a8e04c4378873119b60a92035cac31e6241a469587db0de20e640da8135041a3eac418915311e601ac1a0825a85870b0c8a0813c858700649bc8ac3154a04c4161413d885e2e9c95687bb02e204f49158da30d4e0042161cf31085e34ac3ed86f1042e08345d3879515f21c2416181850982292c48780b685871c2c38482150e02511c53a42b7876e32f215ac80119f60c9c114429b997a) (ReplayFast.packedGroup 6 0x17cc2f888a509722fc411b88f9028e06220adca5d02b6112c7c886371bd1056e5508035166a297404485d723860df43f7814726ce21c48288457016e047411380250bde27420a3caa1166a297404485d720d2470c34e8cdb170e085c1ab8090821b017408680b5004e15240a38155802a11aa086c05d040e009c00c810d15562b042eb865902aa1c541e08bb714722b245958a9d00861dd4599415580ba00640868aab004e2b0432c85d7040e1eb42f884af02aa1c6c3b3852882ab017400c810d1556009c56086590bae17c422e834f040e2b2471684b9028e2a346bf81550c82412c36485790a6e028c4a241558cb2175c2f884b91c5a2cac4de845d0fde1a1c11886f110621f7c05288e3129643ec067410d80ba081c3d6802700320434102802700ba051c148917c821b2a8400a8ba714fd033608680cd00ba081c013801902b62aac5608a7b14ce175c32c85f1095e3ac47df82150ece1da463f81ff080e05520adc10d00ba009c00c82ab0bae056c102c0150569056e5388a5d08a20cec609886f0e5620c2086c207019a2edc1d3805d0fde009c00c810d15562b0453d8a510bae19642f889bd095e3ac47df82150e761d9c12c8a9d050e0a142828509063a1cdc17b86c8821b043402e8207019a2edc01383e3224e21c43449506821b017401380190556043415a8a70821b017410380270f5a160cae240cd80ba081c0138019109a03340ad810d15562b2453d85d71a3904361f1810d05621a242eb8d20819b18bc3f7820515562b045648a7b14ce175c22e86590cf60cec06680c501fe17c43b5841b098222d4048883f0e150816086868915422ae45388a5d0bae46a20adc05d004e051c7048a8d16ce2a0a0a3c3ad040d04361558ae1101207ca05cc20d05ca20c202ec207004e006402e810d02b602e41028283028e11aa102c15b0f5a1da468b915f1e121c6c7838ffb099a1c142a5876310ca194443a81c182ce1ada0a3c019040e0174086815b0172009c01a87ad151a29fc5418a55294e08149b3814682ab201c5a9414794fe08449bb84c91026017c6eb84f50ece085c10681571e1202dc10a9100821b006410387ad00ba043405c802702aa0a0c3b48d1722be1c6c2668f070e0a1d8c32886831356051c53d4155804e544205cc7ad24e20c146ed85472ba5017602e802707a6017405a82070172056c0aa40b980ba02d430580b910e1043610387ad02fa578410340b980ba12ac05c82e3067618bc30580b5004e152410387ef0d061a54086846b0c2610241f5848b197a0bf416389cd19f104363d681690ca102e602e80b50c160b6202ec2070172056c3f780270032213402e8aab15822b24546867b038200d40868a6707ea3af42048361018a225445a8e6f1c5907060e0820685ef16242d542df98b20dd202ec2070172056c013801900ba112c148942908a6115453f81c1006a2954146c2110de21cfc7248c11062e083419582ea83831eb40e095d280bb2df402e41c18a8e0a340e042d9840e1eb416f417f881205fa0e0c7ad05b101760e080b9004e081c0ad8a830f5a21c465e82df006a017452e42df90e21a0c16cc8152ba50706013801916fa2a820adc7ad02d205f444c92bf07fe100c23482b9002201a42a5880a8173081c3f78027003221340ad8aab15822b2453d867b07561bc40e08e09151a2e7c65089c304be0bdc05c82d91c5a0b7a17bc1e3081a123216fc91b116a1bb216cc6f108be21fc4b486ed0e1a13043d341c1875a299c1d5833b229a0fa20adc02700320c3c1888e0905b200d416f8d0f28ae49745c087db042e0bdc48b81c102b620c4529881907110c5e378873f19623044418861f042d0c461038019004e0c3c01a831124ba4e4c18b845308a23f6c658820d042e29cc108873f0de2304430f82eb10620cae11392e502ad0c5e3d6886f10e21f3434188851ca61fca188caa1157229c48c68a5c861f081c1d68de5004e006410383ad05b21a3c16f41c18de21cac0e08a7285ef29a454283ab0de2118443886930d2a168c5cf820d08b60b94418881918a90b96417916700510b7e55c8a7115060d0c8c442d9954229b45e58a7e80bf19ac02f42b79542005453f42b58cb21a2422b91c311ee06262eb818885632a845368ceb14fd0aae550858314d9081661d8204854b250c2da423183c606541188493091a252c17b81b4831317cc0c4904a85370f1c1cd425ba4ba20c459180ab0d9e0794465424b81f648c2103c0270a3e39fc103815f00320bb424d80270a920a8c1e98ee10eb508a622a845305c9081e013851f1cfe081a108c8892c81081e4268019004e0a8c1038035042230c401382a30f9e081c01382a31e5600647a1884d006a0844098851f158608a46f48e3b150d08a63ed87d90d2a21ac60888c5173e0baa108caa115763adc0fa8a5c840f009c23a41ff8f661e343c589c7278e3ac206ac7d501a906ee77080910cd63ec209fc8cd01f20c0c09f41b18e7e28c20d4d2e504a1009ea66802682b70cf4204904917e105060558990823b083410b90690e7e0fd41ab831f000a055a080c1bb09d102ce25c8965046e218c33289ed209502262eb86652c79021639f8a5e80f705dc355865080bb10241db402780ba009c04480b4804f0214013807b00ba04040598647076a3cac66f40b38f660e741eb891d0166)))) (q (q (ReplayFast.packedGroup 6 0x175452c4009802a20dc00a85130032002417684ab00ba196408e80150a26006400482ed0bae026c01380710be23acc63f405d8012026c00a871f0a91002600a802300ba009c00a8071076a002428980790bae19642f884af08ba03144de8e830422022404d86fb0f663ac41b2821506be03e40a6841b137a453416d8e9681f30054013807101120ed4004809b0a2601e42eb86590be212bc758821506be106c2038bf10f660d9422e80c5137a08444348a75150e453458880f91aaa235c2bb83a1002103e617b805f0d961b242bf83e480f3005441b8019004e005403883b5001202242898a6d229a04741b0830902221a145a7914f1eb201e2044c027002a01c41da80090a2621a4416833b067a0cfc044821108ba0d6441b89bd0cb229d44b080f90e8a45fa044c015004e01c419d80192989002600a8837004e005403883b50a26006407f8aa10c922aec53885d7067620c4044812d08ee0022096c0150a26175c04d802700e242d40628215182a17d2004c0150a26009c038833b1ade175c1da809b0df621340a38901023a447c79181e717fe002208ec12d013503fe00a871f013503e617580f92219026e00a8023002a0064289802700e204740af809b0a92126c098883705da1964255862f05da175c19d8ebd01be1bc407f89b903022c7c2f88409137625943b588ed04be43920a6c65912c2175c2f8868522ee2fa47ea805f1196097445b411d802a20dc08e40ad811202b48348143906204ee1a0896502850476013809b002a0064011803500e2144c09d85d7023a2ae41898a73158619644de8961229a2c7c10681479ade33a4418411d8276175c08e413b94da35cc19d9200823b41a40568831067629c453a86590eaa180a056c82d166a0fd483486f301032bec04083628137005441b80150a26006404d82ed0bae057c0138071235212aa04dc015106e009c00a8071076a144c4348019096a343c73788310de229cc9d78384804f005441b80ad002a144c00c82ed0bae12ac013854907a62c9c159811d163a3fac04d83f6823b02b40138549002a006417684ab07a6057c08e854f0046126c22c86f1069246241a38345027608d43cd81ba82770d1c1a282350e16088c0dd411d815a057c01380150a26006417685d709560f4c59382b30de204749ac846a823b02b400a851300320bb42a486590bae10bc59b93b0821b2a8c5218d33154902b600a8837015903365238abb15062d3c1df80dc81731a148bb81111cb23d6493a40ad802a144c05c85d7015a1ecc80e80cd021a19642f884af175614d45d4410d94e22a0c1d583430275033658e80ac8173006400a80ad203a29b4550851319a62d3c27a8883163a29fa049c5d71afe25842f884b9166a26f437888ab10620d2c11c89d50222084a02ac6f10ea2024c670870d0f3606b448d80552109024e25c8965046a0c9c20581af012502b602e8027002a008c28980190172033455c8ac3154629cc6b08a850bae19641d5834308ba20c405685f1137a258408640cd8172009c00a834f0032053406680150a26175c0a385f10be612e408e8a691afe3bfc6268ee11eb22d5a08ec0150a26008c0a383ab137a175c2f886f1023a094c4b080df0e0208320a3c5d7028d053605c8027002a144c00c80cd0bae19640a3ca711a3a2a0a066c023069e144c5508aa514da29fc1d58343041102e6013801500460d3c289801901722ae45618aa3019a29ca086c82d093a14fa066c6590bae17c422e84bd0a021a148a781111faa017c39340b9819a009c00a80230a26175c086834f01722cd42f885f3137a12e405e9179042a04c408e8a751dfe25847708f590de24a6445c411d8262175c2f885f3166a2cac37686fd0bae1a148a78cd31d2e04445a88f59114e033c99a88e90fe20a9205cc0cd004e005401185130bae043455d8a710ea211dc37880df16a202e2086c0cd002a009c01185130cb219943308ba7157629c43ca87510bae11dc4cb88cf115a20040868183034d04361d5844d1b1e20b411740cd803229b400c8027002a2a844348e6f174e1e5421792ad0032005401186570a261a145938a2b01c245e410a889280bb20dc00a40278a4e005600c8027040e017408680cd0a920bb405a811d02be1a2400a846b0f5a21b443887cd0886056c0ba411d816a0b8c2a4815507c6196434491c3163e0532066c10d004e033402e82070f5a006408e8aab1582175c32c85f1095e051c38d8eb10ece1da44e394030b9e07fc725880706da2f5a0a3caab1582299c2eb86590be2117406289bd159222945f88147029b175c2f884b920d205340c441478d0a2b0208ec019021a009c066805d040e1eb4426811d028e1a245b3886d08861f340ad8175040a0ada0bac5af0fe9056e7838da50ed207fa0a3c84d0032009c103805d019a043408e810d040e1eb401380191f32051c43688710f9a0a44867878d257e15ac1b48174828f1a6402e411d806a051c3448b672386005415a8a59154604747778c4d0d962cc40f1848111ee2394378815b105e4dd20adc645171a20c208ec015056a2a8c52c86890cbe196c08e882f0c7618e41fa83cf016e1dfc8978b30823b196c32f8015056a2a8c52c91c30d124d9c5b3837d1ae6414422b883111ca02dc1a080250836047419195e8828f2a8452e8ab92386175c834815b163e) (ReplayFast.packedGroup 6 0x2b34b038b5f172621b40de8451051e04ba01ec00914ca1fbc03e86f10e7e392492d8d2b007901f6378873f067e087c10d83f506be2d1c3868195071500f639f86f10732348c18f833b069900960908025162a1afc04085e720d600f452886f1044a44f45bf841f17ca0a9c1af81050c3220bc16e8a9d169e01f201ec025024241ac58a86bf0102179c01e906524b644ec525822517ca05d408f403d962a020489d86f11c92496c3f7906b0d7e179c0b082251b3a1bc401e815b01b105868358d2b17ca27240da8cf9180504860048025162a54ac7b0812102c105d65c3809102d3108c73c416194aa299c7248a3b061a34ac4e48185084649146d08855088619a40b4817d211a01a2090c02514ce3d8458a8e492c6a28ec18683e31b5a112c90b9245134d0346417834b23f618f40c682171b0625244d08238804b00243788ad51846293c5328b1501021c947b6925b1c9200945669607198a2d7c5c989ff10da125c0de8251025d00960048a4f18463db42b186f11c92496c53286bf0bce1fbc695818d12e21e9c20d832324ae00940688121051505363ce866710a1041e083881e827729c4228884481c700245459425067a102465e8de927c6485c17c89cd1242038a08fc10505b9041e7c9878a81a301441108323128e0d9c249834103ce4a3c0684105832e06641b3408983321c2ca2682d305b90206040808909360b8c0af800915e61002065c5d7028d02260048081011229645518aa915e62a92044c009010202245638a5f15864e7c1da813110aa19d433186770a2631d442289ef28ee336c5b780ad90f602dc7248b8904f6244437c908504c5022604081310112144c03883b5171e002428985d7159a06040564089801204c4a9583b501122bcc835811f159d022600481312a56581c56682c315a901d603a91cb03b902060048081011200b2061c0090a92016c2004081811200d40048081155202245508aa314b2008c555906b271e364c05b925d132a114c43b8ba1042d0206004808901860204af98ac68103008c04480c3020a41ac06580810e7e0532082c00915aa2afc66d925d0519032e416882f0e7e041a040c82b0dea1bcc0368080818700240118a6514ba297c53390c30cda43843d188551dde108c4e440898112057c37882ed05c6032c1fb80c30db61d0437882ed105e0412065c08905da0b8c0af80cb027646220a7c3b3056504ee00485c90de20bb4200882f067e0d041a9835506a204ec39d87430a9e053c3d1870f095e0ecc15986270a3611ba0a7c0090de210040a787030be9053e42b867712ca1c3a09dc00906a60d0419f86f105da1004386813b12ca1e8c44a413b801247f420040cb819602240af918905d9032e004808902be0b8c200906b01120b8c0af82ed02761d0c004840105da47f41a0833f105e153c0af82ed12ca17d419d84ab105e0bb405e80cb0566189c02189870796053c27380f10c2904ee0af82e3001217543788401020f3044418906b23fa04ea044c089154635cc083816100121fbc35f8a59155200f4547407d8e7e20c4834834100ae02444a982350b6e12cc275850a807b1cfcb1a8e4920d613c406c85df0bc22e54417812d139206d4439807d1b1222fc1dd803c825b1a8c43881b91a59041e0448aa31ae62964083812d02c3008c555412d80122aa4280873f227641ac096882f1b12056e2ef85e101fd04b600480d91551041e1da8a5881ff015c048893f046a130c08340d98e7e58d4724906b106241a48fd833b068218f44e48615063e232c11283b9131d022601180ff01b22b24044812c82ab05c46d08168825b0024a0c8ac7152a17542788f2f23f612ec822812d02aa0ed4969888082ab489c0a1412d8baa12ecaab84f123fa0eec85280f5096208d44f1809125a6489a044c00901fe0364564812d162a1cec2e48501158e1fbc04481150c4e010c4c3846f0a66165470884f909c600044f2816b0ae605a45424089801217545638a31077646848cf8b7302aa1bdc37c808882ab00245638001150a28c45b985d5019617cc331919f1f5620c4539833f068222dc24a8fd50d061fcc5928215102d04b60048501158e17548fe812d0dee1be41da919f25a6015c57d893f098a17d2044d2d3011104b62ea91fb1e5e04b466d81438baa20c41a0833f1f560e644659152825b00242ea8ac710620d0419f8fab23f6000454291fd1e5e032c852919f04fe22dc24a84971faa489c39a86832a52093c50087f3058a09d412640d981fe0364a0c81430de2506409685d520d1050e00493ff153637343788104823f1bc489d8e491101036607f811f076a189c2e480d902861cec58a8043130e11bc29985311c2213e427185730dce208c20f81d706610536608812c81b300242cc80090de21cfc9ff8ad5023e03fc60888311c9247ec19d814d04ea03644c3414d80121bc45278c230351047e07f8009023e2b5451c873f0776050a08fc11f23fa41ac0b0414398221bc4096d06b23fa557c048845f0285047e0048a3727fe1cfc378883128a6392490d84b902ae336c10640ff94be03fc533411d8e1a4a7c16a821c81ff002453280151e5e48f48fd89c90f46047c37640f9a3f630b2062c64f0a9a1fca04dc50d1571022623d88b680f329c46488a2e80bb1e3c32881770021009e17f86fe803329d48d48a60802b)) (q (ReplayFast.packedGroup 6 0x490c16a81e51c1500de0e68275006e0bf466680e285fb06ec0008a7e8507198c5f689e4839b29740d48001150507060d181cd05c602d417e854f050611ac0f1904f095615243d58cc7038a0fdc3f087e309e218ac66981551936070217ec1e3047f1eac49b823f038507360d181cd05fa06245608a6714a2107c3a688550ce619c40c48af10f2a078c37d87ef038a27ec66387cd25a62ee454e42fd83c6179c0d186fb0fde0bf417f8a5d007a06a217fc1e3038a1f343f1886d0d061a2402e42fd85ce068a175d2091ab907360e681a30386078c11fc7690f563efc38e81071a2e1b1c26d823f1f6e01a46f1816685cf535c0f8c7cd038900de52e81d314aa36b401b94f0839b068c3b487608347008c00c82e302be075c1758019016a0b8c0eb82fd003202d40eb815f05c6181c000846b05ce0a5434c8af110aa19a4012845682e705cc82b415b8102056c234810b03d64c4c0f881cd0b5e2034373415b9f6e056c008878b03463dac73141a3862a11fa04bc5c90eea010c23780971c2235f20cdc2950bba02d434c819b0c32068a0cdc2950bba1a6417f819b03472fa41fb419b8b9241d4377819b034637641ff42ff85fe0c3c0ad8304861f11a408581eb26261ba40e681f0860b3edc00885c10dde1b940f685971be50bfe2e48987237a166c237429580f60554410829485fb0f3425542f7a26a0fda0dbc1b70c810b9e00c815f05ce0bdc24d85490a2600c40eb42f780460b9e00c815f05ce075c17182eb95e6126a0e0c12f02aa07c4846806900ba00342a6854b03810b9e00c85490032057c03e82e3016a075c16d86830d12055432842dba4ba32c49b3821720d64e3c6c980b68013002441c42d98012225a165c0091ad10b1e0048598858b0024b3142c3801239f2016c0090059072600481c8857700242bd42b78012157215ac00917c10ac600492ca855f0024ab4426b801209aa137c00904dd05be004816e854f002481042a5801239ca148c0090ae10a3e004862c81070024041428d80123eca143c0090d6907c600481f084f700249ff427980122f42129c0091ea109460049338849b0024aad42318012581a117c00919b9089e00491e8844b002494442238012570a10fc0092a8908760048c1e843700249b54213801217a2108c0092861082e00494de84130024914420780125092102c00927410166004805883ff00242c641e38012121a0edc00914f1075e004840083a7002453241bd801228da0ddc009155106e60048acc8353002455f418980122b520c0c009153505f6004843e82f3002456341618012293a07fc009151501f600482e30802000423540258f46139200cc00900322b1c52f8025158604c489b807d0a2605346c880ed021e02dc48180ff0d7e4e7c5788c090bba50340ab883106be051c4469297065204460d78bdc81ff002400c8ac7004a01f42898ab90cba0aea03ec00900322b1c52f80251586000454291370102179c564947710da1a0c6188dc722ca2bc43ce81750c9e0b7402e86510a9a300c08281791e3a0854132402580460092031c009158e357455c40258012006401286bf158e2b243f78a5f0102179c01ecbe515e2159400089951e5e34ac66d8217036a2464494892b11fa1e94028925705aa19e40f38af7132100960048019158e297c55c80250cba2f92012c00900322b1c9cf8ab915921fbc52f935517ca214c6788c310ce200dc5d8879513f60b543e68a8514e6495c1b38e53110a05548d780bd05950066004803d00e2144c01280810bce1cfc378807d00322afc5668181009a044466985dd0d0a13d4418806306823b5407f40198e7e009403e803d00e202042f3801902c22aea00cc0710a261cfc6c886f103d200049c7803101da03bc48f8837003229d441787eb043e097c6aa838904160c0c157407d804600f6004803d02620094a9591e905461bc4724925d187a41ac6c989c8807b002401280810bce00f456a8a67158200046c9938f17ca2a3432e8155001a19442a6854b00fa004463d81d31936172a03ec00915aa0004546841f11320afc53d840508862ed201ec0090e7e1bc401e8a6514ba07a492e95b71ad500f6004873f24b61bc472487ef02fa2afc92e8217007a177c2f0807d047105f63f7817d084e21540208225020905f639f86f103d235ac22a899482ef20c45a8812302ad04be3d7817c8243152c0b5403d8de220c4834834100122b542c991fb0c79009604085e70d7e009428980710e7e00f40908d9102c241ac0258af1122a1e84076812f083e1cfc1128f6d054e0d7c30c815709662a5a090c02500e2002437885130bba20c419d9406803300643cb918a807b008c012c0090d7e02042f3802504ea00f409081312a5605840208ace82c31bc48358797190a462c5bf8853289a087c0cc84150c49048601e80250d7e02042f3873f0de207a40908a6700022bc45f28a8d0f4205840aa82dd00f619441d28fb70d4e29ec0ed801082c31cfc57887a10de207a413a8d91009603b448a812e82b73edc0ed412f8e7e1bc42ee906910620cec0ab84f51a46489c13141218fde09d4020c73f24b644ec37881e9023e3e8c22a9245143a010208fc73f0de2392492d8d6b00ee108c493827910a903668c0873f0de2392489d89c905ce455201ec0090de21cfc56a8a65004a09d492d8e49007a) (q (ReplayFast.packedGroup 6 0x2b407180150d7e44dc3e7874516be21b420f8be515e2336c2b28035247a03dc4408255043d038e00a86bf00022a9420f8f2f233e038c5f240ad800216e45308f2b14b22dbc5af84530e7248f4056421f9c9242144469078807b0054000803d058e06e4118801916be21b410386830d32193c32883af104201742a681710b5e47343f9821f130500f6000803d14c23cac00a8b5f10da110c225868314aa3dcc327882100ba19442a68811057e05c43f987831306087c209403d8bce0df400a86bf076a00f489b8be504b72bc42b28035883e485c8b287cf0e8a05d401a82dd0652300a01ec3b500321bec01e403582ea0b746c4882d067e0c647248a00802b000415180150002126c3e78c310a91005600082a3002a00d409dc0010522020201ac001054600d400a80d517be04ea06ac0011fb62d7c5304043800225e4422401580020a8c02180d5002a096c15a42538652009e013908303b9035600082ac802b00041518035002a006406a8abb1a1a31ac341863081ab00d400c8001272a110c3478ef10562169200ac37d00020a8c08a804301aa00542808253055a096e000803515e244dc15b910b0f3a220455040438002010c15140d580020a8c15685e7006a000408a82a30596094c141825b226e035475b9135065242145f28c0313d10356618868f01aa1ae2165c0351efa006200ac001055a000400a8be5186219b47a14015802a2a8215bcc3118ee3d0a15ac00115763ccc552428380020a0c15142ad94ba3cac618428384a60004a7d825b025a45941c9425ba9022a4a129c00102a6054454b41a38a26075c49b87951ab906463da85471042210a09ec7b50279009e12d803b004e064442a8193032e0ea2013d10b0076094c0d180b70fae085c43791cb004d068e35181a284bf48f407c425b8f3e0c9442982d307b5094e3ce85ad10a21584371423f8b0201ca0d1cf7110e1066e6ae88510cc62a820b1d2cf029a0742081c25907f620c43e881030719056e1b59200829f186429c40ef81de03b448681570db61be457d822b06c503de89b873923fa02da058c25f1aaa0e3407b89d4812f10947fe8f22810b2eb48bb8e35179d02065af81b880eb2a148998a828087086c1624015800247f475b8abb0c9239c489b807501f10006011801500860b8c0a7804305c6068c00a83b10a9e020405882ed03ae1fbc000828302c611aa040c043002a18bc0d182e30762153c04080970c3a075c000846b033656540ad4043802a159c11f8a6703461afc00a862f06fa1fbc08a8e1f077e02140218a5709e21d2c09681510d42336c2744085802a0efc70f8115047e299c0d186bf0c5e0df43f7808114be021404b8a5709e204b40a886a12c6a13a204bc61d012d08fe1da80148347068c17181d7002a094c1d8860703c6153c11f80c284a7068c0af83d30a9202d417182db03ad07be10d818102a304b40a841cd883239e20d1c035002905de3d58fb71045050e8048d8d1ad50056011801480ef1d2c0f740378cba2a82017c29122f9005600a8037034600bc0eb82e300ee046e5c782ec80ef02d480982f6805f005401b86bf03461bec3f7802f00fa073403b8be50cc600f4555407d830e062203bc6fb0fde01f454e841f0bba1d2c278885510a6199c3348b4f17d21a6c08d820d042e01dc05b897b25a605da08dd22725a627ea03ec5e700f900be00a803703461bec28090130236299c0e98a590cc61a648cf917d187e3a142298455005d046e809811b1722062208dd013023606ec34c917d1e5e0b2c436845308aa13d439482ad0419046e5c7807d8d7e1bec0a140438ece1724313807d130e010c1e5859d02364fcc03481ed1051088633185d710aa2144210842319b641448e18175042e158c2ac88f720c617da0f5c6430076095c7ff8736805f3cbc27a802e839b299c89a8a56830f44d40c0417f840e45f200ac037034600540b1c7ab21fa01720a1c7ef0079017641080110d560172085c89900221aac0f5810b030d01f62e483c8802b00540c4814314cd005603e8037002a074c0dd80ff040e05fa00acdad02c6296452a8015089649144298d75242a03e20b1c6bf000236b453f919f056e3cbc071c8530cee220416a82d12486205c0d78cdb160d01f601b80e302c601f2071c03701c60624533800102c62a32071c03702c6038a0e0c74d0e9629020b1c2950385038e01b81a32026179c35f86fb0fde038c0e98a551b5a53c44298d2b089612342b2924502c6122a071c03d030203fc10380e3055e35d469593e30e963cbc5f8828110e502c605890330ed2345a0a1c0011519030e06182ec806f070401681c104a600dc0e081a30df61fbc0e6825b14ba06a4523841f0e9a215433a867715e2336c90b89fb04424b4c40b8e49028507360e68aa0806f070401681c1006e094e0c48ac104a62f94533403783821fbc01b825b14ba06a420f813b19b6485c0d48aa114ba2f9433186770cea107c42981a30df61fbc0aa89fb11324b4c16a805d1ce21b6c85a86830c220cfc31e425b8fde068c0e086fb039a0ad402fc7ef19b60166658821b04f601645e18e8518be21b402f872904b50ad60d186fb0fde19b486190e110aa3bbc16b8f33247a336c0da89fb11c6158c92a85f10bf2079476641cd94b206ec15a8af11b2632c420f8cdb24ba19c40da89fb11c6) (ReplayFast.packedGroup 6 0x53b48098a39153a00ec4fd832305aa0a2a04cc7ef006a1bec08d8099089603ba04cc015044229fa00ac035020a005454682a3159e103c35f874516e2442480180c70f3a00f4a068099155639bc33b810911ea23b43ef809d105a1be41f583f1046a04a47ae8f47133e234a04ccacf0f3a1e5415186bf0bce404c16e8a9d030a300c27880990fee35da00ac105006a1bec08b812b01ee005209ec0010e761d343a28473149500569bb8a8719b60052095cf431b7d045e0008035020a07fc7788683022e404ca76864f0ca25624a4686ea822f054c3e794d6820b000401a81050256045c546813d02cf29ec7048343280a2edc52841578892484209ec001081e2aac3f786fb176e036c7378a5103822a744298b711966159433b80f113f6485419182d508860a146b8824f053628e208bc117038504d60fd8068822f000408b83070256036c01a4117800204ac08287ef006a1bec5db80db022e045407b86bf10264ddc53f8d2b19b648f43508c2d026a4b0c92140db800217243b387ab027a3efc34887e90e3a1334034823b01b620840b38011061605da095c1050256051e546826b16e104ae01a810503c604aa09dcbb7000104ae000858f29ae1e543e68bb70f1a1e2c17d932f0ece3e4a082c0010fde00d408286bf202653b408d8a9d1472589c3a584f10ee2294401d95830a2207ac2bf857d201d046e000810529da00d480987ef176e00d437d81c1022f045c07bc44b01ed045e35f8a3f144e29f46958cdb007613c47978872820b000401a8105151a2b0408b8a7b1c120d0c697940514721dcc528411780022a343b88a510e9a2dc48848795158219cc33881e30fde1bec0e289fb198e1f349218a9d0d864042082c03503c60b9a071c9970359035626d80670f6a044c04cc0011aae04cc39040438e9a292a01ac03501fe06240bc82070de22d7c0dc8de9197a05fc341821b0f9a00e40dd827b01a100e6000864f0a9a151c29792870f623b9c03f4035806a2a3456486f10e7e2dc4a26950d221207a401c8e6f155635fc33b8b51004a02444ba8123115500e601a8ac90e7e1bc40f48a8d2a1a2dc4a2680430072012c2ee8b4f0cd225ec4188d7f024602441a582348073000435f85e7151a44243ca950d159e1bc40f4944d05ba53b44108185248a065c0c98c032c4e28e4221812b024a0c6c01c80f101322a74278803b172a29441278b6481330004a7680a90b921864089826d20ea47b4403822280870004564873f0de207a48848b71289a103c5608043022e40246a78025012223bc04c8f77236e28e47ad93bd09e22a7204cc8f50de2111c164821709ee2d445ca8617105e22f47ae80d4806b00d4a148b5f28522a1404c80e3261d03de5af80ef96e20264071d109242a15944fd40358de21cfc0f49635006a038c9bb825f14fd00d639f86f103d200d4071cd2b1ad602662259244806b00042f3873f0de23924b1a81e9227600d4695820d1ad624f421188550ce6065c6018193150653b4513812b07520a0413e870d234a0262068c8311afe1cfc3788e49069647ec8dc8d750532034206ac20107e102a60008619113d028633b9006812f163c541820b10ee2772038ca8d15062a14513925b22764da4658925d03ca21dc0da832c8087215432e86691582036455c403585862a3454287ef008100661a78000802b48f486980f88003005428980710032075c08d80190002126c00a803502621d1c3a483f72026068c2a4403580320054038803503ae000424d84ab0a262bcc0af86070c5e44dc5788be51b221e543ce80ed1216010c1fb80970df231fc10a822b05521c7204bc03d1771010e00c80150a26075c038800117ca19742a4849b15e6404c0af4019806a18bc00a80710a26006402181bb03b6175c19d914d169e31cc054820c803300d43178019002a01c42898001008606e40ed833b0bba056c1d78103030224dc0b0404380860054038841f006a18bc00c86fb0a261d140a688550cba19a489b8af1016e03b401e88ff012e35bc1af8301065226c424981af252e079a04bc82d02ae13d43984043802a01c4000803514ea0cec20f862f00321bec28988551b12199c578809713f500d641b8015806a0054176803503ae000424d80b50f9e0b8c07b91651a8e442c10b4015806a02d4000849b0f9e084c00a81ff000221b48a086832026193c328958928f61b9201ac001006a18bc00c86fb008606245338acf14f61d1420f833b061221547918d89226e2bc48a6879d007a03b405b8d551216085c1158259057a4212021c043006a04ec06a80150d7e107c31787cf0e8a2dbc5af80a110da215422986750cee03b405b862315e2242c12a8731210a1a9483c4043806a18bc09d804301a9028620f862f0e8a2dbc5af885508a2096a01ac015000200d40c4864714ce2b3c5798745083e215489b8af10f3a00f40508aab0cee03b4a0680ef02ae3fd445d40a18c8e00045678a670312107c3a28855226e2bc43ce803d01423624601810506820ca41908c788143299c0008acf0e8a191c0c4841f10aa44dc578879d007a50342f380190d7e03b416e81570bba1b4c0a380bd014217fc6598a9c807b219c6048193016d00d6000803d006a0b1c0e981b9046207d40dd4035807a000401a83b50b7229847958a59015b2dbc797873910f621ba01ac03d06fa))))) (q (q (q (ReplayFast.packedGroup 6 0x289c5188a2b2302051a080c00101b209d404b87ef002a0e7408a86d901de506435f815315922a747378aab09e2555c3788be916a2489c080415399b6054c5518a9519ae055a0a9ccdb0de239240a981578d7e34ac2814153a6d22a3c0a3d23d1a5635aa06cc001012e0054a76877101b2051a0a4c3c11461051e0008015012e53b45738001002a0e74a7682750266067435f87ef002a0f0466d8d2b0a7504ce00094ed0c32227c67e82670466044c19982a0812f005404b813302870efc0b04133802a025c38a801b077e03fe5238c77148503de3c5878d05f6151c2a582f5265d006e0008015123a0e74072921318fa0ba40be939d00363df4978804901ee052200dc001002a2474909820501ca0e744f3801b0951025e04b81890352081c5be4097800204cc04b814301fd04ce0008133002a1dc40389419277a03661e081b080e3000403880d9260a484a0a1d1d52bce08140d28704826704cc04b813b01ff1cfc7ca40978002051c04b8bb71f29025e2c786f10f461e8492d8e49012e050c5508e7101a101c600a83c100e228e407f8a2e8267000400a877102520f0451c8a271c9e28ba094c001277a484c63e8205047a091c034411b93ca44d4547410994a20f0c51c40d995722a0c0e680d8820b46046b540ff9b1a40245188cb10365025600c8ac904d629ec0ac8aab0de207a48c185f92abe025207cc7671a99036606c8ac081bb16fc3f08822819748f4059403b80762142063d1c302c502ce2ea80f8813b000439e860481275434551405594fa29fc7d68a84809b2aac0ac8f64806f198c01b403b8cc6145200ac03b009a005407f81bd2bde20dc0ed4051848a20c2026c11b007606e407f80150a2601340c088370252076a026c0010076046c00a804d01fe06e43a286bf0a26140404981bb169e01440bc895701ba0582028c019169e17743788b351afe1b6c1a5805500a2103484480c70165024e066804c8077000408d80150a2621a401d8093019639bc082803b002a21a4737809d0236032ca7d85130212053453f8a8f145644248698b71081e13c46598b4f007a031c82287fc813b000408d80cb012600ec00a851310d239bc04e81058cc617c442884af0f2a1c84099871a813b00ec08d80cb002a144c08a809b14fe20dc04e40cb8236024c01d80150a2621a408281091cde054c33185f30be245ac39c822510a2032406084af0f2a0b5c08780ed175623ec065853525ce0f9c05741538076046c08280150a260424280804d0d7e29fc2e88a2b081e11c4869910916e205345a7803d0cd222b40ee4109950e49f4552410580021404049803b002a144c08a8957106e041493e8108820b046c082803b14fe29a451f8745247a1ce4628825917aa045e05b924e820b2a1c14f8a4b2b1629d204eca8f025229b2049c03b0236005428991850cc629fc551950d154900ee08d80150a26024ca7d809d007609c40a681052006045c5b89109081e20ec01e80c7144a2ee46cc940d169e1be44f141298686056a08bca292bde29aa082ca2714fa1aa4534403b8002027408d80930076013400a85130ee6071c024952d0bba32cc07886ad1ab5024e01d9013009900ee08d804d0126027438c80cd04e2543400a85130de200ea066d4ed0001024e00a8513023646143348667009a1afc28080a903ee027438c807504e25434049409d906e0052049c01902622a1469c86f1096e2dfc0f4852512350136049804d002a06f40d48513106e453c0ed4093802a144c049804d013902e65ba8000813b197411285eb1899024e08d804d002a144c55d8a83145e05345b8840f0cd2400c0638157013a0242037c15314ea3244519404d802a144c03781a9009a024c65781808127000400c81a90a26255c7be81bb0412196416c837d137a02e2026c06f023606e43a281a9002a144c0bc809303020a9c682804c812705e43a281a901fe144c03a81bb0cb2024a03ad3bd000101be00a807500de144c41b860c80df046c0378075002a144c2808f7d0b1e0334a83877d0cba2d740a685eb175a0bac0bd8f470dee33a2066c0010b1e1e542898869078e04f47378105019a2a82082c0010a2619745ae85eb080e1904887837281372794552406f82360054037851280eb000408d80150a2601bc12087730b1e1e5439084af022e3d94082406fa30a01d432e8abb2a1a2ae201ac06f157500c604d80310de232bc01a8a7080632a5c0188a928237008c00a409989e22d3c04c4117841639ac53f4109948629b4a1c958a820b316c55040f78c0a134cac640efa65a000204cd24903d502064f28a2a807729a453e80358bba01da00ac0150312081c0408035002a05fc0c44035800200540c4820701fe00d401d8099000206ec3f7818906fa04ec0b0874d1aea37a465e8b810f9a0ebc442878b0436151c3478d2b01b6060415784dd2aae190c74a809f119500ee00080150312081c07f8035007602665db8208807700043f781890ee205843a68d751bd22e041d78cc704360604157868f1a5653b432181bc802b000400a803b01322a341518acf081e2dc40a686690cc62aac80180c729da024451c8157013b2d3c0da40998076005401a86fb01ee2a1c3a28b5f029a2dbc22981748077000400a803501322a340b3840f1fb200043f786fb0ee229443a68b710cba199c3348ac12212) (ReplayFast.packedGroup 6 0x6a00bc1010076041c2c5804d0672005c35f87ef020a048442a885105ae045402d89e51545048608a86630cd2199c5518a6d26d2470c087809108a22f04481886f03ce2852080c00129da005a026c107002e00ec3f78101019a01340668120820f00ec3f78115020e04a40a387ef0241016e8e1805a8253000400b8627177d048658a81150216279442a917d1546108422a805a8217198c3338a4315460c34adf8174820f005c082c0710029040600a801702aa042c3538120809f0a5400a40178fde045400b804f02ae00ec00b804f0106162c0f1813902022b245288ac114f635743788b3d0f2a1f3408341018076005c0278083226a0512041c00101ca31f4909959b080e214c3ca81bf0c09013e01d80170b161fbc041804f02021fbc01d80170b16020c04b804f822a2b245288715009d020e0008015002e17b47b581550019005e01d87ef022a005c564863314a21c5403a804f95824e3c1358aab010642e442a923d004a0244460894d009e1c1c10c845f0be1005e01d80170129016e2118d6a802f016c8be9141060621ac0f98d5d15c219742ee9369002d016e3f78105022a2c544f2805a820b000400a921308ca475a04ac0970201016e5218aa315424974adf830d271e04146b5403b80b600ec0c4809502520004a7681bb0bae1a6410841298002025401d818900b61b6401740958076062402d8115035202545b3845103dd025604a803b8002016c3f78115007653b409481470002052ea7687ef022a046a094c001007653b402d87ef022a051c00094ed0db209d43f7811513ca2a8c53691c326d20eac08f403b8002016c1e887ef022a00ec560865d10aa279420390b3155500ee01d805b029605643f7811513ca04a20acc00107a242cc20388550cba1a640f9414b8076078c02d87ef022a052c0abc9e502522aaa0a5c001002a31f4909840723ae214c07088550f2a197414b87cd15dd051e4f28aaa8077000402d93bd0a0209d43f7811513ca00ea02dc01500b601c40c481a9015a025405dc189022a0df40f740ad85222df204ac00103524ef40dd805f80be062202dc01500b601c60008155001a01742a3862880b7045405680bb00e204045648aab15822a743ab805b08460252080c0150126036600081550201024e00a81550126100c91583ff08862e0c23e886f02d6073c3e680d880e300041e8801500e242ca05dc0ad002a02ec04b8c82825700041198b24812f00540aa8899012d04a6a0c8aa3151e2a846b99369271e47c492e925b1392041643b8cf0817700040389212815b00049de80ad01762b241358a7b1556020c91e90b90f4203b417285d521e502ee056877503c6000400a8155020200540aa80bb080648ac1ff8b8308fa05ac0e7878901b315343c380d9107904061608dcb23ae1ebc44540ad80024ef428082750fde0a4c056803a81a31cfc9a940bb800200548eb85c5002a05543d78547103e55740b540ad8032045404b8ac904d639bc041923d0f4643cc61c806d01da02949064097812600540aa83ff088611a443880110d060482049c001002a01c609791d680772aac5518aa10d1e0104438913b090611542298b230d9d006e25f82590de23db4691918309d61dda00ac015003600ec41b824880ab2614000403b802a0154000803b0036144c00a82410ee601c405f81bb2bce08742eb80bd029501c6000803b0ee6090404b80710002006c2898663002a0e7442a8407181a0dea038d3a90029015604b83388077045400a8097017e00ec03880550002025c00a80bf00e210f438c879729da005405f801b04e6144a01dc015012e02fc00d851300e210f438c87970126033401d40938002005405f801b0a264ef40cd40558036144c04d805524fa024a04bc8370035023e39f8aa280e3008c00dc01500e20ce4047801b0202025c05d81430e2a04f43e780ac811f005404b8071011e1c5205dc3bf1495023e0a183bf011d006e00a807100360ce2038c001002a0e74038824901a202ecaf391d5040a06948ee810509ba3b0a082c001002a01c412483d701750346000801500e209241ce80bb0482579c1eb91d5043a4a6c073804700fe1db40be40bb802a01c404b80a1878209ba038c01500e232b404b80bb087901c6000809700e2028412095e712ae087405e8721095e4f1c632812b1de217d434185d70c9d02860388275012e0b0c11780a1028e0622038c00106fa045404b877329da4ef425082a303de01c409440a18baa02840688178814302840824153851a2a720a3c0190baa04c491e810515922b3c5bf86f100da07a46bf891a820b04c466b8d2b18ae041456140e1800215bc2f640d9a5b2000204bc001002a025c19c8cad01b203845db8015075629a4539953914da034637880d081c30004a76824881b3005465688db1bc902fe1d581da812f005404b80d9123a1c5406681430002005448e839d028e054c39d81c10e9a21247628f07147e01a407081ed017e5634a0780f882a7005448e8147022a1fbc79783bf19b6290c0ab89e501b629020a3c0151e5e0efc6958cdb147e290c5248217221248f40124101877e290a06cc001012e0df400a839d04ea03640c483c1037a53b436c80ef03760604157817928323cbc09691530de2000a06cc001002a03640808ae7028e1cfc5db8148828f00045db80150782)) (q (ReplayFast.packedGroup 6 0x34ac66d8ad7185900ee088803b002a07c42a8813d01361e7c41b815b0cc61774065885482b7026c6868aaa8137005c08a809a827b005401d812983e2064400d4111820600ec00d80171efa071c0bf8410820700ec3ca8049802a00bc0df8048807700ec41b803b10d204a40888017022a0ce408b87970f3e3c745398a490bba14746288259020600fc14283451182242407741179586292c53a84a30f461e840258a130de209644bd87350b0e13d43ee802905f20c0c88d80ec81ef033400d403b8252044400b8795002a54f408b869901ca21b43e68e531da600ec07b41298036005c28980cd045e54f42ea8cd7247a34ac08e879f02434594616411d95861e8c4e441118036005c06690530222047428981210f2e06ac5394121822a279208ec111002e006c06690530d7e0454126953d08a20eac9228871233e057443792150122043c4e689030a45044600d80cd0f2a044441b8117802e414c08a953d0d3231ac4f2411180360054095805d018a226415f864d0f2103fea7d81d3008503866a281ea80871d1402140d785ae2a945368a4308461e74067c11718a1023619c801b0d7e005c08a86630cce19a44278aa514861e7c194810f12060442024c06b03a6068c1008128806b2144018c0170262198c3338669154a29b45518d7307562bf40f484b7016e052c4548d4a8037005c08a801b0062012401b85dd006a066c04d88550f3a1e7c04180cb011a2a82065c1150be6065402b80ed1292239c3ac80ce811b29b404683fa8107290c0d58a3c806b00d400d8204806b006c02480170336048401a40498a26070c018c01b002e045441b82a30062020c07f813d0196035c024809b22821fc476740cb802e20dc151801b006204f49ca8abb1d6e2a8422991e50195012600b88370062020c09e82a3003603fc02480d7802e0472024c017003600ec00a8837006207c404180e100ca134426b80490b3e071c868815b01ad04768618aa51e86310a070c017002a20dc1519395088600c404181f10f2a000401d8ee910f20e6c4f5958c810700540fb814503e201ac20388530f2a1c84268812b01ad00c600b82a3003608bc63b82268037020c00d80e100623df40b28a47023a29c20b2c0171efa071c072865d1aba21543ca84070d8e05948bb92eb175900c600b80830036038409880310a02048455c8a47157600d40a3c4b70a49048600a83e30cba35745d6808510aa1a142ee818b11f60b5c3208559021d038628981c28037020c0728017002a06fc00d812100ea051c0278795020a00c40708547040e0b82041c16b002a05f408280e500ea181426d808282d700540be8105080e05ac072801700d6006c0d8803510aa19743028547040f133c3624205802a00bc0f5806b03a6068c203812910a61e54100c721278e13448ed80d6802f008c00b411d8a3a2a4a00cc0190239000674a800083f72ef400041f7a3aa00020fac88f000107ce3e4800083e31f9400041ed85e600020f5ce070001079e13b800083a7255c00041cf913e0002005c00b000107365728000837f1dcc00041b3a07600020d8c381000106be5fc800082cb059400041a587ae00020d1cdb50001064e81a800082ff1a44000417da42600020bdc6d9000105de6ad800080ff01fc000416b98fa000206bc0d70001059e239800082c733f400040d38032034a0adcb4300010566a71800082af11e4000414b8032246a0a3cc8b00010516af38000826f04dc00041399d860002094cc87000104869d88000823743e400041078bb60002082d1d7000104068ec800081fb41bc00040f793ce0002073c0e700010396072800081e30dcc00040ef803208b2074c3750001033e00c80ce817710ac00040ad885a0002055c2430001028e11d800080d70904000404f84660002026c3c5000100ee1e38000805f0f44000401b8002351407e4017815600ec0c48187002a005c01d80ab0312006c017403b80021fbc08a804d00d600ec4f294ed155500ee0358017009e00ec0268a9d14a202b4051406b8076013454e8017009e294403580a38a3a29ea035c001009a005400b87e50f7e028c00083c7155609ac42a840705bd0136000804d015600ec0a5404d815600ec00b87ef03c601ac02681f1228101ae00080150fde04543f287bf00d6046a056c001002a06443f240ab8386000400a8017025e1f92006c5470019028e000806b84ee484a02fc7ab01ed013e00083d101dd00ee00b87ef022a3df401d804f028d016e00087ab21fa1a44815404f8076005c00a801b1efa1bec3f7806b0032045400a83e30bae198c901916b05ae48f44fd881d0ac615642fb9063014603a201dc105002e00547be87ef022a00ec0a380171efa005401d801b0fde013608a89e5055500ee00081e312ae1eac06c815501f203dc06b88351f6d006e0008f070fc9005e00b8189009a00ec00d804f052245f4082404f837604541be810523860a1c66b917d0d320e5c2298f59119500ee00b804d02f200ec0c4805b009e0a44438869910e21a0c43787cd009e17243138d7d0002076c0b08015143203646d08155110a03c4977404f822a0df413d8cdb0de22dec8fd8831009e0e5c05588ca80b7005c02681bb00be06a2026c0cd002e01d400dc189035202ec05640178076041c2c5804d0202005c5648a51153a2aac53d923d12da) (q (ReplayFast.packedGroup 6 0x9fc428856300ae043c4a488fb20c6126411f40198032001c011851304ea005c5158aa520a62a8c6b983c1029a321457e866903d202dc0a581fd01625312003c019002e001c13780a1045e175491e80310cc619d4015824d01f609e44cf803510a6108407680910d8213d40144035802e09bca9e884f1a5611440f0811c806308bc91e85d510a22154a9e880305ae34ac5bd887b016640b408e402b802a04ac026866d018a089c341805d188e119c1348d3c800f005c00c8275002a1fbc018800700e2036401a80931582320c7378ac9147209ac53d81e5232e141c28090b900da0e0a003c017002a0f8c2ee866304fe45ac040923d084217c442880c10ac627c44fd8057021e001c82290f3129223ec0398585005500d613a8019002e1fbc018801500e2025c7378ac9147209ac560935d0be6468485c806d16560a2437a8b51034100c600b8a2b155600c4551402b8a6e02ba00cc02b0a26006413a8017004621443338669006a28c4561924921a6105c5a79528806b1bc428988510cd2199c38581e907de052a015c01904ea005c015826f03fe21444298199080e00ec2ee865d0cce108411380ed121600fc1268ce7006a2b2201fc017002a013409581af01d202a407381f500d2133c2a284ad09fa021c6f785bb244a1baa01dc015038600be026812b035e03a406280e703ea368c03484cf0a8a37bc25686b7015213f2015c01904ea005c3f7801b005e092442886670cd2214c0158421159229ec07686f10bba242c4d98830805f006c00a8137003201340178853080e03a407381f51b4201a426785450ec900be0178853042a101c078402f968e018a00cc01700321e743cf8797146200bc28985dd24922d3c0a4883714e60e8c07d872d09ea01441a28347117218f41909082805f1e5c3f780152a7a266c6868c6b044e1a0c02e80c5009e099200cc017003221a4289802314662b0c3d186f10bba20c45a792490782012c4bd8123106e29d407d8345068e0e3c35e401984ea005c00c802e80630f0402040198076005c00c839d15ce09240a4837d0f421bc41e0869902a206740999209145d006601d8275002e00640158a7b1472324407d85dd0d2e1a6c0288615068a0d1c2a9402b808200c200cc03b06fa00542f38275002e0f8c0158ac9147217743d187a10de2012c5a79249106225ec09f8123248a00940768019042e24f426184f1244d00ae02682750082177434c913500562a540998ab8807709d400b801b005f2b0ca9e80a10081006e00a801700e204dc0978155020a01a41ff80e71835005e046801b013601dc03a803b03b602fc00b81b9022a105c017816104a2147462887d1007e0602017c075005e03f4024407780361e540248161013601d401d81db017e005c0dc81150a3a0fec0c087d30fa2314401fcf7d007e06ec45f84770369012602480758136006c2ee8017007605e40ed81b90de2037c03b883103020d141a38075037611dc065c63d0d79026e00b801b007606e4289818901070a445af403b8036005c041803b04a220dc118403b803600ec0e98181013620dc89a81888137020c00d803b002e06e40e98181082e09d41be8513031204b41c9403b8036005c04d801b02f2020c00b81b90a26062401d827b16f64594695820d1226032c1188250819709d4041837d0036005c118924b0dda07e413140838036005c04d8083002a07c400d85130312005c16281910435020e041801b002e026e41b81890d320b12041c01b002e020c0dd81790372045428981890136050c0b0832922ca09ec66b8d2b041a06d446189bb211212fc383803f041d026e00d85130312005c04181bb02f20df40dc827504f6335c6959165041a06d448989bb21121bf441882310406492a041c837003606241be8115019a01d40f7403b86fa006c00b81150a26033403a81ef054500d64298421136638a2005c0e503ce002a018c69915c1006e00d86bf011a00ec01a80f70062026c0418a4302b620dc53683fb0a3a1f4429240838062023401d9202806303dc01a80170a2600c409e80830196035c0d58a7a81af03dc2898031006a04f404190d30241032e0ae8aaa8063005409480f7006a023401d801b0d7e005c065809b01ae20dc42880310cce19a43318329021a2a8c53688010fa2147450540d78206032e07b8035011a00ec00d86bf002e144c11780cb01ae31d46248183028d032e046803b002e03dc1178853222217545678ac319ae47ec21089c8806b023401d801b04ea03340708111006a038400d80cd002e144c07f80cb035608ba088c0e106fa03fc41b80e10207006c066808d0076005c901822e81c3023401d80e081ff144c065801b019a09d4046803b0d7e005c1178853222203fc06b8c75030612dc2108485035a200207fc08d0a261ce401d88532222175400a83e3132e035c63a813f0de22dfc5cf86db03fa052a06bc08d0076214c88885d523f645942108c2c8197023401d8017159e214c2038421084607ac6958d6b1585023600b80ff026100ee0818111007605942ee809b011a1e743cf88550196005c081803b067204440b2808d10aa026c041811514da147406b41658222040c01d8513027a1e7c041812114f606ac5554121802e55cc0ae923d0d461754090415d94da3d0c1fd413d802e0ce45678aa5149629d494a9379247a) (ReplayFast.packedGroup 6 0x1bc869814d02d2043c05b88fb0052177492480311dfe1a1434b80fb115a32cc4ea81dc80630014289801725fe01e2014c017002a0f8c517865d010900360118005800a0624003800d03720b140b784430312005410d8d0d006100360028007001a1fbc0c48cdb002a04ec01480712282061c3e687670b92016a014c1bb031201640d4400d800a062400681b90106001400682310312001c00a914110da006c10d400d801a001400a8007005205840c48017037a0ebc66382af0d321f2a006c005001a005403882a4801b005400c8006800b00fc002839d000e005c48e8249001a01040ff800703ee101c0a28017027206941b78591006e2152020c007002e04ec48e400d802e092448e8145002a03ac1ce806b001a040201fc005073a001c00b8015123a092403581f70202101c26d86dd0e41001600281c2804f290c5368017145654d44ff8d550e6e1bdc11b80f30e5900160138007002e005400282a314722b3c35f801b0bba2d3c92490d302d205344568091016e03b40da89d504ba50340ee823701ea32ca018c191020a0ffc1fe81712b6100160138007002a336c018801b02d200145b780c6800b005c0028a328063336c003939508aa00fc5b787cf18d60104018910b0092094c523404986fa09d40d28393214d010600b8c31145d00fe00b8a3300622aea00dc191020a006a013c0270082070a013c0070276009c2f387ef002a48f402486bf00e200fc331876722da39aa024c0171472001c37d8ac104d64d740f288510ac6490c4fd4041804e48f404b866322d6480c82891c31cd60b5c66d81b50ac6024200ec01703b2113c00e848d080e02f40f9403580ce02ac080402980d61da40fd864b1746039c08d4027800e00a401381c280531eac09d8017002a2aac5158cdb1e5e00d403881e3154233fc02f4027800e1eac09d87ef002a331c00c80270d7e00fc8288cdb005200d600a83e3228245f41cb85dd0d321f3407a8f9f100900a600b91351451009e3d58cc703c607143e6914103a900660aa8071025e078c0e2815908d23eda003c0070032009c01481b9002e06f40dd851302f2011401a86bf00822d3c0c180a70fa6069a022c5d700c1010628980171e4a06f201ac017000e06f400c81bb004e144c0d482d90cb23962014c023004f001c00b81bd02f200640dd83c1004e06e40c482c504621bc45cd8b931c9205bc166822903be03243078124804f001c00c81bb02f2009c00a8071166a175c0c491c30de2496c724818d1062252400a83e322fa05041cb40278fde001c0c48019037606a40bc925b00b1006600381790032009c28986f10372005c0de88370bba49240ed883101be0d141a380ca804f06e40c4823103fe2e6c436868304360abc30c8699002e005403d94e50c01006600c8007004606240bc86f124b639245c3894b004600640c487ef002a009c03e8699217a02a2013c189002e06a434482bb0a02072200dc8210f02017200cc015003600aa003c0270032144c0038017006a2474014885110a6357433386690cc62a945158aa31486108425b8ce119f63ee405b80ed0a4a142410b88e703b2034a014c02920a500d600a8019000e005c01a8853080e00ec10a959b20e20ff45a38a73088628c45248259049500ee41b8106806b001c00b891d004e00642898035146229245618f1d21a605349248b4f210654a4076825d04ae242c07789e0806b001c00c8017123a009c28988690f2e20dc08b4027804600660138017003209bc003891d249200145288ac92a7a2b3c194830d244605344ea9083016d001692485dd002a0f8c0c783970d32360c5bd845301ea2cc40028805123214dc029866716c1009e00b801904de001c01d822f0baa48f448e80350d7e009c5288ac92a7a2b3c186898d01c633ea013c01704de001c91e8cdb004e4da4059403b8032001c00b85e7123a00d435f803b159254f437888530112214201dc019000e005c13780151a56247401a805d057e0bc435f8f2f036a009c89d936900764d9404840279e5e2924561947706522dbc013403b8d7e179c00b826f002a44ec9b4906505ba047c0c281df248a065c22183a907fa054c05d8112806b005c1378227054600c60f2925d24862e2c66d82ce8033001c00b8019006a177401d802914562a8c521913b006220ca01dc017000e2aac5288ac9147204243318c3f18721bc426084b9019203043bb870b13323c945a78025042d00d600a8071000e005c48e8019012a2aac5288ac914722b04135935d187248f43788dd72c5e56e436d84b9014a1d4a018c10b178d00663f78015002e001c022891d005600c435f803b07be00643338041006a1ebc0ab403b802a001c01587ef002e247401886bf008a012442888550f2a0b5c2118035002e00fc020803b0ac6157ca0d4049802a001c01587ef002e247401886bf008a199c02086190b92073c01a82c10f5e36840828ed10a86203c3774041807e336c0ba9369226a2a5201fc01714a228e404c8a9c8077470c6b540358c3217240e78e531f6e3eec2984031800e0054018885110aa101c29e8ac918d22b02018c65d0cd22ae45238ac11a560c346b5402b825e0554082840307fe566c083839101e10066003801510a221543ca8407239a24ccacd8106800f001c28980190053175c331801507c621542f884230842)))) (q (q (ReplayFast.packedGroup 5 0x3e0f181c48007000c00280b5228200140af80b5000e4da43ec87db001e214442a84230029003e00386690cce02dc0074015800e0094007cd2b042d000e001800f00230014038802c801f000c015800300e2001405a80030a922f0c255812f020a00ba006d23d016d000e00280b508d6112c8be80050006153c006846b02be02d4007801505d9003e002846b051e001400387430de202d4aaf95bf061a19dc05b801f0d461a8410b4003800a11ac0af86f1002e0bb400194370955000e002801700060074006846b003e1a0c014804706de0134410864f0ca21534a46800f258e009ca8c801080531dd42e4804d1042193c328854d01d6003c013801125da36840cf80e8804f01340e5808b0ef1007e0028de901690076003800505da49f42354003800a005c176800d016a11ac0af86f10baa0f5400285d5022a09d40af837d02f60fdc3a084f11e5e37a4351800502be1bc40018614802f001423580b5089645f4002846b001a02d400acde90d0653cc01c400d800a0ef2003c1d7000b00140038745002e06e2003c01d000a001c0118042800f00742898007000a01ac00b800d0ba2175c33180050e7600546dd8b370235007600b80050086001c002873b02ce070a00bc007000a00740e080050e76005c00a817f0f563c1c07c90fd0e3a0cd40828069014603740b6819300220ffc23483de803b04ec003400d800e001439d8017002a05dc05680e703e6059c0218fc30381001e002800d000e023c3af8131003a001400a80710cc62794735916b240601142b18703167100760068005000e023c3af80d110aa214416b919f187e48f438189fa801b001439f8178800f00140988023038600140988b152832005409b804d025604cc0f1800701d2039c03f8da100d2132c2a295c6800f001439d8015020a13543d785c5103e3edc003807f006605ca003c015020a15142ba4005803a00340dc8017037a001c1e080050a2606ec2eb8f25169e20dc0ed80fb22a61cb402884f523060d1400f823913aa1cca003c017003a06f41e080050a26001c1d78023037220dc0ed86a9229e06040d484d9000206cc0a7401d805200540028513000e005c01180350492009c0f980bd01d60ffc2218eab0aee09fc5158a6d154a36dc0b4801d029a446413081d0804f00140118017006a092400380290a260054203810522d6215442985510f6a28ac5368aa50cd21e7c076803d004e01ac05c8721151e4f1c268801d1096476c04f4035906e0012014c005000e005c00a8023005200c441b81f301ce03540bb90b700d202ac15c803505de0a7401d4031820a02b406a4029800a008c2898017106e) (ReplayFast.packedGroup 4 0xf7c0bb86c70325003e0028017002212ac2a4801f0a26453c00782b31efa0fda00fc003000a153c00883a70e9212ac05a860b0f9e2d8a00ec0050f2a005c00884ab037e02e415983f70036144c2ee8cb4803700140018011016a182c5af401780020014003800302be084c3cb8513002e480c1764019800e198c2eb81b725cd005e00080050426144c2ee80110956006406682b301f6005c65983f6802f00040028019002e084c30c80cd02c6044c15c80bb1ca2100c1fe86af291a3aac43e901a8033000c0008007000a084c289815f0f2e002200bc005000e000c0af950d08d5004641b8010802b02dc0ee82550af21902008c0050006005405a87cf0022005c8a0801a802f001409380b4802b000c0028549290202d2008c001000a20dc109400f800a2162001c001000a126a000c023000a02d40018001001e00441768015000a005c8f083f6802f04ec3b385c90232016a00ac005005a0046002800f0006000405a869928de07b4221917c801f00142358001004202d2000c0010022000c00080190385000600280b508d653cc003800508d6003c00187ab081e030c05a878b110a070c2a380db278e37a40d980010d0604d2007c005016a11ac65e800500061f343d5813b0f16331c2a7854707ee02743a784f1095e003c0668cd90565)) (q (ReplayFast.packedGroup 3 0x1400380030036144c00883a700120bb4009801913a90036002800700061f443ce879f0022002417684ab001a22a200ec0050006001c3ce879f0a260044255854907a6453c67880ce801f001c002801700120bb43b781cd001712bc00d8f650a25002600080050006005c00884ab0012153c2f18749074e0ca412c800b038e05dc03280e71bd6046a005c0050022005c2558f7d0566070c289914f20261522004c0050002002c00b801100d606fc004800f08d600c40f980f101ce05dc06a90b700d20a74af58054801f44240034009800a006c004851280170014000801700221e5400e85e3001e404c0058031038e) (q (ReplayFast.packedGroup 2 0x71c19482591bd61c72005c007000a005c3ca800905da01ac0058720801b0014003850100120bb4007801b0a26198c4288005000e000c2a7874900220e9c00d801d0d7e1e743cf80091cbe144c255800d16c6000c1948005000e000c00884ab089a002417686630ffe48f400a400d8f2a1f343c58535001a) (ReplayFast.packedGroup 1 0x5000e000400482ed0036480c28940018002000c002800d07ee1d1c00b801109561e54005854f074e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466176 : (runProg 6 (evenMask 217) (s2466176,get4 s2466176 0) p2466176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h32 h43 h44 h51 h58 h59 h61 h64 h110 h117 h122 h123 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466176 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2885 u64 64) u184 184),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3993,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 Z309 71),Z3247,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z963,Z4081,Z963,Z963⟩,(R u32 Z1590 32),Z2355⟩,⟨⟨(R u43 Z490 43),Z3471,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u7 Z1129 7),Z1799,Z2551⟩,⟨⟨(R Z631 u69 69),Z3866,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1333,(R u7 Z1973 7),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2907,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z856,Z4015,Z856,Z856⟩,(R u32 Z1496 32),Z2264⟩,⟨⟨(R u1 Z370 1),(R Z3312 u96 96),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z999,Z4115,Z999,Z999⟩,(R u1 Z1655 1),(R u43 Z2399 43)⟩,⟨⟨Z538,Z3545,Z538,Z538⟩,(R u32 Z1172 32),Z1839,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3932,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1377,Z2005,Z2770⟩⟩,⟨⟨⟨(R Z164 u2 2),(R u123 Z3085 123),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z886,Z4036,Z886,Z886⟩,(R Z1533 u96 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z425,Z3352,Z425,Z425⟩,⟨(R u117 Z1048 117),Z4146,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1710,Z2437⟩,⟨⟨Z569,Z3661,Z569,Z569⟩,(R u57 Z1226 57),(R u117 Z1881 117),(R u51 Z2650 51)⟩,⟨⟨(R u71 Z714 71),Z3951,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1394 32),Z2045,Z2792⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u51 Z916 51),Z4059,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1552,Z2334⟩,⟨⟨Z459,Z3390,Z459,Z459⟩,(R u70 Z1093 70),Z1743,Z2480⟩,⟨⟨(R Z602 u5 5),Z3752,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1923 6),Z2666⟩,⟨⟨Z752,Z3975,Z752,Z752⟩,(R Z1427 u96 96),(R u57 (R u43 Z2080 43) 57),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2891,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u1 Z811 1),Z3999,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1482 32),(R u43 Z2181 43)⟩,⟨⟨(R u71 Z313 71),Z3257,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z976 u148 148),Z4087,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u32 Z1601 32),Z2385⟩,⟨⟨Z503,Z3489,Z503,Z503⟩,(R u71 Z1144 71),Z1812,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3901,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1978 7),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z866 u2 2),Z4020,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1506,Z2268⟩,⟨⟨(R u1 Z379 1),(R Z3316 u96 96),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1003,Z4121,Z1003,Z1003⟩,(R u65 Z1673 65),Z2411⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3553,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u32 Z1181 32),Z1846,(R u51 Z2606 51)⟩,⟨⟨Z686,Z3939,Z686,Z686⟩,(R u32 Z1381 32),Z2019,(R Z2778 u53 53)⟩⟩,⟨⟨⟨Z190,Z3095,Z190,Z190⟩,⟨Z895,Z4041,Z895,Z895⟩,(R u32 Z1537 32),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z434,Z3359,Z434,Z434⟩,⟨(R u6 Z1063 6),Z4152,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1720,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z574,Z3670,Z574,Z574⟩,(R u57 Z1234 57),(R u117 Z1890 117),(R u51 Z2654 51)⟩,⟨⟨(R u71 Z723 71),Z3957,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1405,Z2054,Z2797⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3211,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z929,Z4063,Z929,Z929⟩,Z1572,Z2339⟩,⟨⟨Z468,Z3417,Z468,Z468⟩,(R u70 Z1100 70),(R u43 Z1748 43),(R Z2484 u110 110)⟩,⟨⟨Z609,Z3810,Z609,Z609⟩,Z1306,(R u70 Z1935 70),Z2686⟩,⟨⟨Z769,Z3979,Z769,Z769⟩,(R Z1449 u157 157),Z2122,(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2897,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z4007,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3293,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z984,Z4104,Z984,Z984⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u43 Z2389 43)⟩,⟨⟨(R Z525 u107 107),Z3500,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u71 Z1152 71),(R (R Z1824 u44 44) u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3908,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u123 Z1355 123),(R u71 Z1993 71),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z872,Z4025,Z872,Z872⟩,Z1516,(R Z2273 u107 107)⟩,⟨⟨(R u1 Z386 1),Z3320,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1032,Z4136,Z1032,Z1032⟩,Z1695,Z2422⟩,⟨⟨Z560,Z3603,Z560,Z560⟩,Z1196,Z1850,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3943,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1386 32),Z2028,(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z900,Z4047,Z900,Z900⟩,(R u32 Z1541 32),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R Z443 u2 2),Z3376,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1073 6),Z4165,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z578,Z3692,Z578,Z578⟩,Z1270,Z1905,Z2658⟩,⟨⟨(R u71 Z730 71),Z3963,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,Z2062,(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z949 u115 115),Z4069,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1578,Z2343⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,Z1110,(R u51 (R u43 Z1754 43) 51),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z616,Z3817,Z616,Z616⟩,(R Z1316 u89 89),(R u70 Z1947 70),Z2690⟩,⟨⟨(R Z789 u96 96),Z3983,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2902,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z4011,Z849,Z849⟩,Z1491,Z2260⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3301,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z992,Z4110,Z992,Z992⟩,(R u1 Z1647 1),(R u43 Z2394 43)⟩,⟨⟨Z529,Z3519,Z529,Z529⟩,Z1158,Z1834,Z2586⟩,⟨⟨(R u6 Z653 6),Z3918,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u123 Z1368 123),(R u71 Z2000 71),Z2765⟩⟩,⟨⟨⟨Z141,(R u123 (R (R Z3050 u107 107) u115 115) 123),Z141,Z141⟩,⟨Z878,Z4031,Z878,Z878⟩,(R Z1528 u96 96),Z2281⟩,⟨⟨(R u65 Z405 65),Z3325,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u117 Z1039 117),Z4140,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1701,(R Z2431 u107 107)⟩,⟨⟨Z565,Z3632,Z565,Z565⟩,(R Z1214 u96 96),(R (R Z1876 u5 5) u53 53),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z3947,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,Z2038,(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u51 Z907 51),Z4052,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1546,Z2330⟩,⟨⟨Z451,Z3384,Z451,Z451⟩,(R Z1079 u150 150),Z1733,Z2469⟩,⟨⟨Z592,Z3745,Z592,Z592⟩,Z1275,(R u6 Z1915 6),Z2662⟩,⟨⟨(R u32 Z745 32),Z3971,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1422 u96 96),(R u57 Z2072 57),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u123 Z3242 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z953,Z4075,Z953,Z953⟩,(R Z1583 u96 96),Z2351⟩,⟨⟨(R u43 Z481 43),Z3445,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u7 Z1120 7),Z1773,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z625,Z3823,Z625,Z625⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1962 7),(R Z2694 u115 115)⟩,⟨⟨(R u1 Z795 1),Z3987,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1462,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2887,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3994,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z310 71),(R u123 Z3254 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z964,Z4082,Z964,Z964⟩,(R u32 Z1593 32),Z2382⟩,⟨⟨(R u43 Z493 43),Z3472,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u7 Z1130 7),Z1800,Z2553⟩,⟨⟨(R Z632 u69 69),Z3868,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1334,(R u7 Z1974 7),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2908,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z858,Z4016,Z858,Z858⟩,(R u32 Z1497 32),Z2265⟩,⟨⟨(R u1 Z373 1),(R Z3313 u96 96),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1000,Z4116,Z1000,Z1000⟩,(R u1 Z1656 1),(R u43 Z2401 43)⟩,⟨⟨Z539,Z3546,Z539,Z539⟩,(R u32 Z1174 32),Z1840,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3934,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1378,Z2011,Z2771⟩⟩,⟨⟨⟨Z187,(R u123 Z3086 123),Z187,Z187⟩,⟨Z889,Z4037,Z889,Z889⟩,Z1534,(R Z2298 u173 173)⟩,⟨⟨Z428,Z3353,Z428,Z428⟩,⟨(R Z1051 u69 69),Z4149,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1715 u2 2),Z2439⟩,⟨⟨Z570,Z3663,Z570,Z570⟩,(R u57 Z1229 57),Z1883,(R u51 Z2651 51)⟩,⟨⟨(R u71 Z717 71),Z3952,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,Z2048,Z2793⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3208 u110 110) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z919,Z4060,Z919,Z919⟩,Z1553,Z2335⟩,⟨⟨Z460,Z3412,Z460,Z460⟩,(R u70 Z1095 70),Z1744,Z2481⟩,⟨⟨(R Z604 u5 5),Z3753,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1924 6),Z2667⟩,⟨⟨(R u32 Z755 32),Z3976,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1428,(R u57 Z2081 57),(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2892,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z814 u145 145),Z4000,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u32 Z1483 32),(R u43 Z2183 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3261 u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z977 u148 148),Z4088,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2386⟩,⟨⟨Z506,Z3491,Z506,Z506⟩,(R u71 Z1146 71),(R (R Z1820 u44 44) u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3902,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1345 u59 59) u155 155),(R Z1979 u167 167),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z868 u2 2),Z4021,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1512,Z2269⟩,⟨⟨(R u1 Z382 1),Z3317,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1004,Z4122,Z1004,Z1004⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3560,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1186,Z1847,(R u51 Z2607 51)⟩,⟨⟨(R u7 Z688 7),Z3940,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1382 32),Z2022,(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3104 u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z896,Z4044,Z896,Z896⟩,(R u32 Z1538 32),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z437,Z3372,Z437,Z437⟩,⟨(R u6 Z1067 6),Z4162,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z575,Z3689,Z575,Z575⟩,(R u57 Z1235 57),(R u117 Z1892 117),(R u51 Z2655 51)⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1409,Z2059,Z2805⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3231,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z935,Z4065,Z935,Z935⟩,Z1573,Z2340⟩,⟨⟨Z469,Z3420,Z469,Z469⟩,(R u70 Z1102 70),(R u51 Z1749 51),(R Z2485 u110 110)⟩,⟨⟨Z610,Z3811,Z610,Z610⟩,Z1307,(R u70 Z1938 70),Z2687⟩,⟨⟨Z772,Z3980,Z772,Z772⟩,(R (R Z1450 u61 61) u157 157),Z2124,(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2898,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z4008,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1487,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3295,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z985,Z4105,Z985,Z985⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2390⟩,⟨⟨(R Z526 u107 107),Z3501,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u71 Z1153 71),(R (R Z1825 u44 44) u164 164),Z2579⟩,⟨⟨(R u6 Z648 6),Z3910,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u123 Z1357 123),(R u71 Z1994 71),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 (R u121 Z3026 121) 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,Z4028,Z873,Z873⟩,Z1517,(R Z2274 u107 107)⟩,⟨⟨(R Z391 u137 137),Z3321,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u117 Z1034 117),Z4137,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1696,Z2424⟩,⟨⟨Z562,Z3606,Z562,Z562⟩,Z1202,Z1851,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3944,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1387 32),Z2033,(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u51 Z902 51),Z4048,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u32 Z1543 32),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R Z446 u2 2),Z3378,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1074 6),Z4166,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2466⟩,⟨⟨Z579,Z3696,Z579,Z579⟩,Z1271,(R u6 Z1909 6),Z2659⟩,⟨⟨(R u71 Z732 71),Z3964,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1416,Z2063,(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z950 u115 115),Z4070,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1579,Z2345⟩,⟨⟨Z477,Z3427,Z477,Z477⟩,(R u7 Z1113 7),(R u43 Z1757 43),(R u57 Z2496 57)⟩,⟨⟨Z618,Z3818,Z618,Z618⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1950 70),Z2691⟩,⟨⟨(R Z790 u96 96),Z3984,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2903,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z850,Z4012,Z850,Z850⟩,(R u32 Z1492 32),Z2261⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3302,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z994,Z4111,Z994,Z994⟩,(R u1 Z1649 1),(R u43 Z2395 43)⟩,⟨⟨Z530,Z3521,Z530,Z530⟩,Z1163,Z1836,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3922,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1369 u89 89),(R u71 Z2002 71),Z2766⟩⟩,⟨⟨⟨Z161,Z3052,Z161,Z161⟩,⟨Z880,Z4032,Z880,Z880⟩,(R Z1529 u96 96),Z2283⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3327,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1041,Z4143,Z1041,Z1041⟩,Z1704,(R Z2433 u107 107)⟩,⟨⟨Z566,Z3633,Z566,Z566⟩,(R u57 Z1220 57),(R (R Z1878 u5 5) u53 53),Z2647⟩,⟨⟨(R u7 Z704 7),Z3948,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,Z2039,(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3199,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z909,Z4054,Z909,Z909⟩,Z1547,Z2331⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,(R u70 Z1086 70),Z1736,Z2470⟩,⟨⟨Z596,Z3746,Z596,Z596⟩,Z1277,(R u6 Z1918 6),Z2663⟩,⟨⟨Z746,Z3972,Z746,Z746⟩,(R Z1423 u96 96),(R u57 Z2074 57),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u123 Z3243 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z954,Z4076,Z954,Z954⟩,(R Z1584 u96 96),Z2352⟩,⟨⟨(R u43 Z484 43),Z3446,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u7 Z1124 7),(R (R Z1796 u107 107) u115 115),Z2541⟩,⟨⟨(R Z627 u69 69),Z3824,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),(R u7 Z1965 7),(R Z2695 u115 115)⟩,⟨⟨(R u1 Z798 1),Z3988,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,Z2158,(R (R Z2881 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2888,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z808 1),Z3997,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 Z311 71),(R u123 Z3255 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z973 u148 148),Z4083,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u32 Z1598 32),(R u43 Z2383 43)⟩,⟨⟨Z495,Z3475,Z495,Z495⟩,(R u71 Z1139 71),Z1803,Z2554⟩,⟨⟨Z633,Z3897,Z633,Z633⟩,Z1336,(R u7 Z1976 7),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2909,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z860,Z4017,Z860,Z860⟩,Z1499,Z2266⟩,⟨⟨(R u1 Z376 1),(R Z3314 u96 96),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1001,Z4119,Z1001,Z1001⟩,(R Z1661 u161 161),Z2406⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3547,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1176,Z1841,(R u51 Z2600 51)⟩,⟨⟨(R u70 Z676 70),Z3936,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1379,Z2016,(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z188,(R u123 Z3087 123),Z188,Z188⟩,⟨Z892,Z4039,Z892,Z892⟩,(R u32 Z1535 32),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z431,Z3355,Z431,Z431⟩,⟨Z1057,Z4150,Z1057,Z1057⟩,(R Z1716 u2 2),Z2444⟩,⟨⟨Z572,Z3665,Z572,Z572⟩,(R u57 Z1231 57),(R u117 Z1884 117),(R u51 Z2652 51)⟩,⟨⟨(R u71 Z720 71),Z3955,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1403,Z2049,Z2794⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z925,Z4061,Z925,Z925⟩,Z1560,Z2336⟩,⟨⟨Z463,Z3413,Z463,Z463⟩,(R u70 Z1097 70),Z1745,(R Z2482 u110 110)⟩,⟨⟨(R Z605 u5 5),Z3756,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1925 6),Z2684⟩,⟨⟨(R u32 Z758 32),Z3977,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1429,(R u57 Z2083 57),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2893,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z4001,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1484 32),(R u43 Z2185 43)⟩,⟨⟨Z315,Z3291,Z315,Z315⟩,⟨Z980,Z4089,Z980,Z980⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R u43 Z2387 43)⟩,⟨⟨Z512,Z3495,Z512,Z512⟩,(R u71 Z1148 71),(R (R Z1821 u44 44) u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3904,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1988 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z870 u2 2),Z4023,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1513,(R Z2270 u107 107)⟩,⟨⟨(R u1 Z383 1),Z3318,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4132,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R (R Z1687 u105 105) u113 113),Z2416⟩,⟨⟨Z554,Z3598,Z554,Z554⟩,Z1190,Z1848,(R u51 Z2610 51)⟩,⟨⟨(R u7 Z691 7),Z3941,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,Z2023,(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3158,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z897,Z4045,Z897,Z897⟩,(R u32 Z1539 32),Z2317⟩,⟨⟨Z440,Z3373,Z440,Z440⟩,⟨(R u6 Z1069 6),Z4163,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z576,Z3690,Z576,Z576⟩,Z1237,(R u117 Z1895 117),(R u51 Z2656 51)⟩,⟨⟨(R u71 Z727 71),Z3961,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1410,Z2060,Z2806⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z947 u115 115),Z4066,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1575,Z2341⟩,⟨⟨Z471,Z3422,Z471,Z471⟩,(R u70 Z1103 70),(R u43 Z1751 43),Z2486⟩,⟨⟨Z612,Z3813,Z612,Z612⟩,Z1309,(R u70 Z1941 70),Z2688⟩,⟨⟨Z778,Z3981,Z778,Z778⟩,(R (R Z1451 u61 61) u157 157),Z2126,(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2899,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z4009,Z845,Z845⟩,Z1488,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3296,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z986,Z4106,Z986,Z986⟩,Z1640,Z2392⟩,⟨⟨Z527,Z3505,Z527,Z527⟩,(R u71 Z1155 71),Z1828,Z2580⟩,⟨⟨(R u6 Z650 6),Z3912,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u123 Z1358 123),(R u71 Z1997 71),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 (R u121 Z3029 121) 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z875,Z4029,Z875,Z875⟩,Z1525,Z2276⟩,⟨⟨(R u65 Z396 65),Z3323,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1035,Z4138,Z1035,Z1035⟩,Z1698,(R Z2429 u107 107)⟩,⟨⟨Z563,Z3611,Z563,Z563⟩,(R Z1210 u96 96),Z1852,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3945,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1388 32),Z2034,(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z903,Z4049,Z903,Z903⟩,(R u32 Z1544 32),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z448,Z3380,Z448,Z448⟩,⟨(R u6 Z1076 6),Z4167,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,Z2467⟩,⟨⟨Z580,Z3742,Z580,Z580⟩,Z1272,(R u6 Z1912 6),Z2660⟩,⟨⟨Z735,Z3965,Z735,Z735⟩,Z1417,(R u57 (R u43 Z2067 43) 57),Z2814⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z951,Z4073,Z951,Z951⟩,(R Z1581 u96 96),Z2346⟩,⟨⟨(R u43 Z478 43),Z3441,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u7 Z1116 7),(R u51 (R u43 Z1760 43) 51),(R u57 Z2497 57)⟩,⟨⟨Z619,Z3820,Z619,Z619⟩,(R (R Z1318 u89 89) u122 122),(R Z1952 u110 110),Z2692⟩,⟨⟨(R Z791 u96 96),Z3985,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1456,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2869⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z852,Z4013,Z852,Z852⟩,(R u32 Z1493 32),Z2262⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3304,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z995,Z4112,Z995,Z995⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨Z532,Z3522,Z532,Z532⟩,(R u32 Z1168 32),Z1837,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3924,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,(R u71 Z2003 71),Z2767⟩⟩,⟨⟨⟨(R Z162 u2 2),(R u123 Z3083 123),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z882,Z4033,Z882,Z882⟩,(R Z1530 u96 96),Z2285⟩,⟨⟨Z421,Z3328,Z421,Z421⟩,⟨(R u117 Z1043 117),Z4144,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1705,(R Z2434 u107 107)⟩,⟨⟨Z567,Z3635,Z567,Z567⟩,(R u57 Z1223 57),Z1879,(R u51 Z2648 51)⟩,⟨⟨(R u7 Z706 7),Z3949,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1392 32),Z2042,Z2790⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u51 Z911 51),Z4055,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1549,Z2332⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,(R u70 Z1089 70),Z1741,Z2471⟩,⟨⟨Z599,Z3749,Z599,Z599⟩,Z1286,(R u6 Z1920 6),Z2664⟩,⟨⟨(R u32 Z749 32),Z3973,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1424 u96 96),(R u57 (R u43 Z2076 43) 57),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u123 Z3244 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z957,Z4078,Z957,Z957⟩,(R Z1585 u96 96),Z2353⟩,⟨⟨Z486,Z3469,Z486,Z486⟩,(R u7 Z1126 7),(R (R Z1797 u107 107) u115 115),Z2547⟩,⟨⟨(R Z628 u69 69),Z3825,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1322,(R u7 Z1967 7),(R Z2696 u115 115)⟩,⟨⟨(R u1 Z800 1),Z3991,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R Z2883 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2890,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z809 1),Z3998,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1481,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u71 Z312 71),(R u123 Z3256 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z975 u148 148),Z4086,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u32 Z1599 32),Z2384⟩,⟨⟨Z501,Z3488,Z501,Z501⟩,(R u71 Z1142 71),Z1806,Z2560⟩,⟨⟨(R u6 Z635 6),Z3898,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1339,(R u7 Z1977 7),(R u117 Z2736 117)⟩⟩,⟨⟨⟨Z88,Z2910,Z88,Z88⟩,⟨Z863,Z4018,Z863,Z863⟩,Z1500,Z2267⟩,⟨⟨(R u1 Z377 1),(R Z3315 u96 96),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1002,Z4120,Z1002,Z1002⟩,(R u65 Z1670 65),Z2410⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3550,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u32 Z1178 32),Z1842,(R u51 Z2604 51)⟩,⟨⟨(R Z682 u110 110),Z3938,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u32 Z1380 32),Z2017,(R Z2777 u53 53)⟩⟩,⟨⟨⟨Z189,(R u123 Z3088 123),Z189,Z189⟩,⟨Z894,Z4040,Z894,Z894⟩,(R u32 Z1536 32),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z433,Z3357,Z433,Z433⟩,⟨(R u6 Z1060 6),Z4151,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1718 u2 2),Z2450⟩,⟨⟨Z573,Z3666,Z573,Z573⟩,(R u57 Z1232 57),(R u117 Z1886 117),(R u51 Z2653 51)⟩,⟨⟨(R u71 Z721 71),Z3956,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1404,Z2051,Z2796⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3210 u110 110) u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z926,Z4062,Z926,Z926⟩,Z1571,Z2337⟩,⟨⟨Z466,Z3415,Z466,Z466⟩,(R u70 Z1099 70),Z1746,(R Z2483 u110 110)⟩,⟨⟨Z607,Z3757,Z607,Z607⟩,(R (R Z1295 u58 58) u154 154),(R Z1926 u166 166),Z2685⟩,⟨⟨Z761,Z3978,Z761,Z761⟩,Z1434,Z2117,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2896,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z4002,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1485 32),(R u43 Z2188 43)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3292,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z981,Z4102,Z981,Z981⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R u43 Z2388 43)⟩,⟨⟨(R Z522 u107 107),Z3498,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u71 Z1150 71),(R (R Z1823 u44 44) u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3906,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1991 71),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z871 u2 2),Z4024,(R Z871 u2 2),(R Z871 u2 2)⟩,Z1514,(R Z2272 u107 107)⟩,⟨⟨(R u1 Z385 1),Z3319,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4133,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1693,Z2418⟩,⟨⟨Z558,Z3602,Z558,Z558⟩,Z1193,Z1849,(R u51 Z2613 51)⟩,⟨⟨(R u7 Z694 7),Z3942,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1385,Z2025,(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3178,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z898,Z4046,Z898,Z898⟩,(R u32 Z1540 32),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R Z442 u2 2),Z3375,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1071 6),Z4164,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z577,Z3691,Z577,Z577⟩,Z1269,(R Z1900 u69 69),(R u51 Z2657 51)⟩,⟨⟨(R u71 Z729 71),Z3962,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1411,Z2061,(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z948 u115 115),Z4068,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1576,Z2342⟩,⟨⟨Z472,Z3424,Z472,Z472⟩,Z1105,(R u51 Z1752 51),(R Z2487 u110 110)⟩,⟨⟨Z613,Z3816,Z613,Z613⟩,Z1312,(R u70 Z1944 70),Z2689⟩,⟨⟨(R Z786 u96 96),Z3982,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1452 u61 61) u157 157),Z2135,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2900,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z4010,Z847,Z847⟩,Z1490,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3298,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z990,Z4109,Z990,Z990⟩,(R u1 Z1644 1),(R u43 Z2393 43)⟩,⟨⟨Z528,Z3517,Z528,Z528⟩,(R u71 Z1156 71),Z1833,Z2583⟩,⟨⟨(R u6 Z651 6),Z3916,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1365,(R u71 Z1999 71),Z2764⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u123 (R u121 Z3038 121) 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z876,Z4030,Z876,Z876⟩,Z1526,Z2280⟩,⟨⟨(R u65 Z399 65),Z3324,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u117 Z1037 117),Z4139,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1699,(R Z2430 u107 107)⟩,⟨⟨Z564,Z3613,Z564,Z564⟩,(R Z1213 u96 96),(R (R Z1875 u5 5) u53 53),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z3946,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,Z2035,(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨(R u51 Z905 51),Z4051,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1545,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z450,Z3382,Z450,Z450⟩,(R u6 Z1077 6),Z1731,Z2468⟩,⟨⟨Z590,Z3743,Z590,Z590⟩,Z1274,(R u6 Z1914 6),Z2661⟩,⟨⟨Z739,Z3966,Z739,Z739⟩,Z1421,(R u57 Z2070 57),Z2815⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z952,Z4074,Z952,Z952⟩,(R Z1582 u96 96),Z2348⟩,⟨⟨Z480,Z3443,Z480,Z480⟩,(R u7 Z1118 7),(R u51 (R u43 Z1763 43) 51),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z622,Z3821,Z622,Z622⟩,(R (R Z1319 u89 89) u122 122),Z1958,Z2693⟩,⟨⟨Z792,Z3986,Z792,Z792⟩,Z1457,(R (R Z2142 u58 58) u170 170),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2906,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z854,Z4014,Z854,Z854⟩,(R u32 Z1494 32),Z2263⟩,⟨⟨Z368,Z3307,Z368,Z368⟩,⟨Z998,Z4114,Z998,Z998⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨Z535,Z3524,Z535,Z535⟩,Z1170,Z1838,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3926,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1376 32),(R u71 Z2004 71),Z2768⟩⟩,⟨⟨⟨(R Z163 u2 2),(R u123 Z3084 123),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z884,Z4034,Z884,Z884⟩,(R Z1531 u96 96),Z2289⟩,⟨⟨Z424,Z3351,Z424,Z424⟩,⟨(R u117 Z1045 117),Z4145,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1707,Z2435⟩,⟨⟨Z568,Z3641,Z568,Z568⟩,(R u57 Z1225 57),Z1880,(R u51 Z2649 51)⟩,⟨⟨(R Z709 u143 143),Z3950,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u32 Z1393 32),Z2043,Z2791⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3206 u122 122) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u51 Z913 51),Z4056,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1550,Z2333⟩,⟨⟨Z457,Z3388,Z457,Z457⟩,(R u70 Z1091 70),Z1742,Z2478⟩,⟨⟨(R Z601 u5 5),Z3750,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1921 6),Z2665⟩,⟨⟨(R u32 Z751 32),Z3974,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1426 u96 96),(R u57 (R u43 Z2078 43) 57),(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3245,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z958,Z4079,Z958,Z958⟩,(R u32 Z1589 32),Z2354⟩,⟨⟨(R u43 Z487 43),Z3470,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u7 Z1127 7),(R (R Z1798 u107 107) u115 115),Z2548⟩,⟨⟨(R Z630 u69 69),Z3854,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1328,(R u7 Z1968 7),(R Z2697 u115 115)⟩,⟨⟨(R u1 Z802 1),Z3992,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2165 u105 105) u110 110),(R (R Z2884 u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466176 ok2466176)
