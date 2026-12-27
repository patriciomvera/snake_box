import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3391829) (lf 548899) (lf 548899)) (lf 128105521160359) (lf 8560226109437932765320) (lf 9150666052578913616040)) (node (node (lf 1695903) (lf 11275378728) (lf 1695903) (lf 1695903)) (lf 16174686377) (lf 8855446076609906966672) (lf 132507192058031)) (node (node (lf 10330428900450345598984) (lf 12482723857) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723570860085) (lf 14967070875) (lf 8389369917)) (node (node (lf 10805813401) (lf 136351925076026) (lf 10805813401) (lf 10805813401)) (lf 1614019) (lf 123710025179297) (lf 3162383))) (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 6241755205) (lf 68727060930661)) (node (node (lf 10403094675) (lf 15704342533) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 186922681532436) (lf 1974385)) (node (node (lf 1270046982769180699) (lf 15704342545) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 16980091061) (lf 139103053766813) (lf 140754603065566)) (node (node (lf 55528894308389) (lf 136353669906516) (lf 55528894308389) (lf 55528894308389)) (lf 125907840344261) (lf 130307766132933) (lf 3522841))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686309) (lf 6375989319) (lf 139104127639757)) (node (node (lf 117110136283283) (lf 12080701492) (lf 117110136283283) (lf 117110136283283)) (lf 16711622837) (lf 122609976533143) (lf 132506789224625)) (node (node (lf 6241624093) (lf 128653061865496) (lf 6241624093) (lf 6241624093)) (lf 17114325167) (lf 69825364418639) (lf 141304224751841)) (node (node (lf 8412526037914533249156) (lf 16913219708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 98531217821735768159698950) (lf 128108608413863) (lf 3309867))) (node (node (node (lf 1679493) (lf 3342715) (lf 1679493) (lf 1679493)) (lf 11745452199) (lf 62128917192783) (lf 62129856929895)) (node (node (lf 118207768879251) (lf 15704342535) (lf 118207768879251) (lf 118207768879251)) (lf 136901614182553) (lf 136903762026649) (lf 136904835801273)) (node (node (lf 6375858207) (lf 125356405981236) (lf 6375858207) (lf 6375858207)) (lf 17248542881) (lf 140202699579551) (lf 3350935)) (node (node (lf 11745419427) (lf 131956831289446) (lf 11745419427) (lf 11745419427)) (lf 1477224663142154308) (lf 128108608430249) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 120410416455883) (lf 131407411765419)) (node (node (lf 139273) (lf 12483338298) (lf 139273) (lf 139273)) (lf 33538661720085) (lf 1745091) (lf 131407411994831)) (node (node (lf 119307280507029) (lf 14227767313) (lf 119307280507029) (lf 119307280507029)) (lf 11658900734477227884572) (lf 53332555767885) (lf 139104127525053)) (node (node (lf 2617548835) (lf 14631370824) (lf 2617548835) (lf 2617548835)) (lf 1613893) (lf 9445746397716005191888) (lf 3293455))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (lf 1053944579064430763) (lf 13758980293) (lf 68727060930605)) (node (node (lf 1220629) (lf 16643981317) (lf 1220629) (lf 1220629)) (lf 12752191638) (lf 14832803989) (lf 1657386792662171696)) (node (node (lf 102815008776339) (lf 16643981329) (lf 102815008776339) (lf 102815008776339)) (lf 139100905971869) (lf 139103322218701) (lf 140203706269886)) (node (node (lf 95119098552483) (lf 125358687682646) (lf 95119098552483) (lf 95119098552483)) (lf 8412670170696942895236) (lf 129757943210180) (lf 3277089))) (node (node (node (lf 7379454313395251101828) (lf 3457393) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218149) (lf 14027448519) (lf 132507057823917)) (node (node (lf 117110136348821) (lf 13422878792) (lf 117110136348821) (lf 117110136348821)) (lf 12416524441) (lf 119311441764505) (lf 9445818464107209818288)) (node (node (lf 14832345243) (lf 139648178307096) (lf 14832345243) (lf 14832345243)) (lf 17114325179) (lf 140202833862875) (lf 17249050849)) (node (node (lf 25841275035683) (lf 128657893703776) (lf 25841275035683) (lf 25841275035683)) (lf 118211393167559) (lf 127558852591782) (lf 3391797))) (node (node (node (lf 918828892453732484) (lf 3473789) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 101553310987325458780586000) (lf 62129856897071)) (node (node (lf 10671546515) (lf 16643981319) (lf 10671546515) (lf 10671546515)) (lf 105016045559979) (lf 136903761928345) (lf 136904768684216)) (node (node (lf 10671579287) (lf 136351522422836) (lf 10671579287) (lf 10671579287)) (lf 17248526497) (lf 9371954918371161129118) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 136355146301546) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 119310502125765) (lf 136904835899593) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 129206509461699) (lf 129758144315562)) (node (node (lf 1187977) (lf 14362386518) (lf 1187977) (lf 1187977)) (lf 11363464596172608667668) (lf 1761427) (lf 140203773452495)) (node (node (lf 119309428007061) (lf 1785873) (lf 119309428007061) (lf 119309428007061)) (lf 16980091067) (lf 68725718556749) (lf 139104060407996)) (node (node (lf 11476983971) (lf 138551887888456) (lf 11476983971) (lf 11476983971)) (lf 46734412161093) (lf 9445746397715736690848) (lf 3195157))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (lf 7315267629) (lf 14832771277) (lf 110016824868412175078228012)) (node (node (lf 46732801122323) (lf 17046683653) (lf 46732801122323) (lf 46732801122323)) (lf 1515577) (lf 188022797295686) (lf 132507192107241)) (node (node (lf 837756402579759250) (lf 17046683665) (lf 837756402579759250) (lf 837756402579759250)) (lf 11732696719070832476190) (lf 8265136760400524181660) (lf 17249067261)) (node (node (lf 125905692565667) (lf 138552827412566) (lf 125905692565667) (lf 125905692565667)) (lf 47833655337027) (lf 1062977070777794724) (lf 3227941))) (node (node (node (lf 630813) (lf 3408249) (lf 630813) (lf 630813)) (lf 3288719399) (lf 14966972619) (lf 139104127590573)) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (lf 12416622745) (lf 136903762043081) (lf 3080313)) (node (node (lf 12684861589) (lf 128654135607336) (lf 12684861589) (lf 12684861589)) (lf 17114325151) (lf 123710025162911) (lf 17248952545)) (node (node (lf 10846892702916925472774) (lf 139653010145376) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 127008023044291) (lf 136904835916005) (lf 3277117))) (node (node (node (lf 9961593105864873607174) (lf 3441023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672361) (lf 123709085573321) (lf 69826438291503)) (node (node (lf 1253401) (lf 17046683655) (lf 1253401) (lf 1253401)) (lf 104466222637226) (lf 9150562459341049888920) (lf 1024107)) (node (node (lf 14966579351) (lf 116560715481146) (lf 14966579351) (lf 14966579351)) (lf 1153025970829459616) (lf 53332690051153) (lf 3211529)) (node (node (lf 10920724719606218145828) (lf 138554572243056) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 114912455614601) (lf 136905372803241) (lf 3408201)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 1053955576194228418) (lf 68727060930667)) (node (node (lf 1204243) (lf 15301640197) (lf 1204243) (lf 1204243)) (lf 103366442524836) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 7969822190145161576584) (lf 15301640209) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100906021037) (lf 139103322218715) (lf 141304358887647)) (node (node (lf 55528088969251) (lf 125358553464916) (lf 55528088969251) (lf 55528088969251)) (lf 97926681079912863791333380) (lf 195720318328900) (lf 3375385))) (node (node (node (lf 1630343) (lf 3178861) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 15906611405) (lf 132507057873069)) (node (node (lf 46732801187861) (lf 10200743943) (lf 46732801187861) (lf 46732801187861)) (lf 66524279021593) (lf 14564384967) (lf 141303419363561)) (node (node (lf 4093911069) (lf 102264782405656) (lf 4093911069) (lf 4093911069)) (lf 17114325179) (lf 69825498701911) (lf 141304358904033)) (node (node (lf 125906229469349) (lf 15436824678) (lf 125906229469349) (lf 125906229469349)) (lf 56630687883331) (lf 196819494158374) (lf 3408169))) (node (node (node (lf 1417361) (lf 3506553) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 10256524826167014998022) (lf 15301640199) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 136901614280857) (lf 136904298930389) (lf 25233924152)) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (lf 17248542909) (lf 140202699612375) (lf 3195139)) (node (node (lf 127004935774371) (lf 136354743648356) (lf 127004935774371) (lf 127004935774371)) (lf 8486466157489704943750) (lf 132506789404873) (lf 3350935))) (node (node (node (lf 1302663) (lf 1187845) (lf 1302663) (lf 1302663)) (lf 16174686383) (lf 132505178579145) (lf 132507192090831)) (node (node (lf 18143619768329) (lf 11274616849) (lf 18143619768329) (lf 18143619768329)) (lf 104466155389082) (lf 14832853195) (lf 876603)) (node (node (lf 53328528777241) (lf 125356808634426) (lf 53328528777241) (lf 53328528777241)) (lf 1597507) (lf 1585320401457250336) (lf 3244301)) (node (node (lf 10920724719606218129416) (lf 139654889193596) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 128106595131529) (lf 9150666052579048063144) (lf 3539273))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289445) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 1695919) (lf 12080021509) (lf 1695919) (lf 1695919)) (lf 8855234388183685070992) (lf 8855446076609906933904) (lf 140203907735759)) (node (node (lf 10330428900450345582600) (lf 12483436602) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723570810925) (lf 14698504347) (lf 1711436585126035516)) (node (node (lf 15100813469) (lf 138550948364346) (lf 15100813469) (lf 15100813469)) (lf 13624729795) (lf 123710025113761) (lf 3211535))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 7315497029) (lf 62129722662989)) (node (node (lf 1220755) (lf 15704563818) (lf 1220755) (lf 1220755)) (lf 12819308711) (lf 1531274456545656852) (lf 62129856946257)) (node (node (lf 102815008792731) (lf 15704662122) (lf 102815008792731) (lf 102815008792731)) (lf 16980091053) (lf 123709890928845) (lf 140754603065534)) (node (node (lf 55528894341157) (lf 138552693194836) (lf 55528894341157) (lf 55528894341157)) (lf 125908377215173) (lf 130307766132901) (lf 3162395))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 7449731143) (lf 139104127639725)) (node (node (lf 99516339658901) (lf 12482723847) (lf 99516339658901) (lf 99516339658901)) (lf 1515689) (lf 999917878962077846) (lf 9445818464107210014928)) (node (node (lf 10805813403) (lf 131951596797976) (lf 10805813403) (lf 10805813403)) (lf 17114325151) (lf 69825364418591) (lf 17249050873)) (node (node (lf 8412526040113556504708) (lf 17047437438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 113812943986883) (lf 131407143297191) (lf 3178801))) (node (node (node (lf 1417373) (lf 3391869) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 62127843418185) (lf 69826572574827)) (node (node (lf 10671562903) (lf 15704580202) (lf 10671562903) (lf 10671562903)) (lf 1531963) (lf 136904298930377) (lf 140754200363224)) (node (node (lf 10805829787) (lf 126455917625396) (lf 10805829787) (lf 10805829787)) (lf 12685090993) (lf 9371954918371161194702) (lf 3416479)) (node (node (lf 127005338427555) (lf 138553901154406) (lf 127005338427555) (lf 127005338427555)) (lf 1477220814650114056) (lf 136905372803301) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 129206509478091) (lf 130857723322570)) (node (node (lf 270353) (lf 13422862408) (lf 270353) (lf 270353)) (lf 1387141674337476644) (lf 1745043) (lf 131407411994799)) (node (node (lf 101715631349911) (lf 14228267092) (lf 101715631349911) (lf 101715631349911)) (lf 12685107381) (lf 68725987057749) (lf 140754468831452)) (node (node (lf 1306066984232058915) (lf 123158724870216) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 46734143692867) (lf 8302034753247350751392) (lf 3326223))) (node (node (node (lf 73735) (lf 3506533) (lf 73735) (lf 73735)) (lf 1417261) (lf 14832738507) (lf 68726792429645)) (node (node (lf 29138736029715) (lf 16644087928) (lf 29138736029715) (lf 29138736029715)) (lf 12349390998) (lf 990910679573102740) (lf 13577312605488510795824)) (node (node (lf 120407194820755) (lf 16644186232) (lf 120407194820755) (lf 120407194820755)) (lf 9298010295745849426076) (lf 139103322218653) (lf 141304359002361)) (node (node (lf 99517145063587) (lf 126458199326806) (lf 99517145063587) (lf 99517145063587)) (lf 8412670172895966150788) (lf 129757943210148) (lf 3359011))) (node (node (node (lf 237585) (lf 3482023) (lf 237585) (lf 237585)) (lf 15906349229) (lf 14966989007) (lf 139104396091597)) (node (node (lf 6641530511650192507012) (lf 14227767303) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711622825) (lf 123709622509769) (lf 9445818464106941382832)) (node (node (lf 10805813397) (lf 98967321215016) (lf 10805813397) (lf 10805813397)) (lf 140200551866543) (lf 123710025195679) (lf 141303956250849)) (node (node (lf 56627600613411) (lf 131956428636256) (lf 56627600613411) (lf 56627600613411)) (lf 127007486189767) (lf 1071984270166769830) (lf 3506485))) (node (node (node (lf 253969) (lf 3506557) (lf 253969) (lf 253969)) (lf 16040583343) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 14429642899) (lf 16644104312) (lf 14429642899) (lf 14429642899)) (lf 105016045559963) (lf 9150593986187843240136) (lf 1153058409375531192)) (node (node (lf 12819095707) (lf 138550545711156) (lf 12819095707) (lf 12819095707)) (lf 17248428193) (lf 9371954918370892693662) (lf 3547567)) (node (node (lf 1384489) (lf 138554169589866) (lf 1384489) (lf 1384489)) (lf 128106595147973) (lf 136904835899561) (lf 3260743)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (lf 10994736881380318609451) (lf 129207314800843) (lf 130857655943338)) (node (node (lf 1319057) (lf 1785861) (lf 1319057) (lf 1319057)) (lf 103916265447589) (lf 1794243) (lf 140203773452463)) (node (node (lf 6789122479188201341064) (lf 1786001) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399665325) (lf 12839492374438441746460) (lf 1153060608667254972)) (node (node (lf 93469629776035) (lf 139651399532616) (lf 93469629776035) (lf 93469629776035)) (lf 55531042054213) (lf 9445746396616225063072) (lf 3277077))) (node (node (node (lf 1122439) (lf 3424615) (lf 1122439) (lf 1122439)) (lf 4094009381) (lf 15906513101) (lf 132507057873125)) (node (node (lf 29139004497941) (lf 17046741118) (lf 29139004497941) (lf 29139004497941)) (lf 31339638497305) (lf 188022797295638) (lf 141303419363565)) (node (node (lf 981871590655615122) (lf 17046839422) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564859) (lf 9298167940976408625308) (lf 141304358969585)) (node (node (lf 125906229436579) (lf 139652339056726) (lf 125906229436579) (lf 125906229436579)) (lf 47834058006599) (lf 1892455) (lf 3162407))) (node (node (node (lf 630829) (lf 3424633) (lf 630829) (lf 630829)) (lf 4228259887) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 47830433718291) (lf 1785863) (lf 47830433718291) (lf 47830433718291)) (lf 16711622837) (lf 119311441666201) (lf 25233924152)) (node (node (lf 14832345237) (lf 136350717116456) (lf 14832345237) (lf 14832345237)) (lf 12819341497) (lf 140202833862863) (lf 9482770506747171700960)) (node (node (lf 10847144907794593103878) (lf 126459138850916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 127008023109831) (lf 128108608659657) (lf 3309885))) (node (node (node (lf 1302673) (lf 3473791) (lf 1302673) (lf 1302673)) (lf 11215841098488869093392) (lf 132505178595529) (lf 110621361574202983892762670)) (node (node (lf 18143619768341) (lf 17046757502) (lf 18143619768341) (lf 18143619768341)) (lf 104466222637210) (lf 9150593986187708924056) (lf 1024059)) (node (node (lf 14966841503) (lf 117660227125306) (lf 14966841503) (lf 14966841503)) (lf 1153025970829394080) (lf 53332555735073) (lf 3227913)) (node (node (lf 10920688686960707141640) (lf 139654083887216) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 119311039013061) (lf 132506789159081) (lf 3424585)))) (node (node (node (node (lf 73733) (lf 3408225) (lf 73733) (lf 73733)) (lf 129205167038635) (lf 1679437) (lf 62129722712141)) (node (node (lf 1543675923) (lf 15301910628) (lf 1543675923) (lf 1543675923)) (lf 103366442524820) (lf 51132995510293) (lf 9372026984762365821102)) (node (node (lf 7969822190145161560200) (lf 15302008932) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100906021021) (lf 123709890977949) (lf 141304358887615)) (node (node (lf 55528894275619) (lf 126458065109076) (lf 55528894275619) (lf 55528894275619)) (lf 112713432342723) (lf 195720318328868) (lf 3424537))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 40134926082057) (lf 40134926082057)) (lf 11611234469) (lf 8707854109071898132676) (lf 139104127639781)) (node (node (lf 83418980840616371454885892) (lf 10201653272) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1515701) (lf 14564384919) (lf 132507192074417)) (node (node (lf 6241394717) (lf 14630977560) (lf 6241394717) (lf 6241394717)) (lf 1564847) (lf 53332690001951) (lf 17249067249)) (node (node (lf 125906229502117) (lf 15705260138) (lf 125906229502117) (lf 125906229502117)) (lf 56630687948871) (lf 1612349146650951718) (lf 3424553))) (node (node (node (lf 1679505) (lf 3539321) (lf 1679505) (lf 1679505)) (lf 11879702699) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 10256777031044682629126) (lf 15301927012) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12416524441) (lf 123709622493337) (lf 141303956185305)) (node (node (lf 4228128799) (lf 116560312827956) (lf 4228128799) (lf 4228128799)) (lf 12819308721) (lf 140202699612367) (lf 3219847)) (node (node (lf 11745435815) (lf 138553766936676) (lf 11745435815) (lf 11745435815)) (lf 1646665) (lf 132506789404841) (lf 3547567))) (node (node (node (lf 1433735) (lf 1089553) (lf 1433735) (lf 1433735)) (lf 11879686313) (lf 132506252353741) (lf 132507192090799)) (node (node (lf 18143619751945) (lf 11275477032) (lf 18143619751945) (lf 18143619751945)) (lf 1548349) (lf 14832853147) (lf 1702429936700964922)) (node (node (lf 10625473221738958618640) (lf 126456320278586) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4765294659) (lf 1585320401323032608) (lf 3260685)) (node (lf 97318121824421) (lf 128107668971721) (lf 8855486620552901755048) (lf 3178833))))) (node (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (lf 128105521160357) (lf 8560262142083443769480) (lf 131407546245323)) (node (node (lf 927837191354318982) (lf 12080685108) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 1761493) (lf 140203907735727)) (node (node (lf 88520954929301) (lf 13422362641) (lf 88520954929301) (lf 88520954929301)) (lf 68723570810909) (lf 999920078253801626) (lf 141304224653533)) (node (node (lf 15100813465) (lf 139650460008506) (lf 15100813465) (lf 15100813465)) (lf 1630403) (lf 123709890961617) (lf 3244303))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 7315628109) (lf 62129722662957)) (node (node (lf 10403111059) (lf 16107044869) (lf 10403111059) (lf 10403111059)) (lf 12819161239) (lf 14832836821) (lf 62129722499121)) (node (node (lf 102814874558611) (lf 16107044881) (lf 102814874558611) (lf 102814874558611)) (lf 16980091037) (lf 139103322218709) (lf 140754602934462)) (node (node (lf 88253503491431971867082756) (lf 139652204838996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125908377247941) (lf 128108474179749) (lf 3211553))) (node (node (node (lf 6198790635083801870468) (lf 3408241) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906250925) (lf 7449862223) (lf 139104396091621)) (node (node (lf 117108525703317) (lf 12483354682) (lf 117108525703317) (lf 117108525703317)) (lf 1515673) (lf 123709622509781) (lf 9445818464107210014896)) (node (node (lf 10537361557) (lf 136349643374616) (lf 10537361557) (lf 10537361557)) (lf 12819325103) (lf 123710025195735) (lf 141304224686305)) (node (node (lf 8412526040113757855876) (lf 125359358771296) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 118210990497987) (lf 130857454854342) (lf 3211569))) (node (node (node (lf 1679517) (lf 3416479) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 62128917192781) (lf 69826572574823)) (node (node (lf 118208171548823) (lf 16107044871) (lf 118208171548823) (lf 118208171548823)) (lf 4094124075) (lf 123709622395033) (lf 140754200363192)) (node (node (lf 10805829783) (lf 128654940913716) (lf 10805829783) (lf 10805829783)) (lf 17248526521) (lf 8265145767599913156766) (lf 3449251)) (node (node (lf 15503515811) (lf 139653412798566) (lf 15503515811) (lf 15503515811)) (lf 1477224663142154248) (lf 132506789388489) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 129206375243971) (lf 130857723322538)) (node (node (lf 401425) (lf 14227767301) (lf 401425) (lf 401425)) (lf 1387141674337476628) (lf 1794263) (lf 140203773485263)) (node (node (lf 119307817394327) (lf 14362001425) (lf 119307817394327) (lf 119307817394327)) (lf 12685107373) (lf 53332555767837) (lf 140754468831420)) (node (node (lf 11208532131) (lf 128656283091016) (lf 11208532131) (lf 11208532131)) (lf 46734412128323) (lf 9445746397716005191840) (lf 3522835))) (node (node (node (lf 188423) (lf 3539301) (lf 188423) (lf 188423)) (lf 3288703013) (lf 15906480331) (lf 68726792429613)) (node (node (lf 46730922074131) (lf 16912449541) (lf 46730922074131) (lf 46730922074131)) (lf 104465954029718) (lf 1761367) (lf 1657386792661942320)) (node (node (lf 120409073901723) (lf 16912449553) (lf 120409073901723) (lf 120409073901723)) (lf 1564735) (lf 139103053717709) (lf 141304359002353)) (node (node (lf 125905424130211) (lf 128657222615126) (lf 125905424130211) (lf 125905424130211)) (lf 8412670172896167501956) (lf 127558718357668) (lf 3178789))) (node (node (node (lf 368657) (lf 3252619) (lf 368657) (lf 368657)) (lf 8707709976289488486564) (lf 16040730831) (lf 139104396091565)) (node (node (lf 7822122132367603810436) (lf 14228185172) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711622809) (lf 136904298930391) (lf 9445818463007429755056)) (node (node (lf 12684894365) (lf 102265856147496) (lf 12684894365) (lf 12684894365)) (lf 140200551866527) (lf 123710025162959) (lf 17249018097)) (node (node (lf 56628003282983) (lf 136354475212896) (lf 56628003282983) (lf 56628003282983)) (lf 127008023060679) (lf 130857387475110) (lf 3522869))) (node (node (node (lf 385041) (lf 3359103) (lf 385041) (lf 385041)) (lf 1450033) (lf 114912858317001) (lf 69826438324327)) (node (node (lf 14429708439) (lf 16912449543) (lf 14429708439) (lf 14429708439)) (lf 103916399583387) (lf 8265118743802991411352) (lf 1153058409375531192)) (node (node (lf 14966579355) (lf 139650057355316) (lf 14966579355) (lf 14966579355)) (lf 855787295642878112) (lf 9371950412022486253726) (lf 3383707)) (node (node (lf 26940786663461) (lf 139653681234026) (lf 26940786663461) (lf 26940786663461)) (lf 110514274869385) (lf 128108474212521) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3342685) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 129207314768067) (lf 1941613)) (node (node (lf 1450129) (lf 1785989) (lf 1450129) (lf 1450129)) (lf 103915996881045) (lf 1794195) (lf 9372026984762366017742)) (node (node (lf 7969714099905612644488) (lf 15033171985) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399665309) (lf 123709890978005) (lf 2089087)) (node (node (lf 1351717) (lf 14631469140) (lf 1351717) (lf 1351717)) (lf 55531042086981) (lf 1876069) (lf 3211543))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (lf 7315234853) (lf 14832738501) (lf 139104396091627)) (node (node (lf 46731190542357) (lf 1187847) (lf 46731190542357) (lf 46731190542357)) (lf 66524279119913) (lf 188022327394326) (lf 132507192107217)) (node (node (lf 1286173) (lf 92369177608216) (lf 1286173) (lf 1286173)) (lf 12819325103) (lf 1826911) (lf 141304358969569)) (node (node (lf 99517413531813) (lf 15034171488) (lf 99517413531813) (lf 99517413531813)) (lf 56630151028807) (lf 196819964190790) (lf 3211559))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449485359) (lf 14966972615) (lf 9298240007368016167084)) (node (node (lf 47830836387863) (lf 1785991) (lf 47830836387863) (lf 47830836387863)) (lf 101716973658265) (lf 136903762043033) (lf 25233924152)) (node (node (lf 14832607389) (lf 138549740404776) (lf 14832607389) (lf 14832607389)) (lf 12819341489) (lf 140202833862815) (lf 3162371)) (node (node (lf 96218610196643) (lf 128658162139236) (lf 96218610196643) (lf 96218610196643)) (lf 7896134315035445444742) (lf 128108608659625) (lf 3211583))) (node (node (node (lf 1433745) (lf 1089543) (lf 1433745) (lf 1433745)) (lf 11879702701) (lf 132506252353743) (lf 132507192090855)) (node (node (lf 13745439023113) (lf 10200743953) (lf 13745439023113) (lf 13745439023113)) (lf 855787295844155546) (lf 14967087323) (lf 1040491)) (node (node (lf 1318945) (lf 14631256122) (lf 1318945) (lf 1318945)) (lf 1153025970560958624) (lf 1585320401457348688) (lf 3178765)) (node (node (lf 10920724715757726105608) (lf 138555109113976) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 128107132035269) (lf 136904835670185) (lf 3457353)))) (node (node (node (node (lf 172037) (lf 3440993) (lf 172037) (lf 172037)) (lf 102816082649251) (lf 5436448837) (lf 68726792478821)) (node (node (lf 1234000593027235859) (lf 15435874309) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 101167217803412) (lf 186923151433796) (lf 9372026984762097385646)) (node (node (lf 1269787) (lf 15435874321) (lf 1269787) (lf 1269787)) (lf 12685058221) (lf 139103053766869) (lf 141304358756543)) (node (node (lf 29140078370853) (lf 128657088397396) (lf 29140078370853) (lf 29140078370853)) (lf 117111478853827) (lf 195719848296484) (lf 3473689))) (node (node (node (lf 79790579942186610048679940) (lf 3342701) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12684992683) (lf 5436465223) (lf 130307900350669)) (node (node (lf 99516071190675) (lf 11275395112) (lf 99516071190675) (lf 99516071190675)) (lf 12416622761) (lf 14967038103) (lf 141303419347177)) (node (node (lf 4093878293) (lf 123155503644696) (lf 4093878293) (lf 4093878293)) (lf 1564831) (lf 69825498701903) (lf 17249067233)) (node (node (lf 6641602578041397330052) (lf 16107913328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 98530627489893313900199942) (lf 131407277777095) (lf 3457321))) (node (node (node (lf 1286277) (lf 3187075) (lf 1286277) (lf 1286277)) (lf 11879702695) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 87421443301523) (lf 15435874311) (lf 87421443301523) (lf 87421443301523)) (lf 16711622825) (lf 136903762026697) (lf 141303956185273)) (node (node (lf 6375612447) (lf 14631206964) (lf 6375612447) (lf 6375612447)) (lf 17248542905) (lf 140202699612319) (lf 3227907)) (node (node (lf 127005338443943) (lf 139653278580836) (lf 127005338443943) (lf 127005338443943)) (lf 44535120453701) (lf 136904835915977) (lf 3195205))) (node (node (node (lf 1695879) (lf 1187973) (lf 1695879) (lf 1695879)) (lf 132503030833321) (lf 132506252353737) (lf 140203907735783)) (node (node (lf 10330428900450345598996) (lf 12080021521) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33539064504365) (lf 121510733373595) (lf 2072701)) (node (node (lf 10805829785) (lf 128655343566906) (lf 10805829785) (lf 10805829785)) (lf 13356277955) (lf 123710025212065) (lf 3293453)) (node (lf 128104447402149) (lf 8560262142083443769540) (lf 9150634525732254580904) (lf 3342673))))) (node (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 131407546245291)) (node (node (lf 1187857) (lf 12482723845) (lf 1187857) (lf 1187857)) (lf 31339638464533) (lf 1794261) (lf 140203773485287)) (node (node (lf 101715094462613) (lf 13422960712) (lf 101715094462613) (lf 101715094462613)) (lf 11658617006051033448476) (lf 1810525) (lf 141304224522429)) (node (node (lf 8264866511433774596240) (lf 116561655005256) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1663171) (lf 123709622460577) (lf 3260687))) (node (node (node (lf 1351813) (lf 3391845) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 14027432139) (lf 68727060930637)) (node (node (lf 1237139) (lf 16107217008) (lf 1237139) (lf 1237139)) (lf 12752191654) (lf 14564368533) (lf 1657386792662171728)) (node (node (lf 120409073885339) (lf 16107315312) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971885) (lf 123709890928797) (lf 1153061708313116862)) (node (node (lf 88255274378863047984037892) (lf 14631485526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7822338331541218279556) (lf 130307497435301) (lf 3244321))) (node (node (node (lf 7379382255801213173892) (lf 3441009) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992677) (lf 14027448523) (lf 132507057823949)) (node (node (lf 117110136316053) (lf 13422362631) (lf 117110136316053) (lf 117110136316053)) (lf 2039993) (lf 136903762043093) (lf 8892402629997261095088)) (node (node (lf 12684861595) (lf 138548666662936) (lf 12684861595) (lf 12684861595)) (lf 12819325087) (lf 123710025195727) (lf 17249050865)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 127007083520195) (lf 130857454854310) (lf 3309873))) (node (node (node (lf 1679533) (lf 3441021) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 62128917192777) (lf 62129856897103)) (node (node (lf 14429659287) (lf 16107233392) (lf 14429659287) (lf 14429659287)) (lf 11584834534455803985946) (lf 136904298930329) (lf 140754200232120)) (node (node (lf 14966595743) (lf 131953475846196) (lf 14966595743) (lf 14966595743)) (lf 17248526513) (lf 9371954918371161194654) (lf 3482023)) (node (node (lf 15503581351) (lf 131957099724906) (lf 15503581351) (lf 15503581351)) (lf 1477224663142137864) (lf 132506789388457) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 663569) (lf 14228168788) (lf 663569) (lf 663569)) (lf 1387139475112755220) (lf 1761475) (lf 140203773485231)) (node (node (lf 119307817394325) (lf 14362484822) (lf 119307817394325) (lf 119307817394325)) (lf 12685107357) (lf 68725987057693) (lf 140754468700348)) (node (node (lf 11476967587) (lf 131954818023496) (lf 11476967587) (lf 11476967587)) (lf 55531042021443) (lf 9445746397716005126304) (lf 3178773))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (lf 4094042157) (lf 14027432133) (lf 110016824881924623630434348)) (node (node (lf 46731190509587) (lf 16912523388) (lf 46731190509587) (lf 46731190509587)) (lf 12752044182) (lf 52232641372183) (lf 1657386792527724592)) (node (node (lf 120409073868947) (lf 16912621692) (lf 120409073868947) (lf 120409073868947)) (lf 1432179320012783646) (lf 139103053717661) (lf 141304359002337)) (node (node (lf 99517413499043) (lf 131955757547606) (lf 99517413499043) (lf 99517413499043)) (lf 1630279) (lf 129757741613220) (lf 3195173))) (node (node (node (lf 630801) (lf 3375481) (lf 630801) (lf 630801)) (lf 1433647) (lf 13893198023) (lf 139104127590605)) (node (node (lf 7822230220957683957892) (lf 14362001415) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12416622761) (lf 123709622509721) (lf 2039929)) (node (node (lf 14832378013) (lf 14631108648) (lf 14832378013) (lf 14832378013)) (lf 17114325167) (lf 140202833862871) (lf 17249018081)) (node (node (lf 56628003266595) (lf 138553498501216) (lf 56628003266595) (lf 56628003266595)) (lf 127007486173379) (lf 132506789404901) (lf 3391803))) (node (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (lf 62125695688745) (lf 123709085573325) (lf 69826438291535)) (node (node (lf 7895918115861830975622) (lf 16912539772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015911211163) (lf 9150593986187843240088) (lf 1040509)) (node (node (lf 12819095703) (lf 109963645616186) (lf 12819095703) (lf 12819095703)) (lf 1153025970829459632) (lf 1843297) (lf 3178761)) (node (node (lf 26940786663433) (lf 136355548954736) (lf 26940786663433) (lf 26940786663433)) (lf 119311039013063) (lf 136905372803273) (lf 3375433)))) (node (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 981897982156300482) (lf 62129722712165)) (node (node (lf 1712273) (lf 15033475168) (lf 1712273) (lf 1712273)) (lf 846777897163456660) (lf 981902380739608722) (lf 9372026984762366017710)) (node (node (lf 7969822186296669536392) (lf 15033573472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100906021045) (lf 123709890977997) (lf 1720444884026638398)) (node (node (lf 29139809902627) (lf 123159530176596) (lf 29139809902627) (lf 29139809902627)) (lf 97926090784102505085681668) (lf 59930162274341) (lf 3277079))) (node (node (node (lf 1368199) (lf 3506535) (lf 1368199) (lf 1368199)) (lf 7315365933) (lf 15906480325) (lf 132507057873101)) (node (node (lf 46732801155093) (lf 1187975) (lf 46732801155093) (lf 46732801155093)) (lf 66524279119897) (lf 14967054551) (lf 132507192107185)) (node (node (lf 2214830101) (lf 98966247473176) (lf 2214830101) (lf 2214830101)) (lf 12819325087) (lf 53332690001999) (lf 17249067257)) (node (node (lf 125905692598437) (lf 15302606948) (lf 125905692598437) (lf 125905692598437)) (lf 56630687899719) (lf 196819964190758) (lf 3227943))) (node (node (node (lf 1286289) (lf 3473785) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 16040714439) (lf 8855504637150434525356)) (node (node (lf 47830836371475) (lf 15033491552) (lf 47830836371475) (lf 47830836371475)) (lf 136901614280873) (lf 123709622493385) (lf 25233924152)) (node (node (lf 1302559) (lf 139649252048936) (lf 1302559) (lf 1302559)) (lf 12819341473) (lf 122610245099727) (lf 3187075)) (node (node (lf 11342766243) (lf 131956697071716) (lf 11342766243) (lf 11342766243)) (lf 8486466154191170060422) (lf 136905372803303) (lf 3277119))) (node (node (node (lf 1695889) (lf 1106053) (lf 1695889) (lf 1695889)) (lf 11879702697) (lf 123709085556937) (lf 140203907735787)) (node (node (lf 31337759301653) (lf 10201735192) (lf 31337759301653) (lf 31337759301653)) (lf 103366643761306) (lf 122610379350171) (lf 1040443)) (node (node (lf 53328528793625) (lf 123157785346106) (lf 53328528793625) (lf 53328528793625)) (lf 1153024871049330848) (lf 1585320401457348640) (lf 3195149)) (node (node (lf 10920724719606218145800) (lf 139654620758136) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 128107668906181) (lf 9150666052579048063176) (lf 3490121)))) (node (node (node (node (lf 303109) (lf 3473761) (lf 303109) (lf 303109)) (lf 129204361715875) (lf 6241787981) (lf 59930565189709)) (node (node (lf 10134659219) (lf 15436128358) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 186923151433748) (lf 9372022478413690945710)) (node (node (lf 32437673615379) (lf 15436226662) (lf 32437673615379) (lf 32437673615379)) (lf 12685058205) (lf 139103053766861) (lf 140203773386943)) (node (node (lf 55528357437477) (lf 131955623329876) (lf 55528357437477) (lf 55528357437477)) (lf 125907571876035) (lf 1603340847750348836) (lf 3490073))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218155) (lf 6376005711) (lf 130307900350637)) (node (node (lf 99516339626131) (lf 12080021511) (lf 99516339626131) (lf 99516339626131)) (lf 12416622745) (lf 14430036119) (lf 132507057856689)) (node (node (lf 6241361941) (lf 125354526933016) (lf 6241361941) (lf 6241361941)) (lf 2089151) (lf 69825498701855) (lf 141304224751857)) (node (node (lf 8412490009117514285188) (lf 16644784248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 98531217785703672605851654) (lf 131407277777063) (lf 3506473))) (node (node (node (lf 1417349) (lf 3219847) (lf 1417349) (lf 1417349)) (lf 16040468655) (lf 53331750412361) (lf 1957999)) (node (node (lf 10268893331) (lf 15436144742) (lf 10268893331) (lf 10268893331)) (lf 16711622809) (lf 119311307448473) (lf 141303956054201)) (node (node (lf 4228112407) (lf 123157382692916) (lf 4228112407) (lf 4228112407)) (lf 17248542897) (lf 140202699579599) (lf 3326211)) (node (node (lf 15503532199) (lf 128658296356966) (lf 15503532199) (lf 15503532199)) (lf 40136939708425) (lf 136904835915945) (lf 3227973))) (node (node (node (lf 1433759) (lf 10201636888) (lf 1433759) (lf 1433759)) (lf 16174686381) (lf 8265082710607389065360) (lf 132507192058063)) (node (node (lf 10330428896601853558792) (lf 12080783412) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33539064504349) (lf 14967070923) (lf 8389501021)) (node (node (lf 15100813471) (lf 131953878499386) (lf 15100813471) (lf 15100813471)) (lf 13624713411) (lf 141302345490649) (lf 3326221)) (node (lf 128104984289447) (lf 7969930299079227113608) (lf 9150666052579047833768) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20ba5cdcb9b12452e764918195172e24ac04a80910dae213c3b6882f0586081c0e385b71737197c336893317330cfc3914b97812a02442f88b958596083a5c9c519122529a604b80950e5a29a23bac77500a92e465c18906971f025404982b1171b0ccc1b64b8b86720dca5c4c4e911ee2e1e05b849e970b178415c88fa97070e4c2cc4b8187262dfe59e859896fb0adc36a47579266152448947558eae1d525bdc3b709612de636880b716eb2dd442c4b778d9a249a5baca9f093d2dce19f837496e302dc14648639666218a5b7c401120d2db61c9859916d72a6c24e4b6986fe10a41d54ab78e8e2da4552864b156d2da6387870d0a5e2bc25b3c2c316cb077c1064aa5864a2a925b1c433085e16a25b0c2c3054d2d765ae8b5f8a52193c3854b5d957a1c2c386852b15492d6e21c80690a56196a5acc435074d2d5e21a83aa96ab016402d80970cb61b325a8cb4d0c9e19445a84b53969a19343258b51944e01a45a7c3250e1d2d36385870d0646289a5a5c2b30076040a513c521144d2d2634184730d952d1e19f8724968b0b6c0c2811896870c8414d4b418796171259fc5d90b8d2b4e0a7843915a52cf652386d0967706ac0ea820a9673075c155488d911a2cd45614b3789422cd64008b338ec62cc642886d0965f21c4596cacb0da11fd642587f496571fd43b38b2990ae1b42593c6150b512c9654888509647091c03447698ed220aa590c2cd0dcd2c7e16c86e4963b2a442514b1b8eda2c6640484b0962f21544064b1590de2022589ca5d10492c460ba8118961f01c419787d78f0e20fc3eb4b0d88ba163a585c46f08752c261db85b4960f0b3c563478b86160a623b0c0710ec21e2a582c4670af12c0e57a889896030ccc1b84aff858e1ba257ec2c10dd12bee18b87108c8f191c0344af986421c3a3ddc8550f752bde54e8a5a95eb008400f859c95e70e8c2d44af18c962b4a577c33f155927fe4ff880295db19942da4aeb8cca16da574c33305512b9e0ef85c68f732b543dc4ae58d221c82571c3cd0b892b860ef8aa095571c8c555872495bf099c0424add8eca207256dc3af0b691e7e3cf876910b21b5256cc2d30dcd2b5e43287c895ab21944134ad38c9a01a2568c6d5159f040c42c8acd90461e7a2a7c54f0e492b2e3b288528f4721743d14ac98c42166a563c28106e92b162a384130a092b0e010801d09412b0616082a88f7b1d9c3de4abf86220bca55ec65100d12aee2ef8ab985ba1b9255bc52d0e152ad64288ab390ca218a558c2c7067e0aa2557c2d30dc92ab615d82a8950b2a143de47cd94ce0a2a3b5c76b0f992aae2b0868501092aa64008763154f214436a4aa5864601a2551c6d710a221943e4828e95430af41554a9f8ed2201a54ec4a1153720a442588049533128454bc28f100e2a5641187ca95271fc4548c865100129d653a83e2951f21bc4364a8d94ba213a545ca470dad2a264298855108d2a1e3fa8a859096215a3dbc84d0f6d2a0e3a18a81858e1b92539ca730f7929fe42786d694fb1cc43854a7b858e1b9a53cc3a3080d29de2e886e28fef1da43fb4a758fea29ce3b388570db129c631d870c94df0eec25884450b6929b6169874d0dc929ae15d8a6494d319f43654a678dae291652287c894cb0c841bb4a6385820aaa530c3210e19297e180828a94bb21bc4174a5b87261672216c42b085929662d685ab086e0e9a512c4571449295e1118612946b07642ef85c8944b09ac04242eb944a272437a89d1146a0bac52ac3490e51294e10e82f8946b28944e486f1139e1bd44e88917136a0bac46b8a350696293e398872285d728944e486f513a20bac4da871f11ae245c51a82651497140417c42eb949628944e486f513a21bc44e789b5122e235c529871b149e114c28282eb0e1d10b6216870a94a728944e486f513a21bc44e787310e49294610a82f4949f0d341a58084949b0e2424e4a4b944a272437889cf136a147c48b88970a4201a418c8a4b09f60bca525ca2513921bd41a489d094931a0c3968720948f209c522c86510a1290e42588349407280c0014a4186920bca51fc1950b5d28f619b82f2944b289411188d7112e28a44da4a3b8ece20a251cc393093928be5178808946f181c38c870c946b15742ad808494671274517c76d0ffd286600181a3143128a624a8493002d289e28f8068944b235c48b8a2913a228bc5128613144e26d4209808514630d2c17c4a2f94522744513834d05f128b618d8a069453289c48b88970dde273c51682f70dde273c18d8a28945b1844503831b05ed289e48b88d7112e289c0a389b5025a28ac51289d10dde28a44e78a070c2128ae3068613049610b40344a27944e225c46b891705e205ac515860d0c2610b45168017136a049c2098069010a09241338192945b10544da4a2b82d6245c46b889704d60214346845313a2184437789cf136a049c5034a29922e225c37789cf136a0c642078068944f04bc4da4a258d1e1a3404247838f06288e02a8a218eb61dda50fc6610b6d1d563aa8002943b10543084a1b8006286602a8755142f21743ba4a158e561c82506ca0d0f01284e4048a118eda283e42786d0941b21743fd4a0b905e16d2504c34905e1281e321864100d1281618582f2940701c43ac885f0f0528063c1807093ff1d9443349fd86fe182a4fdc1df0b91) (q (ReplayFast.packedGroup 6 0x14745b6890a95372a6c2cc44a5890e242a151c9230546285c1f4c3e90dc50a8e5ca8c57094a0a8c615865b15ed0a8e49182a307d31cac5d242a398ae129437282c10a0e2f5c62b89130a32147448584a516d6246c37282b1095a01d403b88ff05be23dc27680b71712201c41187cb18b216b41f485c90b8a1a6c151872498b306541474b6b8dca249c49180af0dbe185c16088ff016e23dc2748b6b120d12962e884a51235315e4898c55891a243a3cdc8550f35314e39b86e68fe721543f94c51984224ca627c6870e4131363108b829897071c5b04c498726128a623c2db06d9311605282f2988716d4330892298831cb433e8720987f12c42da8c019486203a5f8c097012a01d403b8c0117e21b3261ec0d11877045447b4c398bd229e261bcbd90db129e604b809114f121264258848986b0edc23383e098671cac38686e706a61c9253bc07500ee1c1431d8a770d3130c608d88f6985f1b44616cb250939305e60b84b09857191404b80950e7e178c3664c298baa16b254ac807152a0a32613c6170b35299604a809305a6299224bc011002a125a599c9230c2e2ccc2cd47858f0a01c2612c3b7096929ae15b8a6b11fd308e068811297970ae45e588fa98431cc45a348219046208260fc3ff120d2ad655a8702983b18842cc4c1b8e6e0254049833f058e0dd260cc0d10965305e58a8818982b248c33b86c8982721bc4214c1185f60db2607cab310353036049809101ce0b3408c4c0b8cc216d2604c6150e19301e0d0859a980b0e241ff4baf812a024c38b832d0dee2eba601c7170dee0cb417989029803025c04a86cb0e0a1b1a5ffc5d70d952ff630a859897f72fcc5fccadd0da12fde04b8091079a1774268840497eb02dc1474bf388ce15d2419c85510652dae1c98b6b0b3d2fc631a869e97df024c0488bed81ce2fae162811897d3039c08c4a6b812a024c5354be785622dca3b6c3b708ce12c4404876d103215d25b9c731012a024c5b94be5858a044a3b1c0b70ec528be1db8393096228bc24e4be3823223da5f0c09501260ac45b94b7596ea1b5256ecadd10a52f7e1d7809701220edc48385e907fe246c5eec38917b706842ce4bd9962a213a5ebc4f512252f4e03988b7014e03ba5cfc76d101212ca534c097012a19dc31a86c88f07248c05784a50f06166c412876d105e2bdc2ca8097012a024402d887d0e66196c365891f0cbe16d41d783b7120e1374200838107551e0e30b8bd3124d12964918ba51246129450b47678a92163a252c6db015e248c3b3859b0c2a185c38589270bde241c52d84a512151d9e412876d0ece17bc2eb8907179a247a3b3c8290ece201436d859500b6016432b870b0a0e1e0c48b84e309b2241c51c890a8f071b6c02c859500b6195c385856f173e141c4148767100a1b6c03b807500b6015c24c849d0a620e4c48385dd0d3213d439046df815e248c2ca805b00b21b7c26e84e31216245c53486db0bde249c32b86170b3620a43b38805093e141c285878294d32bdc534872b172929a657b86df09ba242c2718917015e248c2ca8097012a024402d805914d2166c41288290eda1d9c4178805093e1284283850b071224bc20083af0e16195c32d86cb123e2f5632f85b496cb025404882cb16c92bde5d289228dbf241c49180af15ee242c2ca805b00b21b7c32b8ba5172a1cac5ce870a8dbf248c5d286df015e248c39986e50bae247c5e6876d104a166c30a861d125e2e745de4bcd876e1ccc404882f096216d429a865f0e411b7e2ca80af1246025c04a86df0dc229a4365859b0cbe20943b6882f0dea24cc32d8bcc97a71874534873f125d2bde1c98af697a32cf452d4bcf85f61c4216bc2d70dc92f36584891e9797025404882b116c92f2659e859a978f1b64523859a978b07942e64bc383ca17225e0c5190e1d2efe396870c977b1cb43854bbb94ce0a425dccb8307262a723b1c2c111fd02be599892b015e0b7416988fb034223fa057c923032a02bc3b18831166624ac5dc88fb034223fc3c586f912052ee604a8091040e083c0e385f10bbe249c50f891e976f0b0414c4bb5922e2ece23386a69763119c3574b33966602ba5d7c3730622240a5d6c2bb06ed2eae32f85b6972f0c8447f4b95942e248a057c0af11f606845cb8b94975318542838710974f18543884b97857623fa5cac923142e02bc47d81a111fe06545bbc3210531187e30f83950b3129a604b80950c2a185c5bb4a178de224ba505c2c105391f76395870a8f071c2c49747778c2e1662057c0af123e065404a809103be0b0c103475990be1d623b2c78300e11d6e02a8a170f65196e04b809500b6016433e8a690cb61b1a057c923172e249c30b8661104e065404a80910b321d6c49586d1109e214c3b68765105e211c2db86a9038e06241168207015e0af447f475b8eb6241c1c9890b098e13644878917076e119c353884310de282a3adc095012217d45ca40af83d620043e488b510f2025404880870da2213c429876d0eca20bc42385b70b6a1a9c35481c706f610741ee820705622e9c3ad87590eee1f740018055072e02bc1468141093d2e9e12888b50f6a07425cbc923172e1cec5d2c6f512652e8e39d893297430b5c1074b9f92162e7628e8912973702dc2504b97832a02540488b9712562e741588207038e2e6c2db8a119422) (ReplayFast.packedGroup 6 0x116422586ca8d8b1b1422686cc991b104c344860a94530ccc5144c8b8826116a644c0430235321e0a18370990b05b41794c8388f6163a569c70d15a61c3a640c6370c7201a263fca070e1931f610d82f08f031e040384c7b88ba15e263cc0b3060a0a323bec055102e1df263bcb2d108d31d630a85ae98e704dc2bd45878b0e1b32638c4cd0dcd1d663ac8002944309cc02a8a210f891f7e42687de98df0c443864c6d8bea13a43754c518bea3142635c0a1028a033a634c18f0385319e021811298c70c443a94c5983220bc2628c4e90dd131063438728987b2dbc36847d78c2a16c2198c6670cd201c43eb8330986717d426886ea941b11ac5068070982f088c1784c1383721e2a601c1630286061a5f8c38908ba0ffa5f2c6a9032a09b41034bdf8be21b925e6c5eb0dc920be3538c13105d2efe2fa86e8975f1d4423e86ca973f14e42594a2985860a9c0eb8a2896df2e7c4274a29919a223c514899496d70e842d44b1985f20bc40a38a2a8cab0c2c1b646498c2a1aba323c6490c8d194e32980670ca91f9642e87e49627077c1534adf83ca0aba555c3cb0b912a4e1ea844908ae1b1a546c52f0a5a01a253bc5290a5601a252cc36506b20a9a524c6d3151a16e2519c29d053205440664a17867a284e07182a890e32964436c0290b59212e24688d5109620343998aab069e203442583510109215601b8ade90a71a141a587229097157c524483591aa0212414c5e30b61209e21886c8901b12b462b480991d60212403c56110030d44392478190ba1e0220cc37f08311fa62da8b130b311f26012815115e11e9e48f87a712661e0c5eb892f0de2248c379868714aa240a3d3cc5d0f07246c3c18bd7054624ac4898519122e315c28e890b095a025c04885070da230bc3d3884f07120e4c277886f120e0ffc40483af096214e462847a7923e315c489851d12160a8c28c89171256025c04980910a0e1b44617885110a6213c1c48393071e219442a886f120e209c400881d1012127c05487a70a7224cc3e483ff022a0ebc40347a781e222d404384b1096615d42bb843d02b204dc1df87e9109a1e9c0bd47c992260a8c4958bd71882249c59986870e421c1427c860a8f07315c489851d121612b41518519122e24ac45a80870a0e1e0c27780f10f921b444288857109e2194425886f100220d4404849f0b6a29bc2dc84b50962096404d853b01b301c406c8787107e1e5a3e4c2a31256284c1d789130a3a0a8c62b84ad0a32141c49589170f0613ac277890b012602443e489330a721b44259885101a22194400849f01522f923e4c91b125616cc04b809117ce1b5c4288865104e20043e4880d093a0e2420085f905b62dca406c73114d202bc2cd8615177e0bec190828b11fd1e0e48d87831215201e06884b48f0716cc2568097012222dc03b8c2f07120e4c48383ff09260f623b4c349055d0fa64378c1f16310a8e1f489270546247c406878318ae244c414851d0a32245c5eb807510fa01dc02d85070ed223fc40389330d3a14e43328c3f183e1bd41d5892313fa1c1456c48078e562b623b4c91b1216024c048887d00b61da4499872b18c6201c60f85b5106220d4432884b1002203c24f84b5015202dc61e480789260eaa3b4c097012214e43328a2f120e30fc1d78c1f080a0e242fa849d11f6201c3b48bde901b1e0c1f48c57122620a428c89170546247c2568097012222dc03b850716d6241c1db880d1266285c29c8c16901b1e0c1f4882917ae285453b8c328f07306c3c1480387260f84549849c8f07141c5eb8c57054620a44898519122e147448583e90f06249c03a887d00ee016c499869d0a7228cc38387050db62ebc438886d16de2154437838913fa0e9c401880d1032128c27484b30aee03cc47b4baf8546247c1f489270cca244c4148519122e315c29c8c0309fa182a519c2a3123e0fa449389330cca244c4148519122e315c29c85070a3a242c5328baf146623fa5c4c6f7120528ce438886d10aa21bc40188191712285c483478380ea01dc4918699142a2e921f4c82918ae30ac39f891b146629a43c183e89467244c414851d121630ac48d873f18ae146448b82a3123e141c4998bf10a7217bc517890687d3248c48988290a3a242c615891b18ae0a8c48f850707d217bc483839314662f3260fc09701220ebc1db8c1e905320a45cac487122520a64978c570546247c5eb80970126015c02d8507121614cc3a7859109ce138c47b8907076e20a448d8b95124e316463185b498cb306c4994c638cbe1994390893298b301d445b8831106a21944258801101e127c25a80a9016e034447f8a6305821b9414e85eb036607a25cac91f076e20a448d8097012a178c36686330de2248a414c097012a0e4c24e87ff100220144378865109620bc3f888290b6a0f8c626865f0076249c47d85f10d952dae2f48407080a0e7c1ec42a385462f5c5ca8b6b0546244c5ca887d116e28a427c84fb18b2240c630c6f712652dbe04b809110e221b442a886f101a20642588bf3075e2dba62cc2230c221c2417b4b9598b2244c02b805b172930e626e8c3898b32f5c151891318b224cc62fc51918bb1bbc4974c5b90aa200a62cc735189d2e56243853296d71cac6274a17924e24cc29c8bf28547244c2838923054617442eb85dd1236249c4838617142e))) (q (q (ReplayFast.packedGroup 6 0x178c54047a58f4a28040bd845f0af1354636989289a9f039c08b4d4d87ce2412674c28b19d2352e0cb8a1a9a93299c6804d3b9a760b8c4774d478162127a375c5ef0dd5110e22184b09a8b1bdc4b6496392ce19944b14d438e1e1c343288a26871b1e045008d0316ea02d40568775071a1d6269dcd3b1a831bdc4fc4d3f9a062e1a69ec191044934ee66886f70df227b449988b319a934e61c984a09a6f022404681f884b3095412c81f09a671b544288a911a6534d63c08a010eea340c1ca84a29a671e043c28a010eea340c1c6875d01622dd21c6c38d093934c640d8bf2981b23dc606890e9a5f0344259890e99a721fc669888a9a5b071c1534d2b891a26ba691c89b0c7619144518663114d1f2e386870b1a460c8c28387cb144e2a7c00280070012224416386e709aa134443f8823016e3122694c48d1351349e2d7889a9a4b14845a74d238e1a1c2c17d832305460a3451380b7112233f443f4d218d521a9c1378cb69a3f143468ec0b9093d0bfe17f80b90519346e0b383729a33003c005803699db16b42d4818d19d9344e3198d129a2f18fc2d74d1580760f9a689c5cf0b55344631184650d4d343e31d8d0d8dea248a685c1a10f99342656a81a10b3d341e24389a499ab333c28f852119a9341633a85c49a0714342848a229a030ad46744a97816e2a5c5c34cff8ba216b267ec4d5164133ee1288780907b18bc02a883c99f3119c33186a699ef247446e876499eb05ec2bd4cf3839a072c5014cf18da226fa677c5ad0b5233b612481bc99d7039c1544ce985fa067414541d383f207dc0c481d299cf279c233898c99cb2c6c4274ce382aa14c2670c3b7187d337e16f86ec99bb17442e24cdb856a1b4a66cc0d10551335e2ee86e28a5f023c04585788a5b333c297852d19ab281c552870c906b244c41a40038732000c3f14cd389d22c82668c6f71385333e385870f064a281a666c6150e15332e0bd8cc98ebe1ea2663c509072a1272662c9c319871bdc4ba4cc1938626d465fc539134d32f62af8561001d32ee2258455080932e61118b18996f11942308764996b032418f829a996705b40994cb1857200ec0fc4caf82ce061a656c26504d2064a655c1e30b9932a6640860a994f020c228861311920892652c6f30de225f2638c07900fa1592634c6f113752d764f6861d13b92afe30e859891c7238c4f3861d13ad21b6013886c91e7116434e807f0ad5159e01380250539158e2b380810ac51af635c86bd0c1523be37988eb8dde2612473c17101dd0126048804891c7186431089d491bf1bcc4ba48db806a00dc15648d7807200dc2e648d58c1a16bc462c18f1189234614e829b048e06fa466c5e90dd12326305823f0c25231611d81bc918327f41d284170c1522f60cf859a91771d245ae48af8e6a31c200bc8a7002d21be448886e90cb223c4324861915e218242fc89710bd2176455885c909b22cc426483f914620fa411c88b1045205e4428816902321fc40847eb913e1faa3f0c89b0fc11f6e44087da8fb322243ec47cf912a1f3a45bc333157d021643e80848f6721f43d94033804600ca43bc02718d101260118048808b008c02240478046011a00dc089003500f6044803c80830224020401b8056006a01ec02b007901060158040810b21dc042400f801e0212006c00d0109002e0058084802f239c00b486f91a2005a432c8cd002d2186477801690bf235c00b485d91d6005a426c8f3002d20fe47180169047232400b48179182005a408c8bb002d1fae46f80168fc3236c00b47db917a005a3ecc8c5002d1f3e46a80168f6722dc00b407b80f6005a03cc079002d00e601c8016806f00dc00b40338066005a03ec07d002d00d601a801680ab1f6402a40038fb2000a038c81700e11dee41f877a8ebf20fc3af47b1907e1faa3d7c83f0fc11d76426875c8f5721343d84773909a1dca3d0c85f0f5d1e4642f87908f1b21743d9478990ca1f3a0c5c86f031502763ed809c8f0f1f6c3d0477f9046204237dc8610df5062e3d5818a813b1e3404e40718f1201c23bdc78700e101563bf80548ef31de402a475f8ef60152001c75f00051d763ae8002866319941984ad381262b4a549c03915252d4e3a38b5296ab02545aa4ca38cc22c22636c2e118d92aae2e98aaa88d30b1450b417b811605ea05dc01d017509ce0468272834b007c0d241a7803e069a06dc02d01b5074601781d083a700bc0e943bd80620ef21e0c03107810efe01883be873300841cc439780420e5a01fc08f08d1006e00d803e807b006c01e446b811e11aa020c01b008131a611d8c6899431d0c6374c9f85a61e2a609c2cf182529963a18a64981b13546064a698e5a29a25acc02916b12d962ef8b6496af00a45ab4483812e120a1ecc03907b10f5601c83d487af00e41eb43a980520ea2024c033009111fe04b847e8903025c24040cb804a032a066c0250199033e01280ce85070254141404580660112023c033008d061e0498186944b00e451240ef806a03ba1d3c029074d071601381c483d300dc0f443ab80520eaa1d6c0290759070e01381c2837f009c0df41c1804e07020dec0270379300e0498c0298d700946354419885210625b4c02916d1327602181189937104c3084c9988da0ffa64bc311178132561e985cc9927163c2c4818509e1324631a870c991f) (ReplayFast.packedGroup 6 0x276058809c9cdf1de43d581a69c6f1a4471b4d4b84c21832518c2211461150611382f6833b06746a543b38a820eca409c75f1026144a736c5df0dd139ae07e81750b19333666685989cc3139c73046eb8e9a1baa734c5f11c41399e3a3870c9ccb1b545eccbd90969397e0048007000a225c72f87ce9cc70c243af87d09a631bdc4594d238e1e1c3428386e50a7234c46914e6185be37126f3c009000e001427384e31022222c1c98de69b8b00940118dc49cbf002400380050a16121c4324e5d84420212700ce010109396e178860d05f618543814e599cae2192183c75f0fa20c1a72bc4870f9d39561db888a9ca70c441784e51804a009c727c321053d39362b388849c970c2c1784e4984be0a0a723c5350e5139163988b989c3b03440738e1c9c870adc5224e098e923822720c749178138fe0a08e3d827a127a71dc26d08ba1aba71cc5490e4938de34980849c6b1d243874e3383b60cec1564d278052009c6934e3184421832717c28f0b2e128a716c55d010938ae15a8e289c43008c0138e209c5306845e34e2782e605b417a4e258aaa0212711cb150a6a12ca710c281041d387e31985ae9c3b12cc4484e1b8d0a1a0c0424e038012001c0028e029c331d3c56c4e099c121c3a70bc1a114b5385629a8e13984222ca708c009000e00142f88e0f97b61f6a54aca950945383617086e69a9f00940118d4e9c17163c36d858a9c1314643e74e078e861b92702c6f7111134c60048007000a28bc1c9889f093a175c5488d31002d380e2ae87ce9c03156c3e74c0f981e1c0a6ffc3390e6e1c926fec6851bf70d3c3914df9867e37de29a87249beb351c0d1819b017237ce1ca838f1435349e30a86211a4d37c637988889a47002400380051136348c2e88ce10fd537be012802302fa038c0894ded8346166a6f5c63f0c7a01a26f4c0c70535280e25a8c010b710ca61dc83bb14050c9e193832900d12c8e386870b0b5605545914de7816e2a542504de586fa0f626f1c14905ed3786179823d05f1377e3538ddd95121b4a6edc1b90b55376656a88449baf06e431f863d05320a740a880689bab1bcc6e9c2eb12ed374648b800d0016217a50cc19b1431373e16082a69b9b0b443c5454f8e7a153a6e5c1df0596082a6e4c0ab0519354e3a68d529b8f003400780349b8b061408d4dc38cea171a6e0c4d914f52a660d08a98912b146448988949a9b023c0448d4c94ef149429485191226223c5524895912a29da6dfc27f0d91291605b8b7d148a0a3261bcc37096536f6058875c9b77121424389a687bb0f742504db98c421aba672cce50da536de17d828a9b6b146444a4db38a561c3a613c1a1184d36c63a78a7a95330e4c54c4daf899a29ea6d6c74f09c629ea6d5c3931735366e667852b1b3536a61c480a90941369e42486a6969702dc5a54d8d811e36326d2c485134d2af63278abc9b4734dc0d089189b43061416283709b3b18ec01380290b5d36566ce8d949b3f0094014888f0a4a12aa6cec093012e2f5c2c94b11830a2c426cdcccf18fe0c8c53b4d958126025c2c84d8b891a22526bec031005a12d267ac03f0ffb01543fe4b11899e2fb245ec615149a16a23c4c01b1a891c160e585b6893735f430642ff8ba62bca00dc2e311de006a0fccd931349006e37b8d3b13f21d0c00d411d9b160f8200dc6f713f2255c49888f11162274469d89f7056a36544d28cdb10a2215c427885919ea0bfc56a8ad70f7a208408e89dd0342342c14782e5016e02c452d859b0b3a1d1c211838f093627cc3bc875f0ee61d743d4801b031607e40e486a5117a0b9e2ba815d0af5047637b89f91a761d1c37b89f91b2a2c442ca89d112ae27dc66d8857109221443c48a91134a0bfc67a8933126223c445888b31a7627cc08e85070e0a1be4668849d13da289c1c48d17118a183432f82110efa20ec3188d210a7612344d9421188ca108c353411d92ae27cc29a859505fe33d44fc8933126223c445888b30df233444f6863b1ade0bec552841b081e1df4308860b0a0a20ec108865f023a18c417381611a412c4637b8d3b0e8e2c4424689c2962327cc4e8895713ee269466d884f10a22b5c42c88211b36252458a82ff19ea0ad44998931116222cc4d984b301a2332428386f913da18ec6b782fb154a0d941458b11032a264c1d085ae9b372dc417d8b790a0e35bc6ccc6f913d9365e1d884b09b2b1bdc6c9c48713850ece1d984b0919b13a44664d918b5616bc2f483a696e30acc5b84d659aca234a6b5cd6b1221363e31386a69b1b02343564cb7811e32da6c5cb150fdd36262e886e89b0f0ebc258438b80760e2a6c2c4e90bba0b3437443c188ce1ab21c5cd1507ca0e2c1e04d83889212026c0cba70d5135fe31985a89afb23142d54b1187b6119c02484eb162215e26bdc5cf0c8a16aa664c5770aea05640bd8465199135e62338bf3027615e230dc4630c361a9a6bbc4850ac51dee0bd877b0f5135d60f385cc9ae7051405080ca9ae3121c2428cc09adf18ec3884d6d9a0628026b5c48d121935a61d78d6787ca24126b2c48d119d358e0cb828e9ac318ec2d74d4983de16ea17fc2b50daa291417f4cf5856a352245eccb719e918b631688bc9abf23fc005800f001a205a679ccf30b6d357628589949ab7299c1464d59801a1f6a6abc00d10b9355604d84b29aa7)) (q (ReplayFast.packedGroup 6 0xbc45058e5c9a4f0aa40738e1d112214d429c8e1299ff2f3443f82b10012001c0028a7710c2303e18888890dee22cc610833f055214d470e4a7794ee0bec00c889b00be017437e850b06561c0c19986ef0c4222cc453873b1c0529de0048007000a394453b4bcd856200940048007000a009c5e64b11909e2c5415880250012001c0028027181e227c6598b130fb60ad45884cb3867e308e1998c2298530a744424c0f8d9e126415880250012001c00280270b6220445e6c2b716232214728829714ef21841858df08b63008c5888dc509ca16c2527c4e51b89282e346855b0e5121b639486b90e491e76162860781ce2ba225fc2c501dd0f7603f80ee803300a4013801911560f7425f88a70c8a20a225fc01911560f7425f8e0700320b1c45544bf803222ac1638007003222ac43686070bd621ec2f4888b001200141ee8d9d11461fac1558743000a05bc50580d10cc212fc373879d09aa22441db8c0b180212d23cec89708ce05bc0688009000e00143ed8817102203bc159803b090a223c05b80ff0f3a2124353861519420cfc3c4888894171d0437384cd09ce03ba43dc26703d121b6014802719fd181e1ee8019115601740038005058e1d0c15382a9179a1b9c37285d103d201fc12e8375021a03bc266818687bb001c0028009003222ac02f802900c2009c1ee88b30c0e21b42f585d10dee1f641638333054e07a4041826904c216bc32c861305f2140c20b46078032354c45543dd867e001c00c88ab10da17441ee82c70e6e0a9c279c723098b09a40f444bf804a009c50543dd85961cdc5e64019803213cc71d40198052009c00c889f0b5e18542d685d31116002400380050b9e005c1ee87db00be018425f865f0b7e392415382af098a19642798687116513160688c290012001c00286d910ae21644248acd0d4e117423388971a4e0b143a48817102200ec08080ff02ea02dc1b988651b3e29dc26288e70b1d12fe01480270032227c2d785ad0ba6173c02f8009000e018430384bf10f6089432c84f30c2622cc3948ca709fe105a43dc6071112293c69844bf8012020c0f385cd055e12fc1ea460790f600a40138019113e16bc2d685cf00be01841798cb310f60be43038029004e006444f85af0c2a16b42e9888b0012001c00285cf002e3674110886109e622cc39485351c4a225c72f8c0f17e532ce188865890f732cc3948e2c8c0f006444f8027005216b42e9888b0012001c00285cf0b5e0f743ed8c290d9e017c01282fb053e205c43d883f1b3a218418087d906660bc417982210c0e0a0c7048cb30e5239343a94cb380ba00142808cb29c9b0024003800507ba1f6c6148019113e009c01485ad0b9e174c445802505f60a7c40b85af10f620fc6ce886106021f6419982f305e2017c11082831c121cf4716c4f31165387e162818506d9382617d805d06e60dbc0b182c5030e1b4c42b88590f7a2b3470f487b800e001400482fb0c2a005c614805f00c2180c32c86d910ae212443d86a708ce382444b4e1f85f6002400380051b420dcc40881750076040c080828901a207d463ac1c7055d21ee32f86631c8a22ca00cc009000e001400c88a70052009c2d78e1f0c8a228c378886090eb1cec5cc40198012001c00283dd0fb630a469388170da6215c52184f311660cfc7168c750b6a16dc22e81c7054e0abc1628009000a001c40880d107ba1f6c0e683af18521b4c42b8a430e0a216456688490d4216cc367887b10ea00a40118019004e16bc2d686150bfe1aa41ff81ef097603fc44880ef01563932716c4f311660cfc0048007000a0f743ed8c290da62144559865f0cc239dc3948723107e1cc443086f31cbe1f6472d87cf0442156c7164e4d82ae0ca263ac009000e00141ee87db185200a40138c751bbd349e012802705760a72614c2b1056a3932279c009000e001437a86ef107e367443043dd805200240038005004e30a43f58e7b002e1b4442b8849148621b42f6888b07ba121444883b70b5e18541618023004e39d410381c70b710f760038009000a0b0c61487eb0da221b42f6884f162a1b3c44783dd0b6213cc07382a915d20cfc611cd31111113ce3678009000a001c61487eb1ce6205c73d80170da2215c424886d0bda223c1ee888b14862144548881109e602dc15b8d268b63222c0128023112213c427583b7030a308c25a43dd800e00140048c290fd639ec00b86d1109e2c5442b88490586009401183dd10fe353c08b889101a216c472a84b487bb002400380051cf6005c1618e73102e30a43f58b7d10a2215c5488849148616c444583dd11222e1c651883f1b3a218473c8e5e9cfb05fc2c543dd800e002400282c31ce6205c61487eb16fa215c4248e7b002e16c4445886d1486214454882b7016e00a401385af0c2a0f7432f866511660cfc39484bd055139ee16185e71c4139e60038009000a39cc40b8c290fd62df442b8a431092214454882b7016e0b0c2d8888b10da349e73b83dd0c2a349c43087491b6a1c2a1eec2c30046009c73a8207038e377c1ee85ba9cef197c33288b30e7a2e6273ac26d03fe1aa45b086651c770cfc45945b18052008c01385ed0b62083c20386151c7539ce01280271ce30af414e475b8eb60742614c029004e30a270fc029004e387a70dc317053d380e39187251c06386a712c5531c49) (ReplayFast.packedGroup 6 0x9401388ab0bea1d0c37384d109d21bdc3e587d9105a2ba2013c29711660a1c36c884f162a07c42b38897004e37dc02e8187052e002400280071022394440b82a9054e03bc0ff88890b62121443241ff80be0c44178837106da09843a381ff050516c63c48a4503fe3042013c29711660cf415480d101da009a14bc33f18420a5c0b882a88acf1d2414386d9109e2c540f88859159a006444d8007000a00247288817010a0cf40bf82a706e20dd417d81ff1a161f6a042c005004a021426580ef15d23812042c7490012001400388111ca2205c01282870ace021415480d101de121444780b71b6a39aa042c749067602142388db50b11159e6fb80290046001415482a701de13042a683ff010a160c1efc25d06e907c60128def052e293c0f84297867e308439882a70e4609a469141f1912e22cc61182a901a2039c013cb9f112100961438019113600940118009000e001444583df10ba1b64428884f15222c54565888f0726362c448849d004e225c27582970a1621fc430811701a238745cf8e14804f2b2c4478009000e00141ef885d050e07c436c884f162a009c2d8889f0ace21843e78c0f1c81159e00380050012222c42e856710fa37c400c8333162636843a8860090fb1bf400c889b050e1b644288393000e0014004881715aa017c02e832b06662c4c70740279596223c00c889b11160e4c0048007000a0f7c42e82870db2214454884a1004a009c40880b718510a5e00c889b050e1b644288a910012001c002829710c239446d58816852f2acc5488019113600940048007000a009c2858a7718920a5c05b8816899309a46a543df83e2222c1438009000e00141ef84c9162120b602f8007000a03bc152807f02ca07a41ba85d705051f2e002876b854e0aac19e80ee8993225c00c889b000e00140048567102e0e4c26487db03421f2c415882d153e1dac24e85070a1621843a18db70e1d1f2e00c8e171135132600c889b0726126444b8007000a00242b3881710fa01740308bcd1cd21fac00b88af08ce1324626859910c2185438585070a621f2c1db88028993006444d8393000e00140048567102e20ac54f87f707c20edc4378e03173620421efc0191136001c00280090ace205c4458e610e9e20446e0888f072602dc54e8009000a001c2b388170e9e3704447801911360e4c7088017189a166443086150dce1c3417d8de683e307c445588af0dc907c64458287004600240038005004e1b6442b8a4303e2220410581db03be38840e387eb002e2bac5248cff11660edc2db82a910de197c07680850abe1ca20f8c025004e30a44458e09050e006444d86d910ae1ef44288ad503422f6c2cd801911360684142888b0012001c00286150992228c30e88610e8e0f7c44f8a9305520a9c0e381e703e209b4362837502ca0212549c333067e34ec44443df87be071c153833f0dea22ca264c0050012001c00c889b11160e4c43281eb09921fac54982a7038e0f7e52483df03e92a4e199833b067a0cfc44480850f1219e43a88dca8993222c00486751a0a171c0e381f103ea09b401d8a9310fe13246a74bdb80322f6c44d4e098012001c00280171cb20a1c00c889b0db2214456a8b830032226c0048007000a18844308e511c2e205a6e5c4750d851bfe37f8c2e9b8b00140e381db0b6e2bac32f88b30e5214d40b88e1d010a157c4734d9f91ce1c92666c507199934c626c87350dcd349e396872499671b64143c0050012001c1438b1190ca2b2e00380050012395a457c009000e00143a1873710c21bbc4594287850e219c58b8acb0da222ac4578cb30562002400380051b9634c445988811b3e2f342fa87eb1b8a222a457c007000a0024158828710ce2b2c36888ab0ace205c4198811056622045e68e69115e1fac00b8e1311650a1e1588009000e001458888ab0ace205c14388311a4e22cc7048811056622045e68e690fd6005c709caeb038e0a9c37b83330fb1382669388b3050e202c58888ab1bee372a701c4d51a9d37de1998e049b970ac415480d101ce22445cf8e61112d371615482a701a2039c0e38891076e280a693c28710160ac458888ab067e1cdc15480d1115e039c6938890915f0ac419f82a705521cdc00380050012159c40b805d10220acc4408d9f03fe0dd40b280ef115e061a143c007000a00241588b111156159c40b828711660cfc39b82a91b96204415988811b8a05c43924dcb85620cfc15387371bde371439184c5800e38dc2624dc585620cfc153873703b61c943918d2388b20212669c50b09390a1e6698007000a002458888ab0666222414386f310c10a1e38a8007000a00241588567102e1d0c37282870fb60acc43f8e610035334e003800500120ac458888ab0ace205c1548dc50fb60acc43f8e6101ce225c44886f70fb21bbc43087430622348c6694dc5962222ac1588009000e001414386ef1c0e21826cfc2b11b3b1cdc3724d3185620aa40688007000a00242b38817056621fc73080e7112e22445cf88b30e6e349e6fb84b299ff008c013820b038e00240038005002e2bac71d42878032226c0048005000e2a4456a82b10bea222c1c98a5b0ace205c14384a0979b008c01385df1b952c463688b11112e2f3443f884f162a0ac467f8cb31bde002400380051a4e218437886f30dde20fc3e787d91166)))) (q (q (q (ReplayFast.packedGroup 6 0xec3c2866b04de1c5c12b81f687670344049809117d623da1d8cc290a0e244c24f890a83eb2c541d9419992361b441ce885115aa241c53c8a91186603441c984a1183e02a447f86ef0dee296c4978903032a386a07ac39d120e0fa448f8a7901a22f3436a884f162a215c3fa87bd10a22a445f1891b0f4e30a461980d1116a024c048808710f20e4c258849d09420ebc1d880a9027e355408a88f701ea0f9c20f85c9038e077c47d819903e92f8e62e8d0f073a0fa448f8a7901a22f3436a88570f7a2144548807500e601dc2d4838917c6357c60f8c33972a242a60fc0930122128405480b718752f8e2d581950b520e240688bcd120e024c048805b1bb623ec5ca890b074e12841be80a9022a23dc01d81f5038e17225e6c09301222f32193c327121529e603a807300ee1b444278b1509662e7c614883518be245a489c5071226145448b853917f50e761f48a790f4e30a4368884f162a12cc1f48a79183e1b444278b15151e21445488ad507392f7615882b917c50e76068891f0f4e30a448d839d11ee024404981190bc223ec04b807500e601dc6c382bf07fe2f746af439d81a2247c2ec89270bc223ec3d38c29123622d404b8091010e21e402d80d31b0e0ffc1c4839d12160eac24e84a106f204fc2cc859d0c4606621cec39d07d630cc38b832d15be30c2619c65f0b9a0794618c48b0f65307e1f48a790f4e30a448f80970122016c2028407075e0df41d58c1f19c930a604b80930a6a14e42c58916983f0254049809100ea01cc03b82b1179623dc08c811b013e031c3d981e51abe083415a88fa94f30fa448f8097012602442e98a79080a101c48583af0712307c405877f1522216425086d501520ac45e58c30983f0fa448f80970126024425884b50a6a14e406889170b16141c24e8a9110a21b545e6c2b102322f2c47b43e9916a025c048808710f23044368885110ae213c5488a43151e2c545e68c23120e0fa448584b309620ebc1dc83bb183e10141c485ed0bca128447d89271aaa199438b815f19e5308e58a8b7a87d30e8c1f44c118a72245c039807500ee20d40498535012e317c2c54bcd979a245c29c8c10979b2f346ca4c118da2213c58a8b9500b612c460f8c0f87020eaa104c1d904112f6e2028de5080d2f363a48c5c8cab02540498654976b0ccc5da814514092ed615d829a96b70c944474ab98be22ae25a9c31705e12d46155887b05512d361118610862b0a7414c815116990c4e189831500d110de14e82990b5616b40a88437169b092c03448418ec22102591c43902aa01a258cc3190e192c463988af18d2637ea569c74705021b32565c47d0ea2164a55ec5c70b8a0f1c0f28038956f029c473483391ee0034007800b102120c6232850909a11d9e0e385eb1236177c48f85f5120e17c449386e10ece1b6c5cc47678c2a197c2db883110662b5442385990726242c6988bb48e5f1cbc3b34327890e20d2002c005064d2a960028dc69547001455e4a9d800a37aa54cc00518fd14b6002852c952700146eb4a8d800a2c8a53bc0051a85293e0028cd4949300145a64a45800a3462519c005199d28b60028cb880f7001403d4a2b800a31c2513c005195101e60028078806b001401a48db800a236a03ec00500f900de00280368073001401c48d7800a235a50dc00515a528660028a8c8c8f00143234a11800a2c62503c005190122ee0028a32916700145ad48af800a2bc2455c005156d229e0028b509147001445d489f800a2a9244dc00516a5225e0028a2680d300140344891800a28aa447c005140d222e0028a2c911320d43b3c09701261d9a442c15502920bd2440cdf5093d21fe5088ca290fb369c42b482d828e04c23e5c65f0b9916c611d82248acf052c1b944f3800a00dc01a82bb0555067e002819e89a314e42ba44c9872a0e3c50c4259839a09642db44c581aa12cc0ae80fc833f1d246cd4199833e066450d429785860ccc589428783360a3a0ffc33f03e30b0c156406189c6335a02fc0b71531008e2f886ec800b008c00282c510fd00a63458e30800b008c00282bb110900663438722801305a407740078d6a163a002c009000e001458880191136008c1438009000e001405b82c7058621743ed81a11545009e63d83fe804b03b415740238012001c0028025004e22cc19f82a9054e017c0f8885d03fe008c391872502e21312011c1c7067e0a1c01480230012001c03080050e761cf414b87eb03d2292404183af09910a5e014802300c2079c14b87290b861a44264c48108010a5e0048007000a0a5a0ffc02711660cfc0048007000a009402f81f105520a9c00c81ff0e7617e40f385bf0e520a5e0b88e0083ff009c459833f000e009402f81f1054e07fc45385d909e507fe19f82a700321a842fc85bf0e4507c6003833f054e1cdc6ce85dd09e50216134872280bf009c459833f05520094002805f11561cdc6368c331b3d017e0048005000e009c459833f16261fac012805f002e0a9c1548cb310ae213c5218b151b89017e2f98e20804f1bbc013405d899207a2013c009000e00144308297116638140048007000a009c703885d050e0a5c45986d5109e2c540f88859159a215c521805f06662ba445b831105e20a9c0b48261038e0214601837106da1d1c141801703be2bac3f54027852e22cc00380050012) (ReplayFast.packedGroup 6 0x1b1e1c1890701ea07943d34601951606845c48933012e0254613859b124e185433e85d90d8d0e0e1c1843f987624aa1c1c0d3122e10fc4938467171224cc1c18be70e621b6442b88490c021a9c32f8b988c032e2449987310c2e30421c1c5950d9e0f6c21f83830c022e24499833f08890e0e21f8927125e18842ca805900b61974069891708ce0f6c03b8bcb0db2215c42487f50d4e197c2e283af07c20e4c48586f10706248a21fc43f17122e8a21fcb89126610fc495867d012e025436585db11f60ae453a85cd1516025404b8b89126619f4364861501a607945c1890b090a121c245848914561c82608cc11124529d601d82b9075e29d41c98c32887f1ccc21f43838c160e0c24283d4908306242cd4673908219ca621cc1b125530ae19f8b6081eb30ec49580f5171224cc61d892b0daa21444278ad5162a2cfc61580d1067e0aba59fcb8912662cfc4938097012217343438923166630143bb4c3b97123192615c3af079a12d44874ba78712101a59fc67d167d2e2603b807500e62e9c6af80d30e2a30ac00d890311f62e244288ad50b2a301c30a86ef125e1e0c618c3110e2130ae37b890318ba0c445c6c09501260b0c5c64c298846398a60cc07500e601dc5f149fb857627ea5d3cba718b92e265c4861c974f024c1908095174e0aec1b64ba7974e2e5419085950f06015c57c835d0536028c0664ba7864216543c182d1053206545d38b89179224aa60ac2bb05412ffe1598c0c97131bbc4978743012a024c163837706222e225f5c40506fa0eaa5f1ca7f10692ee61ca8c2e972f0afc14c4b93831a06fa5c2cc5510692c9e312877494ff125424987b2894b18d438540f5970a2f2a069c07300ea01dc41a84a501a624bc07a8a6b8dde24ca4fdc3330ca9203e288839109391d5e049809100ae136e08d8119013e033a0e4cc19023103d639e81c901a624bc6ca8c5709ce139449589070de21b44491884f162a03d448f8df916f503d603a807300ee1a1c07a443f812e025433e8bfe8393136c499843f0eae07244958be10da9072626d8933087e01d4039807703911d8e2e886e48eaf10fc26d89331bf2213c58a88511522136c499843f18ae23dc04b8093096603443ab858f0a0e2e1c57788fe8eaf1d5c26dc0d318b9133e0c882f8888b0b0c5894443888a110a21fc0d3087e24ba235c389164d10fe377873d12650ec6066829e83a710fc22286a681a71d245c98097012636542c7853517c60ec449581d31266034c1588a6b11ee133c27284db121e241c48586d101260244428884f15222c5425980d1022602a469c8d0f1235034e04b80931726163c03a807300ee1d8c069846a8ec7074c4998d0f17c5034e5c9870f172e0ec4495891b012e024c5c9858f03a601dc03984ad0ada29fc06984a48eb3089430940d3876224ac36a809701262e4c2c785351b2a2c54259870f05f62f8c30a885115aa2e0c42c8acd10a22b5c54888b5010e21e448384e511ee034c05b8b8709420a44143838f099206843ac813b0ee21cbe020810289b317544fd43b197c6185404b80931726163c29a8d95099a136427184e7121e241c47b8beb0e5e1c3c3b1891f16f6203c5218bb90762246a5dcc3b7185618ec62189268ec7241c5dc87631236174461486e48ec7242c30a8595072616644158763153e2d9425080a9092e23425dcc90b120e185403a807300ee357c05b8c151772246a60ac5d1182a17442d38b65092e33ba614c293182b16b41c0887098230cfc00c4beb9b2a136448584cd09ce23dc271890717c6185404b80931726163c29a807300ee15b45f5891b072616644158a9f094202dc53288fe8ec720ac54f876309412fae4998907121e01d403b8c2b0c76249c34d89230cc6338448f8cdd09260f520e9cb9300ea01cc03b81d297c72e4c3854387870e105c24a87b288d711ac4874bdd8c2e2f225e6c29d013e22ea5c5cb7312650806157820105512cd63688a79948e1672489c61514f922261c4849d12151ff609782f68f6f1cec1f44785966a127a30ec6d1125511ae2a2883488c704dc3fe846a883f119c1c986a71bb216621f4c097012a185430e8c14876702540498b8a876313642718c571216241c1db83930962166456a880a81eb03d439041d38e5e20d20e4c2a3111106661ba8339065503d62a4883481ab142c61940b387d2247c1ce890714f2034407a81990baa23ec20f86d910b21dfc0598c111b2d02ce07a8a7901a20fa448f81990baa23ec20f86d9109e215c3fa87bd0b9e249c1ce8907116a024c048808700ea01cc43c8077076202a404d811511ee035401d81f507661edc3c2875d1abe072405980b70f02074c4858271122612ac3ba838908c634523d3c48918610ece1f4891f01ea066453c80d10baa23ec20f86d9109e30441d943b181ea29e406883e9123e06642ea88fb083e1b6442788511522173c493839d120e0ec407a8a7901a20fa448f81990baa23ec20f86d910a22b5c45a8093012201d4039805710f201dc37a892307661e146af8d630eba0264069828d11ee1bbc17d8115106a24bc067851d1add1e160688aad06662e220e4c26f039207da1d9ca7901a20fa448f80f50332175447d83b3083f024c0488bdc87670e7448383e9123e03d40cc85cf124e07d454785d511f629e445a80870db2215c3de83b301aa)) (q (ReplayFast.packedGroup 6 0x1d403980a312361b3c1ed85ff0372357c368885115ae08140fe819511a224cc435890314be2dcc497486b86920a9a396c8630146246c2f3880d121e247c03a807300ee21ac4688933149a357c36b885115ae16bc0ca88c514d624bc3968bbd17ae2d1a535ca5f12062824534c2fb0f992936051891b10c628ae03a807300ee16bc489c1b317c5234606989170a721b64611884e90d723ec051891b00ea0ac415a88ff13f616bc48181b303d20a9c19f8c6090cf039c15f82aa8197004406548638146246c30a86450ecd1eb63348d6c8f3722ec5e6801116a1006e3cd890b095a23ec03b807500e6357c5ff80d3181a02dc01d80ff01a2306c1638ae90036240a3b3c199125d1cbe0d687a68887028c48d807500b218ec3068d6f0b5e063c1888224887f1cc418883b283332e5448580d3122e142c03a807300ee06644958b2d10ce1c0c37886f3106a0bec49189030ece29aa1f4ca4d08010666051891b0332354c493419983320fa4483419983320b4c051891b0bd21b9439b8a6a87d3034c48b8b9512162034487850b08ce0fa440e884717e6134435385351266197c39743e981a6245c233819907d223ec406890f05a62e54485850b116a021c43c8c5b162e127c40780a905360bec381886910d621244108bb10d4e2fcc2bd827104aa110c29d81370ec9066621f87ad05621bf437789330e6e06623dbc0d1173d1eb6495886301a6245c5ca890b0a161bcc381890305f62e3a3c1c0a31236025404885d516cd10fe21f892b183629aa21fc43f01a6245c5ca890b0a1601d403980770dde1bc436a8933124620d44288ab30e060bec3b3c33905e2088c53f472f8e6e1c8232dc32b06d90fa6051891b0bd6025404883e88cab031c16a829c8c3b0af414c42098146246c2ea8095012206b410443e983722e82051cc3b01450c9e0c781be81472e2449983270e62028a06acadb07fd028e05188f7058a0fa44978621171224cc04a80930caa0ce41b682fb0c3a214455980d50e05195632a8b8912660254049805900ae0cac19f836c8cab24bc05188f7171224cc168843f067219521f4c327171224cc39d8926864f24ac5c4893307d224bc19381d1087f1bcc4814327971224cc03b807500e6357c5f0892f014623dc0cc82db11f60c9c5534199812a024c02c805703320dda193cad5064e301a1f4c92b00ee01d4039843f1abe196c47d85950f061c2c30a83e88cb7028c47b82c90cb51b7e548849c8d8f075c153465b97122e2a21fcb89126616543c1860087d32e244998be11c510c9e5c489330c420fa449340a3814628ec42b86d1087d074618583b2816b0ce439140af87b20ffa051cb950b2a02d43c180a3124e2e2449980b514d2025c0488327120e07442cd8599015e0e2420385f311f6301c30088fe83a32e240e88932864f242c0518927171224cc05a8b8303a318545de40b59216028c4938b89126624bc05a873307d207442f78b9083a32e244998595012e0254365867716a902d648580a3124e2e24499892b0f6e034c48b86d110a22acc548850b010e21e42cd85990e060e5411986f3093e2e1c05a830681470744051892f0c422b245c489330e6e24ac368885115660c9c38186f305f6240c5c688fb034227ec47f4327814624bc06ac0d301aa245a0e8c0a3125e034c48b807500e601dc61d892b0da2214455981d10a160c9a0e8c621171224cc38186f312060bec1d9417783a216e2051cb89126616543c1817712561cac38580a30c2a2e24499807500e601dc6af8c070b3623ec0ca82cb012a024437286e70ece081a051cb89126616543c1872b0e161a845c48933014603c42ca82c115b21b9432d8a630ece17ec5a884dd1455196e25d8bd282ef2e244998be702ed18063988af882ef2e540bb438d8f1a07420bbc07500e601dc485838d0cbe18046af81770c2a196a0bbc0a3123e034c48b86d110ae290c2db884917061a9c354846104a205da32dc6d110a22b5c54885950f062f3c05b8b9b0b2e0a42300c38d0cbe2e2449985950f060a1448980a3123e034c48b86d110ae290c2da83af0b6e242c42486cf01e2025c048859b1706166435386a91082241c1c4838f08c208b40f681a507fe1eb427787e5095a0ef21c6cb8907073914499417781a6245c368885115ae02dc1438859159a2a4445a808710f2301c2cd81a31a7e0e343b881770e5d03d603b838507b1028e0788383120e1b1c051892b0c02178447d82b90daa214456a865b01ea1b7c46840f58706241c30085c101e923460698097012217341ff88d109dd28ae008818d117523460f287a78922123c3d946df8b2a016c607465b8b7e16f459f4601814624ac3638383120e2e2449980f10b2a025c0488bcb0cb619f434389270f4e248a051cb650706241c3638b891266028c34386df0152180447f859501ea079416088d081470e0c483860111fe2d942ee85c70b2a079455e82c101462342300cb891266310c5c489330c021a1c363890b0706241c07885950d9e0adc32d85e111f6068436a885115ae2fd232dc0d3012e024402d85c515c60f1c27783ab080d1806363890b016e0e0c4838b891266165404b809112461b7c49582b70c0223ec2f0865b124e1e9e36a861710a22b542cc8b33174d1b7e2ca80970122016c5fb85dd121e1b7c5f584068c030acc1c18601120d) (ReplayFast.packedGroup 6 0x243c29c80b30dde1c5c277892f065a0b44190836c83a3006c483893300ee01d403983f7073a2e1202dc92b0036241c051891b01a62034487805b126602cc0e883a3073e242c15184ef0f660b4436a81b3164a08220e8c0a3123616a43b38d0c80b724ac40680a31236006c48380d3012e0254049809100b2016c0e884070b52218c3b386590c020c845ce873109de0b441bb41d182b618044978aa903a1056e051891b0036241c1d1838901a6015c02d815b0a650a8e495890f01a6245c049809101661b54277884f05a202f458a87b7022509c6054829a83a3066430a801b120e028c48d85a903a20e8c48542098146246c2d68da9053907be051891b0036241c07ccc390582233407c8c1883a3028c48d80d3122e066428588bc81f300440d988ba81570ed4500401b81f2006c3b38af6803702ac051891b012e025400d85e30e9a1b3200dc0ab0546249c00d8923022a094c49741158c32066200dc01b01f2045402d83db074e01dc03a81ef0d3a028c48d807703a107be00d805b07b604541d380a3123602ac2e885ab03de0822129c7430e150826051891b0ba21ecc242838283df006c02d83db022a122c1d341158702006a07ccc1b0157006c1c480a31236034c48b8077125603e408a892f033218540f780ab124e119c30c89230da2215c3fa83e1090a243c1db891f0d0e074624388c0815702ac47f8115125e066430a80f9012e025439d86c903a219dc65241ef80360f6c02d8381074d045607c8115125503e6495893303de24cc05588ff01f2249c10483211ccd082662e893281f324ac0698917015623fc23386d110b2208407c8c5d0146246c1908d6f1a1903e606989170a0e134462b40ab92560a14055892f022a24cc0f78209124e03e43684209925e028c48d80d3012e025403a80770e8e1b2436685e70b9e1e2434f8903062229c207cc92f022a24cc0f780d300360f6c03a805900b6343407c865f0cca18344fe891f074e2e74388831112060894104878881f3034c48b801b0712215c3fa846707ce2164410884f151e21244978115126622d4043807500e601dc356883518aa14e40fa8b6f0e2e15e46bc80f904a6057c3bd41ef81a6245c30a88630ece249c49184670da2198c43e41158146246c069891700360e245f3815b14fa218c2d08115124e197c23386d910ae1fd41f083af0ece248c33085c5123d056e2838b9d0daa30b4485411581a6245c30a8863124e119c6ef40ab9256066400d83890dfe30ca01dc0ab051d006e01d80a31236016402d85a90c2a218c3b389271246196400d892b11a2045448f80a3123600ec2d48863124e006c49580d3122e119c30a85ad0da2215c42486a70cbe171c0c68ae719dd0456051891b007616a44318927003624ac069891708ce1d9c49186150cc231dc353401b81a6245c051891b007616a4431892700b2016c3b38659124618542d6815b121e01d403b8485022a1a640f78271126633e43d388470366006a138c72b142a12dc37141ef921e028c397891a822b056c487803b022a2d9402c805b0146246c2d488630ece19642d6807500ee33bc0c685c90b8e1a6c39584b90dc5045602c805b0146246c01d85a910c604520adc03b07b6028c48d80d300b2016c256815b123e16a44318767124619640f78387174a1cac13886e3163e13b21c3c3db007612b40ad891f0146246c2d681ef07062d94677438380ee00540c683d50b9107be06989170146246c01d85a910c6249c233815b123e0f6c0f742718146246c2d68077091612241ea87b3031a17220f7c863124e24ac30a84ad00ee1b4442b88490d4e197c2e2838507a9056e01d80a31236034c48b85a90c2a218c3b389271246119c330882f194500ee051891b070624ac2f1803b1456016402d81158ece299432c403b870624ac406890f0146246c2f189270bd623ec2e8891f02b624cc03a805900ee016c01d85af0ece196434c872b173100ee051891b0bc6249c2f585d1123e0edc2d188c500762974651892317aa183201dc0d3122e028c48d85d1123e0edc2f189270bd623ec03b807500e6168c02c81bd0022231423380930122015c3f783e5007623dc0f788370efe12d40688835090e033c08986e1022907be0698917076e119c3f783e51086328c491860d0cbe3524356415b876e034c48b8467116a021c43c85390cca2c6c40c88430fde35e42bc86ad0d4e0f941f0826f04e2108c01d81ef144616ec3d28a4302b621cc38b438381a6203448783db0146246c367872d0baa173c49383830b46244c4918387126602cc5ca84ea870f01dc02d86870c1a182c0c783869227065447d80d3122e119c1ed807500e6016403b89131abe06f415a8cdb002a0634428885707aa2b5c42486f51266173432f86a70c3224bc3988db70e19244e051891b00ea01cc03b891287071cb4051891b0baa23ec2e7892700b2016c2d786150ece248c32c838311fe234663b80d3122e119c3538cf90cbe24cc300873117ae1c821c1c0d3122e119c15a8ddf0cbe198c1c1472d901a243c051891b123e1cb449388d1141e297465189230b5e1d9e051891b0c2a18ec3b348d181a6245c39686cf07b617fc48f880d121e028c48d81b903fa0814368884f11a2293449985391845293604a809300b2015c5f3865b867e21ac32d48d1901a243c48f872d00ee))) (q (q (ReplayFast.packedGroup 6 0x22ba455c01b1155229e00d88a69147006c451489f8036227a44dc01b1135225e00d8896808b006c02240478036011a487c01b144901a600d80689123006c448488f8036223a445c01b1115242e145828f0b3a04f42118778920f068c2cd82370515240e00d80750016003c00680390b950b261648be891ff1224245829d035600d247dc247038523de00d800f1aad202600d855b0aba202246ac72306520aba468c01b14321962189c01b0625233606182d105350ff600d85dd08020ff427480448d67006c447860c800f1acc00345278036003c6ac439d80360aac2e4839d0b8d117e0b98c84876b0ed422f83e4823b047425a45238036148c29380689183222445ec495092622d643086ef109922264e1887d8dde270243cc9f10dde27ca439c6110c160994112486380360034005800f0fb11e463c88794906f006c3a18a4e8eff20dc3bf853916f5008e16e874d0045215600a8411044d210e07582ae905f06b465648198d261ca2406c39307c11fa62e985c6870717cc1c14591830a16423d9c6830e411e9e2f986cc8f4b0d0c1a08d5e8f0709fc1bb477b85c232223b3c78912b1160e00d85830306281c36441d983b2082a3aec1e70b8d1d5e16382a68e5f10541ea472d87260edc3f446ff92f206844a646d980c614ca34fc97f0c4225e234bc01b00162a921f8cd5d13690fb61f683f108751a5622384270901196e0ed82a68c330b2c2ddc2f9032207a2264c34f099116c62af84d18d1a1c82264c68f0e45126e1db839308ce04745bd444384d61a6221fc01b001a003c005886087d3100c202842f07550ece30a860b11c50e760b78a24870f010c107438380860832194c26900eb006c03a42a38036158465e800d001607be01b8035055d074600d814500d1066634a80830d2d056e2978cc8803f007c264411580620ca207ac08b0ef5034e44e8cf68167116465340af8d0e1732051c2c31c65025e1308d3c812b063c2d8409380360034005800f0fd502465a080868013029400440878036002c007800d11ad01de00d885480eb003452240738a16016e61686d880b327e45cf89b080af0c44387401b8146246c00d890700ae24ac2f4805912662a043a18c5c80b3310c02bcc330146246c00d890700ae23ec2f68095012201644978087124e01cc1588be7041a24cc0e381df123e016c368407380ae23ec051891b0036241c2f68059125e021c493809501221e0c161891f16e6083436c8933038e016e42b8665148616da02cc05900ee01d4039805b1abe1bcc48180a31236006c48385ed012a02441618b8d015e083a02cc0d3122e142c03b807500e6016c6af86d110a22a4424c80a31236006c48385ed012e025404882b1056e083447b81df0eae134c07a83e880af015c02c892f01a6245c0cc86150126242c28580a3123616a41c48c2d00ee01d4039805b19b6357a049c01b120e028c579891a80b3015c043892700b2024c48140af832a29a2049c07700ea01cc02d8d5f056a07ac04980af0ece1be449140af8146246c2d4815b14f9024e02d80d30f11021e04b809510c61d1c3664059887e24cc188805700ee01d4039805b1abe0ad436988511522016468680a31236006c48387671ade16a417f850711110166350893300ae07ac02d80a3123601d403b869d0dea248c3b3849a80af01dc03a81eb0036241c051891b0bca174c02b89330d3a315c051891b0036241c02d86f50166248c1fb876711a9015e02b80a31236006c48385e5124e01dc03a807300b6357c15a85d30da6214456b81eb010e21e419f82c511ee01644978199022a18a463c86f30c4e248c481877901260d94178822303d20abc62287a701dd024e051891b0036241c03b807500e6016c6af82b50ba6247c36988571486214456b8a91116a21e41d9872305f6197c6e487050eba16d41bd83b91736243c242890a80b30cfc051891b0036241c2e985e500ea01dc610873117ae1c2c39187670d31015e051891b0036241c2e981eb00b60254049807500b2015c05781e903a22dcc32d41d18146246c00d89070bca016c06981eb0d9e1e24481833301a60254049836d18c60dd2057c0a31236006c48385e5124e01dc03a807300b6357c15a85d30da6213c58a88571486004400a80af03a2242c1d1848501de07bc49181150dea2e2c49741ef8146246c3b385af031a0aaa0e8c0a31236006c483807700ea01cc02d8d5f056a174c36988511522203424c80d300ee01d4039805b1abe1b3c00d8907012e02441ec84ef01de301460f40af802a004448f805b0036241c06989170126024402b80af1216033c3ab81d10226134c068890f173e24cc19f82a7038e2eac72340af8036241c051891b012e024403b83a3090a137c05741d180b6006c48380930122015c24c80cf0eae044c2698d2e81f3034461e405b854603440f7892b00b623ec0e8890f01f230f2151c9fb12062bbc630405b80b60ac400d89070146246c04a8091037217b410741d183de24ac02d801b120e0ae447b84d317dd03e606989170a720a8c499405b8146246c00d890701f2016c49586d9109e2a3c0e882a393f60aec4818b730de624ba104c2bb067e0a9a0e8c92b0146246c00d89070ba6179403a807712661a740e882090dea1bbc491892f173a110a104c91f124e24cc332892b01a6245c04a8093101a) (ReplayFast.packedGroup 6 0xe846ac8ca3087d35660b98d578de6218a1b0cc711a7e32a411483890926350c1fb83f5074217a4260849519462194430807d10ba30bc28583611ba1350e1bf8d43074d34fe1148c71090e34fa6a7cd5b12d9352e4fb8d498dde27d269fcb6918fa34fc6798b69001e0eac6a1c06710e534fe135860a98e30ccc6388ca49a7b27b44c989f313ca21fc4d94d3b93da1bc44fc4d39930a1bcc4fc4d3197121bdc4314d2f8d36021a1bfc42906fe0e9a616cc85057610a414e8c2d0a09348e4c08d198dee27da687cd411305343637b89729a0b124c24a8cff90c2219442f8c1910b933e63c4898499ef10641bf807c8dff1bfc4ac4c7b8e9a29ea1bec3eb06fa0f5255fc98d18f6277a523c83f0fc21b445238abe99e7124c24a807c99df27dc59e8cd499af335c672c6f719c31bd44be4cd79b32261266ac9dd13da1ddc4f94ccf832a081a616c0a11859329665289830df227aa5fbcbf713e93326249849500f50eb61fa842f0759329e1f5837d0751238e4718ca713b508a62438228997b08740c94cb986960d340064ca793d6185c4f84c79868a0032611cc39184508a61148ca70b4a31e420c8ca9067a0032659c98112e2390c49c4ca984d6098c3064ca784522da463e833b001931fe3a4870a98f331e463ec17302d6141263cc00d00ee098c0c94c5d86a20d3c0064c1f983e1e244754c2d828a04c260fc789130508a62438015071231e42d282290812104c22384511b220e9c1fb833f194630b25ffc73d0b111dfe08b81190296033a2abc50b17fd08a663c85a50666020400a8011067e31fc1148d9100ca04c428285570a8e116430582530bd2178c477877e84530ccc63c8083067e16941c48c7d18ba151c22c860b04520e8460f8ca3913e1c42642caa514bf0aec14c4229802a0e9c52f822898bb020400a8011071214140988065028e050c1d383f707ea162c3888c5d190323bc37b898298ff16940418015191a174c0f283a70453064c033822898fb0204199833f18f2005400883890bca226c1d3806500ce04c4282854708b2248c60f4c7b96f626b263cc3330102005400883ab16d20ea403283f7026231b463c850508b2182c53d874311de308a606cc0d133131e6199808116d2004400a83ab00ca04c463683890a0a151c22c860b183e31c638883590e1531b62ad850498cb06844a84c6385a237a2630c6f513d1317e39c858898bb27dc4fc89a51832274262dc6ef13c5315e4fc89f712ae27745ae8e2b12d9315614c829f057e03323bfc9910efe27c2607c9f9136214e44e749a9981e26a2626c9c70a7226aa624c9f3135e14e44e54c43876e26b23bfc9f9136227ac4e789e30efe328a61dc9e1076e263a61cc6ef18671bc44f64c2d86c2307e60f8c2393f21bd44f54c1f97ee1b444288a910dde306e4e88cd3134930662858c2e98232d340cc845a86c316241b0858a981f14e44e24c0d8a162712602c299053e0b540664bff985e2fde37889e897df1bc44d64beb8b82064a5f4c31b00d12f9e1f9842f074d2f8e15882aa924701a4207892297c305bc0b482f897b30194033832a97af06e416782a091471d246d988a2971300345c44bd58c422f225e9c277179b0cec1ba4bcb912e0c8c2908519116e0ccc096836f06e60b140c34aa780d22a9455341d9835607625cac1ad10e111ae42487f50d4e11ac1f04b5b836a0a8248fc13701e91f3e2ea85c68e3b15842af80748983125403c445f82da0be422f823d044d00962af87cf0e3a1c6415181e7055e00942608caa8f9f2e542af85610f9e03ac005834f11a91f3e5cc8b950ab21584349891f16b61f3a5cac491168e2f2c3948b9515be123c01b82ae97970d3c1a8871b16b6021c247807c974f29f4387832514312e960738ba3858a0ab25d0c277040d2e560768b1e804b00941578843163e2e5401a402586a200925c5cb8517152e7619485c8972b0f442e64b9186660bca5c7c89f0e252e361ce8444971705cc22c826b1713002c007884c970b11640b9826b00192dce19e807705760cec34b82aa96cf1a2c344869696cb1eac3bc4b13857a2c4a5adc1e5001a1a4464a4b55801e002c006886e96830c7c0c34b3f8d1a1ca232dc2bd0cb52cce1208282965b06cc14e4b2383ce0d3c1534b1f8d221a4c34b4b1b8092046258bc25d05052b8e21c874315c60dcc0a7806915ef08fc1784ae388720914034814905e52b6e1628ae895a7176c5694aa997b21b42553c0c305352a9618f831d00d12a8e2078068953b184c464809695330c6463e4a938df225d2546c76b03ae00da53fc34f103129de0d685ac94eb1d0c296421f843e0032535c1910452020c65685cd0b8e174c1ea4a658d261c8a52fc1e503ae17fa527c2f702d604ca526c30f061a01a2048c5d3012129263888a4586360c640344a338e1e1c2c18d8a18945b1a4439484550b9928ae10b82f08037006c5ad4a2780362c8a18ac01b062910de00d8436833f006c0cf400580360012512c01b1549286600d8aa2942b006c54e4a1180362a62296c01b0a59283e00d8a92940f006c54649fb803629da499c01b149d24be00d8a489257006c5194927803628b2491c01b144d003600d800c8017006c005400f8036003a48fc01b1979246e00d8a188c8f006c323491780362842489c01b140d1f2600d87c89167006c45948af8036)) (q (ReplayFast.packedGroup 6 0x4aa10fcd3d13ed04ae0b48504803b121c53c801d0bca02cc1bf8d430c1618440c88679043e04ac18082ae82c7152c28281630b1d03de13a824c803b03dc00e831d8166121c646837f1a8629f43088adf02560c060b88504827f25dc29c897281ef050c00e805d890e20b200ec31d028629e42d28389074617b41d08c851ac6343c691801d0f1225dc2858d86803b17b41d085a5190a0e8c6b185d307ea0fe41fb80b3071229ac25f85350a8a151c6d386d1185e21444278b37027e144456b8b15003a02a46aa8d7d096212cc0688301056203dc08b82ad1066078402e4301990226144b6830112b512fe1fa83f714d60e842d280b31b6612342c5818306d601a41268219092a01f425f495b926226144f2896d12ae0ee4674482d86fe0e9c6a1860b0c22379c03280111bd2020434e431d94f202cc18e85d312b62a9415d8429054e16fc305431d828629e4059882d063a0e241d185ed07422a946b187891a46343c4a6897712b20ad4039482d816620b418ec5ff063a256e5ec895a863b2a9418e8429158b1844439819116c120b624683f707ea29ac0598495105a2b1425fcdc1097e2512535c54b1cf9256e24383a687c3277c4c68ce718860f820a1ca791ab2050a4a2c2af00ea37dc01b493d8e52106428242318d5a08c4353414394f202cc0a1855d1bf229ac24387250e7a29e42d283891bd617b41d08c8508d224f44a289f4927b1b444288a91190a11a46f286d110a22a444ad8e03132e2e6c49e4e0399a6380637989709bd702cc1bf8deb0c21256e4ad8cd312bd29ae2ae807f01021694243848d092a1ca403c86990ba616fc1d3819300ce29aa6fcc55d016621b20a1c4870285321e33b872691b70b0c46d4a25828e321a0a1ca790b4a02cc6fc8549092a1ca46f881430a0a114c1948a24828704c40328143074e0fdc1fa858a9bf302cc1c48495194a282c60c868f1b96332260cc8f7001a374421f8c1910c937de0f082ae9beb272450f89c69be332b4664456782a2159a6e2c0b7166d32ce297891494fb0dfc6a18de7001929e66e28da9090e1254385871116d229f403c8a790c22064452c4bbd996625625b2cb65034904fe59b813f185d29f624383ab00ce01945b484951b8a36a453c860b0c2237a44394a799b8a36a438587491b8a121c6d48495075601941d483f70e161c442468a79071229f4190836506d22ef40678c89151929f66e28da914f937be06882009bb7021c65588d699df027c01a4bbd8e2233bc1908bbc9b8b29e40598389194a121c24a8b5707560ea41d68b6900ca019c1fb860b0c22379c43981911bd237142a58dda9b8b02046e2869d0aba37aa6efc50b138d371624686870bc2377c6e28deb825614126f4c131043e11642824de78c1609943084c1d887e1bbc5c44b3d967a002c21f800d0fc2307400b4de5934625ac5cd89468e3301fc34e469f8e061bcc34f42619882323400c855d0e3202bc3068261010d377e68787891a4625e44a686ff12b21a7c2cf82b51515376e282858b02c604c26ecc1b5053110662298418977b1e246704a79977a02cc1c48487092a2d5c1d583a916d2019c2f9860b0c221af443986770d7619e40c7821f14f2152c6d94a7994f20aec1ba817d117529e63c4898112f2253437f8959056a29e26ebc2b10559372e10f860c9b8f0864308412b82d204ac157819100f129e653c86d2928b27344d0850b128928960058a25055d2ef65de8cd69b8b0abc15382bf156d370615482a7006a078434b4db7877212c26dac697055136ce1fb83f50b112ef60598389090e21b45ab8bbd148e1a1439d87229b5706844b54da98a3a2d5a523c55b0aba291a28ac5490e72162428a8b56981b27644cc8c0d185d36866d086650cc6277a6d0c9e10cda279a4f7c2d3053522f62a3845a8a830d142a0477785de22f44cc899f0eee267245ec2ef117a30bc4f4877713dd367e10d86109917156c3468c8a81670ccc0594c719952086c306861108261a725f1c897063227ea54acc2f10c902ce059843518e216942498d9f17c62a546388ca90b4a02cc21a8389090e13e45ac860b0c22174c2f685e50d3a33cc10c80690a3636826d3cd0d136536862838c851b0d2f8e63885a5016610d42498be31b3f121c6c84d9b8de626025f1c493090e2a5465480b30a0e0e2424a84f90c161a341a88c5d06521a5c47b8be300b6219254ac0b309ea2a526cbc743114d365628d80689a631b444fb4a95892634c24a2c98112d20c044d08953128a25a405b82b31529362e61789a29abb054c6ae4d31890e31c40598b5907d60fd42e985e5067e34c26c3cd230f1235b661789709a63066419d833d09f234c26b1c9710dee2692698c45b1a6135760aa829e9ab31cc445345918e7a164269fc2bf0539326e10c8c9b001931c62438c70948f10fc404800f001a002c5234c7185d202ca45ec999185e2762177c82b14762a7c42b86d1093a2682174c49316ad08a64d18c2f13e902ce63880b305de08a46b7831906360ba403484290c210d86377843e84530d8411488bc97170c4c14f42ef890e0bba1b0c34901650bbe0598c7104522da463e849505de0d84305871f171611640078d3f0c220ba43884d3f8dde21824fec5ef0bba1a721b0c26b13fa01ea177c50505de1842059c48718e234fc654822906c205cc059800f1a86) (ReplayFast.packedGroup 6 0x9840a1825d10be21942ab886080bb125405981ef00ba17542e7801d090e094c1fb837f091a13ac25a83a700ce13c45f385a5092a02cc5a6825d06fa020c2a3828305da387a02ec495016607bc00e85a504a60fdc2438be706fe123427584b500ba0b643a88c9280bb121c1bf801d091a0f5c05985ff03a2151c02e8c1084a7125405981ef04a6106424385d306fe169400e80b3169a097461143e19886267a176c3e10a0a116c1768bea87c316fc22c819305da141212ec76d04ba31645168cbc84bb0f8417c81930a0216fc39442538b4a1254059825309fe07bc00e848706fe12d41d3842f091a162c3a88c930a8e09722c5c48706fe007425a83a7085e12341eb85ff03a2151c2c4873d182113fe20c8495090e0e2467f848d090e1064129837f003a0e245a684ff184610642438c1889ff2fdc368885110ae2a443fa851112b62fbc27f899b133e21fc4c344ff8da221445488c2f19a6310c53c887f13151066618801c84a7121c00e83a11492007405983a104a612541c48cff083213fc5a68c2289ff140c17982f9047a0c3c0344419883213fc2808b4d05e60f8417c441994aa1064282812700d20c345154253892a02cc0f783a1003a02cc12985470a96265a129c3f5003a02cc2c5858906d2060c1294419883215fe28183b184460be208ec48702390a4e1858c6284a728ac034411d803a02cc08e843516ae2d6418982f3025e094a08ec0b3023a0fdc1d4848d0b4a0a4c27584ed0dc20a740848ac0852704741fb83a90b4a125414986e109ce22ea149c0b3023a0fdc1d485a50525044614f811105310b662a3857f04b90a4e24684f11a7e0afc08482a883a300340ea8cbc823b007405981d1092a2bec1c4811d07560ea41d68ca700ca0a4c2f785dd0762167c18582f1031e0b6249ec50b13391db6096855d1279167e43287e1002e218442f86211536334a1d8c49515f60c7425a88b5169a066445e8c1d043a392a149c11d0756019c0328ca70752007405981d1092a2bec14985d90bc21db41d88753116a2d342cf830b05e20874141836f06e60b440c3459f810201fc096869b05f206442e643b1823a0ea414985d9003a2bec3b683ab00ca329c0598495071209845fb88e30da22cf442883b115aa06542cf476d823a0a4c1d5806700ca007405984950eda0c2c17889a100f6089a4d0c30b05e212540c783b0932f003410e8a4a8edb007405981d1096a123424a8c8d169a00dc3b64293823a00741d480b3132e17cc24a83ab00ce019414983b084bb003465e8cad04ba1b22177cb3d0b3a2cd417789a113ea142c4e64b3d981a276a4cbc11d0756019400e8afb092a0e242fc8997035612541d8499790ba01ec03e87eb80f22cf23b6cdc1055e0afc53e4293837e2e4c0c782f105260a9a25ac12d0a961412250c54917fd047600e80b303a212542d28b8b0bc617442f48d9100ca10bc16c8c1f15f60e24246876d02390f86176821d127a31b4616411d95820b046e780d1053a071c05483e113c627c44d88991023a273a1f0cbef07c2266c4cb899f130e047623383b702390f8625087ff100a297458a87f5096a30ec6fa86f107c11db624a8b4d0c22219441187eb002e218442f886f05da142c28285350ed9307e24a831d0f3612341eb831d033222f424a8c1f0a96339a62fccc9044d307e18e848d07ae066445e84950a0a162409686dd1b812e2e2d2801d092a2e2c2e98c1e86fb12342d2837d18bd32f665e800c98bf376c6f88d2e985b15740064b8b8b4a007424a8b8b0bca307e1d38065076130662f283a7085e307c60c43b1861637341d84c199bf2007424a80b307123414436855b0a02294c60c4c1f8a92317a491c67712452e2e00e80b3092a094c60985fe8f372d3403e84298c16379c34e42538b4a0e8418982f3024e31520e8c42916d20c4c2d282f105e62e2c09781d10436085c67b401d803a20b43cd8da904a529f609580ee8f37121c3cd48f383ce0a9a3cdc82d14fa00741d485f50f36307c00e882d07520fdc6d8479b803a20b41d485dd0bea17bc1d58b5714fa02cc69e806705a62da45608dcf02562e4c616879b11e6182c6524d3d803a20b41d483f71c3120b6243882d003a17a45ac8252905b121c00e85e90ba2178c53e8b59105a3292673cdc1128a0b3455b4a7d803a339c53e85d10bba121c1d44ce7803a1cac243870b0e1a10d45ab8897048e36425ecc2c718a52b6636e872294fb121c059801d063a29f41d583a900ca019c1fb85ef0bea1cdc56c87250e462f642ae8e4906de0dcc16f818694fb007405985a50bc617a439b87250e4615742ad8df114fa1a62621c9f10a16272a53ccddf13c50b6614f829905b2033218ec7351c71007653c85a5003a0c7428e8b590bda310c28c851d0a0e0e246c384351909310e53c8d59063930d6378883e973723bc6874a6b85860dba18ec01d090e0c724adc9e3136227c44e78c3513210c761c4831d0d7b366c4fa431d8a0e35b43798d8a8287152402ec73d0e4900760a18cd700ba29e400e871112b60c7202eca7902860074388895b0d7a179c02e46bd8e161c444ad85ff0d7a121c1bf495b8742227a3cdcceb0f35041e1538107055d04c62828495026114464f589c919a6267225fc6f712fd0c0637b897c814b029401a401d803a329213ac98312ee142c4b8412b82e2))))) (q (q (q (ReplayFast.packedGroup 6 0x8a4212c4250b310bb61768d368a6711f43a885330c7236fa299c069030614ca3c0caa506662ed41788517843601a2265c637081e145c21d442390ae290c017885115aa2bd43de8ad70a6a180c35087a30dde25ac4d1825d056a1db471582590b3a197c337842309961e042a189b0805f00c401785b88f4723f415a8da2894b08142f38545094a1d1624689a8894b14643a284a48b13103c21d45458dde276a090c7a30eaa048404e44cb8ea211f426585450b1218e41d5479b87122ff4059432784760c9a315c3950c561662317c2b50c5e20ec3be80b9051d1db60d082b50da6214456a859d071e215c5218ad71c561c14483876c8f030ad43c08839120e18ba3b6c90b1b7a0a3a2f3c89b184515163a8847d099615146df83ab0b11162e5b982a8840b179c2c585a1114e1d243cd863b040a16bc3b6882d19f11db63ed87dc8bcf162c2d0876d0f3618ec2d785e7105a26040cf87eb0f11179e2d0858b0f3618ec2d7876d0bce20b60d681b710e6225c2078ca28bcf16842c5879b0c7616bc2f3876d033e1fac4628611081e328c28388970a3a08ac36884bf1ac6214442788590f122a4458a8821110e25644bb848d12e6127c5bc8539173e02e40ad47eb86421f760dd88971add1f6e123863b0366001420788728f37335c3b6c58b040a286409388b68bcf226c2c5c58b0bce34e236cc6150c52189c2d78a23035a06dc09a8aa310e51b260dc8a0f0b5d168e2d1863d06291a7630a8a3e8bcf162c64045a5856a0ae449b45a18b4202ca2c5c2051846155e31e84f51429146e15782a7058a29f227ac12706c329345c8421f8ab61eca102c01d06c208142d78557043e146c24984f5112e35bc18d8069081e12543cd44f5848e31c427a8d6e8a37179c35c88c50c19087e5f1870a840b08142c5851b0bda123410f451b86c200742d78557118a30c428d88968b3f146463f458d868e31e2102c01d0b5e16340d681fd040a124c24a8035055516361b0801d0b5e16340d88897186116362d78557118a06f412387fd09261bd441f458b91360d822abcafb0376225a1b0cc2306c2124c24a88c10f36088c209850307621834654869c8a83124c24a884c8a670eac1f5451b848e0ccc178405d861a316402e43eb8b1e0fec2c64361803a179c611836103960fac5c4854103960fac28d8b8889ff0b44553436198460fac0e585e7003a0d8427f85330a8316bc0d984c08a67072c1f584ff0a3716bc09688c50a3606f41a383b08a37091c17b44ff801623da1b0cc23003a13fc2d781b306c2130624984c086c30fac0e5836089ff308c2f285e7003a123436885af118a1066306865f10ae290c37784fe87f3221429943eb8cf638c21d5c5171b29072e20986790c15065e1998ba28317065c0e5818a85d3019c36c40f78a820bca00ec487003a121c05985d30aad0076174801c8167007421a84870166124c1d540b38166124c41640b38b4a121c00e843507d602cc00e80f7112e0eb627d8de081ef03dc24383f9003a10d405983890832146c1d685328a37146c27a80688833141c20c83f58e7a2d1a07bc5a5090e007421a80f707d7124c6c840f7803a10d405980f700d20eb6093815505e503de2c583f9003a02cc2cf83eb07ea13d40cc80f709f2116a07bc0b3003a167c1cf8063090e169421a85070712125407b86c9025a0eb403c46c991ee003454a459f890e155e00e84350aad162e243801d086a17942abc493074d14564f48c2f133913fe4d889911612278a27acd9f09fa3782278c039006a130a275ca4d05e912d63a1892e89430c64528444b985e269220ccbf71b161b444288a910de214421fcc4f500390eb610b82f8803b124c00e421591c627c44f589911346276c10a89ce86fb24f44e442ef86160b4c178825b06dd03de52680f700d10bb60ca8c84842b198c20f40f7842a03da16cc44b08b21b22130c73310a507be01a80371bad074609682f88257115422c85cc823b32f40f1800c80bb085c0c9401d803a02cc243849503a22da40f7805d003a3284243805d03a20ea41fb8a7b090e01740e883a90bde098424a8143116a04741d580670bea071403280cf07f20fdc6538b69075a007405986dd0256123424a82ed06d2046c16c426180ba121c0e883a90bea17bc1d580670286047405983890fba0c740e28487092a09842cf41d1890e017424a801d016617a41bf81d103df2d340f741d180ba007465081d0825704ac15442d981de0aa20e8c05d090e050c05981d105b2308a176c2f318b214046088cbc85b3178c2d282618e6e1c94391855b195a1a620e8c49503dd050e2e885dd0751017600e8c31090e01745b4801d0166050c0e88261169a2302130c0b3003a01740a181d1184509766d5895483a3121c1d483f70756019c03283ad092a0e2428a886d124633fc2808a53148d050e0a1848700ba0ea41fb8ca716d20eb424a801d016617e40e8879b184507462438b69092a0e240e88b4d1bce322c3f5885c83a30e243b6825d090e09840e8855b0e4a2fdc471873d16fe2cf2130c487032a1284177425d892a30d44304143803a30c402e8487023a0ea42f085d916d2125400e83890286308c5a6885d102e1f8443080170fb61b443108d0910a1094e03d807d00f234ba0a1c05d023a121c1d58067075217840e28ca716d2125400e80b30712) (q (ReplayFast.packedGroup 6 0x27c1f582db008612343688857109e21245218a8f162a2bac0e386710c2e27244d68539173e1c5c06887da80370b24102816b0bf217dc04f83eb05b6010c114801b07f6137c1fb84d30da2215c4248a4315d6071c33886150a86227c28f85888a871b44427885714862bac0e3885115aa2bd442c8821162a150c38846718cca2f945e4454385b603c428388970456190c13d81a9040e21dc50e86710a861c0651486f712e1150e548866f0a8519c643787fd1a1919be29c8b9f093e15dc09b815a8a87217c3fe80d58dee25da00dc20502d617dc04f801b059208140b585f90bee010c06a86150a85035606a8711013d0356164820502d617e42fb809f07d60b6c02182290a3e225c321827b0da2214442b8ad514862bac06a81c70d2a1204103844d10ee183a164c16b040a17e42fb809f04520b24214c6f513cd0b26164801b913e006c28f840f003a10ec211c46d08510b261f582c90846134c3688c49135e215c61e86f7148603444bf85b70bcf071c0cb442385920fac4e582db0086108c447818102320344368884f162a1c02211c01d0e22147c44b827b0da2215c52185b70b6a071c1d7820707fe21dc34a8481089a183a164c3eb1396259c47288a5124a0f6c33786710592137c26986d1133e31244d78851109e108c56a8a91162a331c5cf87110c2a223c5e48599026a068c00f8a2301ae2802164c6710cde0fac4e582db0086179c388888f0302046406886d1109e2c545cf82c9135d179e472892507b6141c28e899f0da22144427885915222c5441085e701a21c065cf8d2a8bcf045c08c80a902ea128c2bb857b072a14fc50643eb85b6010c28c8749030a13945a283eb0a8e152c5e986968a8b147c38545438da21994428885715aa212452186a708ba0356332879b01a912be44787108453027c102816b0bf20b3c19082990356124c24a84f283971234485413b8a3e072c44b40fd88ee162204fc20502d617e46a580fd13ba27cc4fc809f13a204ec4b68d0703ab188428586d117aa21445488ab3093e0a24381413b93e627744fc8d4b059e2f540ca813a813f352c368816b01fa08144fc8d4b0bf217dc114896d0de6261404f894903aa341a04fc2db030a1394021811b0232027c683849918d6179c067422981fa27e410289dd02d627cc4288ad5159206542fc82cf02750756721870116f104ee3c588ee81fb352c368820502d617e407e848d10f21bbc4278a8f10ae290c4f18c0f136219945758b6f02761c5a07ec2050a8a316c0b582051a9617e437780fd0da227c43328857109e290c5478b1515d61c5c246817f096604ee19687a281fb121c6a580fd0da104860ea8ba081fb05ac3b686ef13e2199449688ed115a08146a585f707b617e40f5885110ae216442d8ad515222b5c4248a43159a1e6c5768aeb075e20e44b5848d02fe08a42a184af0772204c4a380b7056e2e1c07e80ff050e04ec02086f702421dba409c56f05b606142728043023604641ff80a9013e033c22e849f026a08c44094513902a144a41cc1c7075e27c433282cf091a20e4485c493092a2a3241cc4e5059e0614021811b07fe030c22e84770d5a01a4136883891ef088c0c948a78296053414d417f8dde26c20b5c89b02fe05ac69c487380d2072e0da8c8482d705fc102887302d6072c683416b892a05ac2498a4d109a18dc31741cb93f227744fb8b5d0396315a439c30b02fe27e40b58c32839717cc5c0899282d71254249884d0446305c17b816b024e244c0e5486182e6346a42ec00f1ba1214e5be80b7163a214241cc2cf036a081a416cb7b104505fe44d817e8fbb023c045857a8fb70cb40f847a381a2071c0f84781811e022448683b707c905fe0bf8d488c3b06d430e417f82fe308a0e5c1cb001a19ec6e5417f82fe320210cc6f312ed06a60d4821904991aee01e83e688330b6c0c2837682ff08140bf85f30832185424386d110a22b5437789db13222e0c4d1462f881e2d3220cc17f0be6123436888c1044610622fec4f91b3d05fe44d817e8aff15fc5a6417f9a92121c0bf45e7861e2e422c1ca4d06661aea265ca4d0d7505fe0bf889b18b505fe44d817e88471b4442c882110ae290c4288a910a0e30bc2ba841d0996108a293c00b0a4d132e337843d0b69108e2838897093e15dc2ba822b08c50bb635d8a9917d10976002871082ff08142a284a5084605fc12e8bf9196509763b6817f040a179c2fe8c810dde18e4368885115aa2a443cd8cc704ba0ac415a896b0f020ccc1858067182e06fc3c5425d90a22b5c56a86030d420974185878100ce18dc207847908762d3428381bf16ea02a460a425d915a25ac12e8c07120e18ba0bfc2050bce17f423e84cb05da0ad42c186ef08fa132c0bf896a85db179c10285fd08fa132c17685838a96151c64086ef087e1d44526867b04f20cd42c183728a671bbc49642ed840a1b4c42b87bd0bce17f417685330edb1bbc4d145338da6215c521802f10a22b5457a847d09961bbc0bf853312d6197c3b6431386261aee17982f1024e145a176c47d09960bb43d144239136108a31cc6f71ba5108e2118c5a899718dc00e84ca8847108c252c6ef12a9108e21186ef091a303a211c6d1040a17f423e84a50a6a179c4288ad50f36108c26586ef02ff1d4455285330d7619e433d843f02fe2eb2114c9a3072a) (ReplayFast.packedGroup 6 0x4d61a0813487d709ec1b6435f86820d0c1af835d001e002c03a800d0fc200cc00b8ccf17a90e3604f85f900360cfc16186c719e50df64d18b8712d5081619f8728813f027c10243698d0a0d04393409f80360da404f85e50ab215742ad85350da2213c58a88750d0a2d540058093001a003c41641e1855e01d40f08cc886d3006c436801b013e0da424685e50da2215c5218351069e087c3908b550016024c006800f0cbe2c2441143698e76006a04fc09f040b006c102886d06d22022102c33f003502ce3428722813f027c05989d511360df2059c01b0e7602cc44d801b090e123404f8205071a156c2ae86f106d210fa1c6c73b168d081636888591042213c58a885714861fd44288a9115aa1cec35089df124222844ce89ad13d627240b58511040a18ac24f83930be629bc4a8862d168e14d42bb84630ae90df637889da86d31a1443a422b923a1e044824229801a003c3f0420593aa277c4e4899d131a26b455f83b7072620342b8851482d70df44f5413586a210fa08fc34b124e01ea059c549168d027e013801a813b0d0c2ae8726804f19dc43a401b82d6006c10289e50bf207ac01389d1013a341c4f989ed0cc2277430b89f711e222c449886d110a2215c5ee8ad51522212452182e719aa1aa450f838f045a09cc0c487c30f8a1d543d08d031a8e069204ec01b004e274410289dd13ca05ac4f989f711e222c4498809f0dfa17dc1ed85f903d6180c114896d0456185444781351a0e1b44428885710b62f2456a88491486066c0d1859901660e541c78a2300aa1ed43e287e70df60b9c13986a90d5e199c65b811f013a035c1de817685cf290c42486690b6e0944354422b890e006c114896d13ee027c4d2822b129202dc15b82e712da25244d283138a0e2de2115c229004e081400d89f7013e05ac2fb85f9126608ac16d8043003a328c38880650b120da41fd84da85cf2f3c6a7422b93e6279444b822b13a226943688851152225b42838d4701e22164410884f162a215c5218ad513ba23c44588931093a127c1c780b9091a26cc53782c9198e02cc51187750a7607243aa8a01039f073c2db42c982b612ca0e4c6690d460b9c50041158436072450e884c807f02c400f4027840a006c4ee89e502d627cc4fb88f1116224c404f86fd0bee17e42b7851907d61d2457c8949091a25b44d982b70da6214442b884f10b22a4456b884914862c545668487134a02dc5c384c5050e009c4f686170cc2302c50f803f0d5205041288dc90229009e2b786fd004e18544478135007d006e102801b00a2006c102809f0592190444784f507ed0bb6116828a859308140b585f9013e006c4eb89d913a6199407e82c90da22144548884f151e0bb4189838c87ef1bdc4bc4313927e2584283851d170e2662176c32102761c4432087450e2e1bdc196831312f10b2600d820502d617e42fb809f13b203f44e989d70cca010c1648b2f111e060432083f70e2e1bdc19682ed12f10fde4d484d317d90b26102816b013e006c4eb89d901fa2714164838d8dee30c44bc42c981e22264283851d112e266411586d110a2213c42c8a91162a20843378d2881fb067c028c6f513a9009e3a48519003a03f45c7401b8036318400d809f0592006c04f802718620142059c59b003e1662013c01b013e009c028c6f71301006e00d80b30036027c1fb888f0dee25ec4458127172100fe15b86d310a22a4456a8bc70b32068c289401b840a05ac2fc85f707b608a400d83f70c2a19c42118429090e1b446d081eb0eb600fc2a1850d0b3d00fe42888570bfa2b544248a4300a2166c35486a715da2bac0cd8251087a00fc1c687fa8ce308140b585f90bee0f6c04f822907ee18540f5888f026a19c438086d10eb7199442888570bfa2b544248a4315ea166c2cc8d8d0d520844575819b034609443ad470182d608142fc81eb013e08a400d83f70c2a223c09a867112862df44288ad50b32121c30a89431792068c5be885115ae0adc47288a5124a223c09a86fd133e12fc1ca801f05c61df46e487d3061117f6332885110ae2b544248a4315ea166c2cc8d8d0d4e2bb40d1841d0bf9144e1ca801f00aa144c6a3467192ce258c47e8883033e257c3688bc910a2215c56a884914861aa46888aeb045a21045b245fd887a33d22a1c4230a86167e37a899c87ef006c114809f02d60fdc2cf84230852121c36886fd0dea215c6d088491b1a214456a8af515ae25044e4899d056e34442a1850d0dee390c4838e628a872de437a894088471bd44b243f7803a08140b585f707ee150c20784230b11150e04f8ca307ef006c114809f040a05ac2fc85070a3a147c44b86d110a22a4444f870107ee1bdc4ac8b8712710fde10d8a1d04f606a451481c910222de440b41c984361ff200dc01b18c2006c04f81c90593190444786f709ea26020e4c09f0dee260461880278bfa225a00dc20502d617e42fb809f0036009c059c6f513bd009e1f589c713c20b6c078802707f60fdc26986d1189a26ac428884f10b22a4458a882109660b2406880b30c82223c0c08c67028a1bdc1b0897a81671624651402787d6271c16d8043091a31344d586d1109e216458a8821004e02cc44781810391009e25980d1096204641d78175004d0b2644e85070a3a225c4cd822b0cdd006e00d82c90cca08140b585f90bee))) (q (q (ReplayFast.packedGroup 6 0xf7e169874f1b622dcc0e1c2a70b020f7c6da411b8e3615246a24085810a260408d8d18826b2ea424f411b810a046c4b489810576110c39886010642162414c4085823604d433880850d3219c441680858e36156c2ae873705a60cfc6e780851b6904d64ac8d450e36156c2ae87370f4a1c8c1948756823704644c08d1908861cc437c893313d104663d681350a9219bc3d681350a8e152c08c886312e636b44b783b7058e0cec27c41198f5a04d42a486a30f5a04d42a4882c819f1d3c2c3818505be139c37585f10092046c08c80df0d2e033c13c833b0acd008e16e81c30045072e16e81ca826b1eb409a897b09361bdc4f2449b8ab61574049873706821c8c34789df0df225ea09ac7ad026a126c2a2469991d6260a2a2c9850a8a20dc672449b826a1a8c41641358e6e15742ad88150a6a20e409a897312fe25dc43183410e461a3c34c82df194a365c629897909d2126c4b746998e6e0d04391868f050a329442a8d25030d04d640a855b0aba20e439b85350d3204d45aa83410e461a3c37c89ac826b0b7c39b81351b2e314c274880b10821f8442e484185be314c27488370e6e0d04391865f187e0edc37c898c8fc3002c007800d102e126c3f0413585be1cdc379813518a61c8c274865f187e0edc4c846998e6e15742ad8285108220dc6928caf10aa1a645cc48559b2e1cdc1a0872304be0dd41b982dd064607146f8484d8de626c2420c7370de610fc09a87230d1e329241cc73712e2208c1a087230d1e1be44ce4815913620544c188ef0ab615740598862905b1bcc6a046eb85be13a43754815850a20b43a68814905b156c2ae80b3058e0cfc6da40b3868202ca411c00b001e20b2059c7330165205e005800f001a208a405c9d7131e0e4c5bd8a2f102e202a416c00d10c9205e56a8ccc902b2ae43c4481388661202408c00d18ba37da406c27b036e0e1a3d6c71b13021bcc3d689f49007331c32d8a231a06347232dc6251bd9080632d82008df7123437d41638022058a22fc17308bd1c263848ca0863f0c7c46645f78d4217da3fec74911462d7c44f42d59b1a34820e1c7510385080616a820087f7221c1fd445f80fe117a384c70915c50a8e2af82a28ff70cf45b042ef866a0bba08fc68f023d0d7e2aa835e8bef16cc2fb47f185862f4a3f3c43911a10da639d83688fb70aec5a147d38106215225ec4bd156d1f0e1258a268f6b288c3ba8a01039e1d523d6c6f7184227da1c3c2db070d1e8e3ba8d330eaa14ec6db479b84220e623c0c63b0b55073e33481ce8eef0b9c69a471b8e361d0c3bb477b892621c23bbc021150104c628c81310e15107e30b841e88ff1b34362847e8edf1d3c557475b836610da376c4e90ef50b8627382e10dd902566f380950c211d1616086fa8b0f1d3c2738cde80bf0acc02f41c385020834107818d11f6070c1bb82490b0d1c6e2b78b9a8e33273c37789d08e03091c03446fb892a124c3b5851b11751b9e05081450199168621c84310d9900862d080208db31b9c08984ec8b13147c44b800504921c320b1c0eb16a104c65e085191a4a227c216843302c604c2010c0210b121a8e41b8cd68d2b31f40984685935a2e7c4e44671858212d43a18af908720c5412488968cdf279432ec6f712f5118e23189e28c5b0aa40718db4842b34ec37782148bff27c433289f88103020438c45fd887219722fbcda10cc227b22f2c07f067a07a46e745a18ade00822c4c0210b1215bc687459f939e26c44f8892d11da22b44c88393076e119c24d895b100614dc29d87f10fde2b5452e8a5b0b322c2411a87ac8453002c11445898dde008437989850adf1cdc5a345458e2a32022a1c4e71641146e0c680368a27277c37889e289f333646968a0289eb193c2a2409d87b20272010c02109ea2fdc610801a89eb00844c0801b09b6110e37989f48277225c27c86431b8d00fe05c803e815719440d885ae8043006c0558d590041027e0dc8e708043027c2fc84f50156006c3988d250e421c941ec80210886114c09840218e62121c28388970eee0c8c09d86d110a22a442898c090da221445488ad50df2259401089d5124223844ce88810b3514561a787288a2700844bc88c312fe24044b8897d12b222045ee44f58156136c00d40ed81da1a5a26dc73112651096210842488470afc07743d9810201fc34c435f8e7a2002055c01b07ea329421184db06be02ac2f6848700361a34347843f0b42027c24683d889b7121c1af80ab0bda108c00d868f0d1a168404f848d1aae0f661a88493092a11a41ec807909de01141ff8695090218f421885af031a146a055c01b06be027c2ff86d1109e2c54211868f0d1a123405589b113c610fc4c88c2506a237ba055c5a100361a34347809f0bfe197c37980ab02ae218a262c1b71a2d02ae3798dd5110e230c4bd897f120225bc368846710ae212452186ad0d4e16d42db82510db202aa211c20500350fee480830686bf0d7c5a3801a86bf006c39e835e840336d4071820086bf027c2fc801b06be197c38d86d110ae290c1fd842313c50fee04f848706be1b4442b884910a22acc5488ad50de625c413a869f1c7a197c4bc888712fe24044bb8971159234440ea838d84660c1a1afc38d00360fec04f838d06bd118e379897a887b04f4183435f8bf2006c1af87288847312c2db43fb8e52) (ReplayFast.packedGroup 6 0x64619986368287115422c85c4823b0f54655405d8d320be2014c023005204740e8874107ba005402e85d10286194c19981b105de293410b405d8e9e0054011825b0dca1b8c0c6819109c61dec1d4865300ba0d4c1ad824d05ee0eac174405d84b60634170805d07560712177c4091615085e17882f3042e0ba60938503161601a20e8c30d19e504760148023023a175c3a581d1002a123437184e307aa2f0a0e8c02305d20476014802307da074400a848d0e9e2aec21d85d10bba0f54224800d023a0bbc2a283f888930054008807f066e1a6c237443b8a861b8c27183d487f306340c785cd03c60bc20e8c1d107db008c1ee858d0ace149a1eec0290e822302174c5d705d100a61998028861b104c3448a5685d3124c24a80b284a7111c03b890f0b8d078e135869a805300a401181198bae1d3454040b3806e00e42e44029891a008c31b8495023200a40f180b31845089e1e583fc83c7020c17485d104b6078c3b485ab0b52063421a822707f1078e344892719ba0f3c46b40298c6e00a461141d1804612542498252805304640118637092a159c0e884f90afe00a42ee854a83a317442bf863d0995046601181190b0e17ec61141c584b63164526843b089a11242e241c388a6113c5e241198bf61254011849303c6094c08c8653038617742a181d10b861a6c12f8df104ca072c17885030616293418683ed038a0b7410641c38bf6078c08c86530926125424183d5038504660118493092a078c12985d107ba04620f1c5fb092a008c2b385270926008c664803911ae126c4fe81e28bf71d0c02b40b3991a02cc27c45bb934a264c4b689571292017c4ee4587892a1a24249892700f915fe24a85670052003c00680390935152e00781e28a8717242e282690d35070e0118253075211bc34d81cb038637c4093850305e210ec3804527924e1a2c006449b973a376a0f1c3d51bb61a2c60e41d18b8e078c0c881d112050f762ee8abd03ca0f72237c5cd1bb606440e843dd95be0a9c34d82cd07b902ce28f8a45112e1484447821b0165111e2e483290b8904661ea811910e10b86229844f0b89096e2e384570b91046628d85c88047027401185490e360d2418e410b869a0d2c3514023891a02746d68022819f096c1784023813a1b3c08c809d02161d2c011830b05a60a6c199830b140a0dc40c286e680470ccc085809d0046020c03f80cf058e16045744023821602743a58d5300460b1c2a18ae9054e00242dd421d8a8e152c10e40238e9617c401182e1008d0f7e4078764875b002417c421d9066149c11488171046017c6af41cb85f2070e24a821d0237124c03d410b813a1b3c085811982321c6c2a3854b07be046c4ac410b813a042c2a3854b0385052e0a5837683871d3c6d88333058e070a0ccc21b142a1842085c09d02161d3c0cc85fb1501066604e810b03961d3c2c384e71c1a17ea085c333013a06c419983ad03321254163810b054e2ba4249807903222f821d6c09d0e8215fc3a78495092622d419982c715021b1c2fd41b1875a0eaa085c49307ae125404e810b024e140c223849b117a11bc03483a7042e06c4178824b0b5d126e6e08945059a0022223c49319e62052085c495013a14146f082f918be08740c78191001a126c3bd82a7088e03bc0858e0a902b00d44a2480b8b5a09242d447418e82325a3f0c3490e491eb645088e112421d923d2c89911b224643b24769887219623a2cac913b919c616e874d17bd18de3a1870900ad18be0ed820c89031014201842f090118661658bbe813b123404e4545848e071217ac0e71671085601a8037055502ce17a8d9e813b1b3c042809d0e6e0ce439286190fc1027604e89b30d9e02143b4817e813b02743a686cf010a02cc04e889b0eda1b3c0428333058e0aa406882a7038e027410a874d150217bc50183b7131a1bd44c94215813a1b3c0428333099618dc31782c705520a9c3a68ab9150229ec24981e90bde01ec06f84ec813b1b3c042809d193e0c2c16982150e6e0ce46ce82ef06de080c5994215813a0b4c367808506161e943388c9f066615143a282f1042a3144193476d98b627922a2c2d306160a6c1998ac10926305c677409d8d9e02142a2809d0a8a308c36780850ed31d0c25a8057112e09145e545458d9e02143b687370a8a047c3b4476d8f4a20dc221876d0d9e021441b87190a160ccc1638ae9054e124c26580d1038e106c377896d13ca277445888f1126227cc3108a0307720eec3d68957180e20944158a3b14ba2c5454f88690966347c6a387030a760c0c3da47ad95d20ccc36388db01be31144a482fb170e27fc381476d8e321b3c04289e313e227e419982c715d20a9c06881c700b2300457540b381661db23d2cd530d9e02143d287ad013b1cdc19c809d0e4a1f86391855b06520b1c43547ad9b2e308c3d2c6cf010a15fe19982c70926125457482a7006a31642bf830f14291db610f87698c321a8a260c5450ed213043514769823e003465c85668dd701940318658803b16bc00e85aa85eb13f417a46a380ea1a5c3b446999bc2089a337c3b90b6918662ae834d0e4913d64fd84f5148917f656a8a911005160624a80ee823f047c0978a308acf04b41d884c0823f1a3c110811f082a184a2a2c4130d1a295c67944f985d217f224dc2a90c320aba221c76d1349)) (q (ReplayFast.packedGroup 6 0xdb2072c08300fe09dc106807706d9038616d8043191210142018181085e2a945ad806881b30b6c02180d901c20f241e280e5006a2cec34b40d985b6010c06c820d08d2037c0ed86970786021206cc3af01a2047c1b586ed01b1047e06882d701b30b6c5a180af9a962aa4043c17f1365021601a81ab03ae082a01dc2b7007501762e985a8806717542234017908a1aba001c0030a920fd2001c003002e15ba010c5cf0b89000e2468017090e01740b58003010a0cfc620400380ba000c19f8a0a8007121c06c816b00ba00cc00b80af010e0cfc0e887290cbe0f741fc802108c6000c10c850b0de6218c36888511522047c49c8b8712b20aec37d411f858a284a001c9cf130610fc4f886d110a2215c5488ad71486062408f800283131c142db8955038e1fea001c96b1a3e21240ab88ed115a24b42ca80030a1211a44a38de5056e02dc7218bf50712062417e81950fae0b52001c96b148619bc42488ed115a16546178d470422000c23383b708d502be06c816b00ba121c0198017010e0cfc0e887290cbe1b44428846307f22a4401080af0de61b4442b8a43087e276c1ad859f0b6e0ebc0e384930ff611a40f041ed9baa273a057c977130609d4057849e83a31cec64340af92f21b444288ab315aa1a7c4bf813d015d021e620868706a2021a0b5c05d0066130202ec05d01b22fda02ec0d9002e017419f8b470e521cec32f83d902d5072e15d827082d705ac0e382a7055e0b142c0416b8da2215c52185b70a25017606c8033002e2d1c1028691194a1a8c19f812d02d601740f28a588313356c14782fd1cdd047e15d811f0df505ae096834d05e5046e1dd811a82b7077c3e7411f81c6093208dc537096103ce018802d1552233a049c3910ec900ce24380930066008a049c01706a6024c06c848d0875024e24384ad01b200cc0498085023e2fda049c017012603641a98ca4815f18ac56481d504661bcc1fd40938126005c1b44093890e0364019811f069603cc0578595049e144c175811b13ce047c24386d110a22a44490884f162a35f45618857148621242ca80170696093c53785150cbe19bc58480930891046e289811b0da2213c58a8857148629bc330887f0cde1b444278b151afa21445488ac310ae290c4248d8d01260fb2057c2e3049e238c368885115222acc561851305d602bc490851102d627ac4f389d5072a1c0c5e481d51c7e0e32057c0af02371bc44f840af8da221445488ac310ae290c3308a1f0de202bc4ed40f381b2047c24389a30de2267206cc017184102be3688857109236344288a9115aa2f7430b861f03121aa40f6822d04e628843e28d1f0f42069204cc2a708460aba049c53b0ec228043f1879b185e15c41188d02806729fc00bc55d0ab6026400681d1001600e400b8487004604644318075015e1be441f40178aba156c04c8017087e1a8c6ab40178132156c2ae800d03a2002c019889b002d00ce04c855b0aba202406c8093001a0744005803900661a5c03a855916aa121c29a86a10da2213c58a8b7b102e356419f81ff1b6a17e416284ef0901036604c81d10aba156c005800d00ea00e4057883f0d461be4431409983960264243802301b2006434781e70b8e1b7459140d9890e008c347855d0ab61564133826304a602bc30985dd0e5d02660e5811f0ab2136c1ee81cb0812047c2ac848702360214127853508aa0264368850b10a2213c42c8a91162a2084379849f096212cc6be8cb30aee25ec6aa83bb02b203cc06c40998a6a072c243855909b6046c08f8085081211543478875049e27c449689e3115a23b44c186d110a2213c42c8a9115ae2c5441084b109660eec1dc80d1079e2bbc051809912d6255468f82b51a02056c2848ce90f460b940c5415b915a0df40ad445589b6047c10c89ce8813072c08f848709b60fe670089a28237072c26d811f0d7a072c26d8559023e046c1eec84d12e5046e0e5868f0a6a102436840998132046a0f0c4ef008a0fa20e5c4870396008c39b8af08397156424381cb03c202141ee8bf683c315640f089ad07f20f7437c8972829b0dbc1ba8a4d154a092c0a6832a8893112447089c913be05ac3688851109e21645488b151042127c25984b10aee03cc1dd8159123d11263688857109e290c58a83ed8966034437883ed13c5078629a86d1109e2c5425980d1068215742ad81e087bb1cc41a0831107ba1c3a21dc3f91359072e5888ca50682072a204c84f162a12c41d78d7487f31bc44d843ed98ea287a1eec89709ee12820e5c50103950f3e1a78df6875323f46d188f886b716d44f143538d1e081218ec5ed14ed0bbe2e9880a85d30b6c64e42e1884210742ba427d8e6214b2126c2bf0551083e13e81b5041d08a654383e6843f05f4623421780120aba0e8c55b0aba003a0d8c7371501046601481190aba37fa08cc029004604642eb873304c2087c33e8902823300a401181b1092a04620d8c34915be079458f886b15b2171a08cc0290692008c0d881190ab61a8c59186dd14c906c601480230362156c35186930eb907161a58a648233008c2ee85d1023212540118029038a33cc007885d010e208c1148817002e197c343841f107d07161a58818836300a401180b30362094c40c800e83631a441e785c4823300a418e80230a921cd4085cae5021500a601181190051) (ReplayFast.packedGroup 6 0x1244247807884a70b0c574424f946e389a126c561001506e6160875b037217945a88afd097603ba0c3c8a7030d08de11182f6843f122c244807907460c720a1c5d30286111a10cc0830d121d6210ac33705e1083e19b800a8187030c3ed420d80d214c413d8418841712542498078840b26dc4dd8bdd137901ee244807980f201ea03ec2cf196a2a9406c407b80fa01ec00542038d0219fc00542018e92227c1b841ff800626f20fec2db158d07ee2f68af283db002c2a984d083c318ec38585a9086a281a07bc3510015019e18b82f701ee018c033823f0a622bea0eec7170cca26f20edc51d005105fe18b8a4f16a5027639b800f899216c4403817e801b1f342cd8b35051e04f411b8c288017003c005800d02fe2e2434b80750dee1f6419982ae810b027404241d9850217cc5d7409d911602720ebc48700450746006800f00160b1c10a417f800620d20bec7471921056e4d2850b13f103b60228406816713641e881df0baa096c0ad884301662b7c41780ec82430c843228e66822f2ad43684027800626f401389ba822324440018930821f07942e340cd819a054c38940e78bae29b2072c1db1855038637a89ba81bb16d44dc40d99bb201a2051c623164d0276387864311290266073877e810f06ec03440858e1a1c2c18c889480b305c4082403995ce136419e890e806f01a450c8b6a80670164570809d0066137c02c803700720b6c5a180bd064231540fe8aa0807300dc190809d0066137c02c82db008600e413d827700d2021405e80e109e6021c08881fb067a0ab2042c2db168500e601b87db013a0e1c0da806905b6010c1068037064200cc05e810f0a36039401c8086806f0b6c01b80a9010a0a6a043c39b001e0f0c04c4085806e02a402c82db18ce0d5c55640378066134c26f84e509d200dc1d781d10006110c6a580870e321b44428884f15222c5424f84b10a16303a01cc1fb010900de01980a3021e02f404e84df09ca13a402c82db0086077401c820d070e06345778295006e1d4c5d640a380b20b6c6338aad06ae0a6a04ec05905b6030c0c08c66810b0cf410f403983ba09b414081d10006110c6a587190da21db44288857166e2a444248389093e10041f0850b08ba17fc356403785b6010c107806905b6010c1408479070610041cd80368067016416d8043022e2d1404282e90152031c05e817d01ba05fc0eb812103b200e401980a3013a006c0f040338072075c02c82e902fa010c16d8117018e178401980d9001e0fa2051c0a303c32f6c2018481085e083c03440a38bea074201cc05905d2010c16d8117017a075c0be8121014600e20ecc4c3078a13c20ebc1d901ba010c16d8059022e031c0548085168a075c001809d0036078413d806908da101c1c4820083c3076402c8043168a0b6c08b80c7013a006c1068387031a33ca0ecc085008617841e5840508da01a40da827b070d075e30c80dd00b2010c16d8117018e02a45a281d082ff037402c82e902ea010c16d8117018e02a45a2853502fe32ec2f085f5003607b4678885110b22a44410811f0aee0fc44d1417f80860b6c02c82e902fa04845a28105014605fa090c1ab024200320bfc04305b6016408b80bd006e219a082c565000615aa06ec04305b6016408b80bd018e021407084f305d205f406e83c30147028c00740dd80860b6c02c8117017a031c04280e109e60c845a288730736100c1ff85f308da204c218871080b3039c02c40af887214c2042c2db018606046444059810a17d402c82db0086038c06f81d903ae02a4061810503c203740bf80af071207fc100c443166e352a0bfc47108ee1a5c19d817e815f010c16d8059010a037c0ec81d7018604140f080dd0bea03441ff83af015e07fe2c8833f0aa608020f0c32101c2315467781b5040601a41b6839b16e60f0c64c40dd83ae02a40ec80dd010a17d40eec01b03a1075e0ec80dd010a17d400d805901a20b6c0218c890fb605d40c281d683b30b6c06388fe83af26540f689bf134e1b4442c882110a22a4455483af13820fc46698bf10af5006e001801a83a326fc36888511522265408fc16b093d03860d5832118090216071805905b6010c08f80e103a21a5c1e180df0109074616d804303ad047e02c82db008602f4061810503a233bc08f840307861a5c0ebc2770c5d074600a8084823f33bc1cd8aa500d209ec08f40dd80b20b6c02185e101b2037434b83cb080a113457340dd8bc20b6c02181d900b203740b7817d00f232241e380c3080a100c217817f954a0fac03440d983ba09dc106409988da100202cc10d09a6042416d805901b20a840bf833905e60db4622816903f602620bfc05905b6043406c817f0e62000c0c4c8df138105fe19f837081b3016400182db0212027c08684df09ca13a417d8321061605fc06c82810e762d241c18b07068601da0bfc0030be603666788851156627041f8869e80b30b6c08484d309ca13a406880d905420c8418587191a961b444278b1511de016206cc0d109d2139408484d301b206540dc87db02fd036608682db00860a042f98387023e2a940d581b9032a134c08484e509d2034406f803503120e6c06c817e831304243ed40d9808617cc23c80d9080105fe04387191a961b44428884f15aa2c542598059173e1d14624416b87e2270208fc20d054a)))) (q (q (q (ReplayFast.packedGroup 6 0x9e6014897484d30614162837483db091c0cf815583da0552123c9831736000c46f4245884a2ee211fc2810e760cfc577823f160e05945a0423f867e29aa10ec1b300f500d60f280348073175401c844483db000c66b41b184ee1c9209dc1e500f500be01787b4823f126408f41338006150208ac0030229045e2858116824b04ec1054029906e00a203cc12500f104a6094807881d703ac03c40bd817a01e2097c12f00f1029e05380788027004c0994011802204ca077c01101dd0536041807f020a0d4a074c73d09920b92024c63b03b6012444440bf8e6e132439087250d1a0d0c0e84049809217a40d84049817e01245ec80e903da18fc31e863b0c6613b4166873709920cfc141814c81d312145ec84e10916122403c80e903621b6c370821d0e421c8c3b580ef102211441a48a9c81d31a3c3468c5d03621b6c37080e90e49087603f83510e461ca436e80e883db1cd40dc84c906a207b20dcc7350e4a1c8c347827680f7122c03d40bf8c7e285431e82c10b460c5455284ff053602fc0dc415b82b627420ffc50b170d076e001863b0aae2e6a0e1c237041505fe1d88b8514ad053e209858c8183054c48d851d018208ec0bf411d86660c4402b811d0e1904ae1908af90e1a054c2c48a190492223c21c88b30fce14c208ec43906e20dbc0a7824500d1038e0ff8878819b0f345e18262805300a444b8487004612d411f82490926125403c81e5032500a6243811d03b6123416680cd0046000c0148493092a01e40f282ab054e038c10e81c302561d0c6928694843b0f540f18dda83b7121c6c280228263077c2e5411d892a121c01180030052365c3a18abb0e1e2be42a2848d092601e454185dd023a13b453d411d89261234098821d0a8e32b408e40998132000c6118cd703b617ea0c0c9650dea25b20a2c487023102660aa80550132028a085c10b0e49028e63489c081331cac02b83390e11024e519891b0ca22c6202ac0e11385012602a8263059a024c17a8048812713542428491059a026202ac48d04d226d40a2848d00aa270a02fc26f0126345202ac48d090a2654246848504f2257413489bd1276262402a850702d61d0c495870f0e1626ec44f86630c9e060202ac48d131226f4233891111a6224c242848f04c612b45c387ff100a2a4452e8849103615d42bd853f0a7a05e402a894f05ba0a8417e89b71372091c3328aeb014633ec356405588ce2e1c548881b0af605e42ba853d0a7e20143fa88491222234c44982b300be34544db8389072201543f6838b0cca1a9c34e8a9680ab01543b083198cd608c217ec263146a12e473642a18bd62e5213ccd5318f612ec3388269028a12141638ae90ece1e244b8893912de253402f897884d31d3c6d74181883e26da0b1c55f0f65052e346868f0015051639b8a7b096e15ba066c0cd05fa22ac4ca40e985520a9c473801103d1033616380e90e7e0604386870b019a0436294889e819b051407485ef0e7e043467e814b0be2126416385d702c603342dd82fd0302328466141818c961afc44f8a1b06ed043617e8499058e1cfc53d814b01d217bc2b184ed04d2060408680e304f2002c18c82a10c961afc44f837686331cfc163827901d2175c2f785f106e20dd444f86c1085a116c1eb801503d21d5a0c0c269058e060415082a883031cfc53d80e90bde126427688af030203a435f82c7093217bc2f880490e7e1b643e483768543126417e873f0e1a1c2c1508355104d09a639f8a7b01d217bc24c84ed05fa0b1c3588ca104d20c6433c815484d309ac1348279021a0ab218cca170015052e39f884b0ade21d40898ab10d060162066c7db0296033445d42fd81d2175c0eb424793122db44ca40e98e7e2a0201ac0e90069055654989ba828b1cfc2f18645028a1b941b1870c828b19142f1873f0d9a1b8c385870d0b0a16840aa847f00d20fcc123882881430c5c70d82f7014205140bf42eb81ee1c920f7c1850ea20dda089cdfd05c9037e4a7811312960adc49a82b100061e244a6833303de037c15441ef8226000c3c4894d06660bac0f7895100061bd44ab42eb8226000c4ab8789129a0c4425241ef982e124c0f742e98da22b7458242398e6230842348201850e1c8a089c94b05620adc089874912aa1cf417e40cf86da033c11c82f0819f033c1414113926a0614089820106ea0dc41218b17054e080619f833312ae1bdc4a64113926a0614089820105d62252100c935030a044c174837704fe0802174c955126a044c174833f05fb1bbc4ab42e9926a06141ba824304030eac4a74113830a09e410082e900160cf4071837106ea090c17e84e50092044c0a88adb06550bf60c28acb16350ba60c282e88403061413c820100160ba623a82e90b1d0bae191878285d3151c4a742d98e260d5416c4201830a0cf410085290c961c2a13cc27917990b9613b8b4685b70614272859285af0c8416ac7490e250a964338496815f1c3c057870c852b277400189b6819b0a54066414b864222bc35f814b05350a863858ce30e190a4605f807884ef154c13b428f8e460f64143c4590209021e043829884ef155400540bb8202040c04d80ba84eb19e433d800a828300445e18abd08ae1a6a01dcb7d10a22b5c05b8625166e02dc15b82870b2e00ec14881411be509c630684530c21099e3448c9484c7) (ReplayFast.packedGroup 6 0x24a42ee89050bae2494026804f00d601b4037804b003a1e940468089011e04240e381f70f7e1eec3fb88471a9a0e4c4848a751b7224b2084c0a71252177448285d7124a022404781090f7e1eec3fb884707ca0ebc08a4109814e24a42ee89051a6e06540844137811a023c6dc41098112022c0478bb71b9e0b04531816f053a034403b83af07ca1fe43c3810111ea042452c8a7a814f0134027806b00da01bc025801d0f4a07ac04680890da6215c3de87f5075207dc69b81c7032a04dc4928133053e029c14c41378112023c33a85d91ad21732099c08d011e0c840ad892c814f02a4044808b0dae2164566810305a223d200ec01d0b9e24942e88929011a022405388fd056a1b5c42b88490f7a07dc0e381158f963632053c5d10ba624142e781150ba224a415c80a711e904564928929011a022404786d710ae21243de87f51a6e0f9c0ca83890c9216ba053c01d0562168c23480770b7e07940f3806500160a7414d81bb06162a94112840b0c1d01de2e68b67055501962df81e503ce02f400584110c1500762e989050ba224a41d785c100ee00741d78065070a0ae4053819711e901de2e085bd075e174c48285d100ee0076494801d11fa0ad4032401d8112023c0d983e50fea215c36b82b105722cb42d188f5018e0074152407784c60e141ea844f11920862032c089011e1b5454383e480bf06545ea403f8dfa23bc61c888900ca00fc37e88ef18720194444805f055227dc30a81db13ba045411186d11792215c0ca8a430326071c03b88910cbe0ca434485b713c901de0e38c17046e01dc281830d14ae2eac4f241158dfa230201fc133081e29340348137007e326c08a4065911201942c14133969a04ca003c18503de11d436286cb191e1f0c003419b8e460d0419d417b8e462ac434680588037006c488415b8c420d8209cca870455035e00188d280e3219c43d8cea80bf0d1c2b340538552255c15a89f680830aa44fb403f825a28f200dc5db0035007e4fb86d110a22b5402f859b032a007c09c89f70da2214454889d11a3e07e200fc9f313ee1b444288ad50b3606542cc88591042215c42489d1126223c400f80530836108420e8d1105c215ec1b081d302ba095403887c704e638ac642896c803f27dc4f986d110a22b542cc83890b362164566884f162a215c4248a9113a224c445888f102b606840cd81a312ae06e43ba877908ba119c23087e50ee6264c0208d93134a0e3c01f801f093e15c42b980d713660ef40bd89e50bc20f34200804312920adc081417b8f1a290c173817681af12c425980d70eee0efa0adc9f70da2214456a859b032a017c09cc96d019b0c8452f405f93ee27cc4e88931116227e402f86211a62214456a8a911b2626940ad811717921bcc1228233093e075421e4061860a143c381405f93ba04e402f806113ee2cc4548813913f2017c4ee861518360e242d480cd138504de19a8de7081e132a07dca911a3d017e09c89f313f218a4313831d13a227dc4c986d110b2208442b87f50f7a2144548846713ba2fec2bd89f911de2224683815d126222c4478849f015204dc3af87a902f602dc07d896d07ca0c2c5eb829f0882255c0ca805f196104e64ee89f913ee27cc4e88931116223c417f831d04de2694148899308ce2fec368811706c2214442b8859045e2a444248821044e074c2bd825502ba04e41ef4291852227e2137c9c313ba0c741b882ff13f227dc4f989d1126223c41ba899308ce1bc45fd86d106c216a442b885900360b9442488210b66255c11381d30af609bc0ae867286eb0334579437183b634ea1b0c6d115121aba17fc2ff063b270c243815a85ff0e244fb8d9308950a464e18c39019a076c2d440cd8ba6006a030c61505fe2bcc00d89c280bb23cc3164049911204645cd4009806a0024011811900c2091a004c009006b17a4169875b006a01242d585a90376033201ac5e905a610dc0dd876f1b120a4402e803507de204c3448cdc852317a4169875b019b0e841cf8aa5052201a2004c5e906ee361454082c7019a1d3c18e8ae906ea002431e836080c31e241b8806086ef17a402483758b5616a446283a1073e0daa148c29113dd0aa66c9837513f20aa447743758052270a1b8c74f0f110dae306861108a6105a1b1c2f1068b0d1c1a2800a86b7020c03f856c85530464444422793e62ecc4e8421d843a16b201ac2c707fa089c1e3831511e60a9c154803500150d561698d9c84f3137413c434b8006308a141c5f713c909a62e885a884871334263848d07e108b633a860c838b0cfc162818504d20dc412182831c9237ea0dcc6a70d5e08b412a8a2082171cd40858a7a83631c8c390834b04ed042e19f84cd09ce1cd40dc81c502161c8c0d8872507b209dc2a9826506a70eb446a41c58372000c0e289ba84c324ec05b8994838b1be412341b18e6a09840d8410b8e6a042c0e2827686a30ccc15342f585860bd4131424d8abe09321a6c751050211f43d3434385860dd219dc2770e410cde2a68551001504c62ed813086570344732431d8f12091a18ac33b067a002a0b4c2770e4d02d62ec84730d85029639d867d0169004e00981690021004e052816900250bf61ce82a685cb175400d42dd858a07ba0fec1850ea207f213cc5dd15fd091e13c8246859b05bc07742b3831a06f2150c81315e5)) (q (ReplayFast.packedGroup 6 0x1341ed80650186034c36b80ad10a2215c42c890d15aa290c56681030202026c05340c3801223e415e81df162617841ce40ad850a001c004808900da013c045804b0dae214442b885915aa290c5668103017602a43c78793053a1e343d781950b3a0e5c00083b902ed0196032891511ea001c044808b00ee214442b885915aa290c56688210206040405680a7121a14bc29c8110814f01ac036804d00de012c027800911f2034457080d3050a12b406d8aa10f2a1e5c0e387a10f6216e41de800106f606942ce4077800e1b52032c06f00da01ac027804b009a01dc03287a4811b001c044808f072608a436b407791ea002447c80070112022c038c09f01522b42032c8f5001223e415e80070112022c36b8859159a040c054829b026601c4492401d91ea001c00488f90112022c00e8ae101a21e7c080401b965221243fa801b1b19001e00389150047042449680230a6a308449885391ad5008e045808f0045001e158808d011e001c47a82b711fa0194038892518ee1ab2038c751001223e4089893100ee14ca032c00911f201c4492865f03b224140328931011201bc036806b009e012c047804d0da2215c3fa8d4d07ca0e241d7813101a619b41db89210d921e941c98dbb121101de3a88281019a0c840da8bad112a060c45782d680e3002447c865f00ca24c4595801a80cb1cf419f80e502d1001e00488f9030a001c49286d110ae21243fa8d8d0cbe006c498873d067e1fc40b4401b8cbe002447c8089011e199448e81df0b9a2b9c1d785e11acd001e15886cf001223e4140875103fa0c5400d8006805319540d5807a803b04e436840098052243400e89290222022c0478009122a14e4011cbf90af1002600e892900460ae447a8185056a23f415886d110ae212400489250ea201941858b0080cb044401ac6f712010026088806b00da0134037804b009e0024069808d011e19943564029803a24a401182b911ea0ad447e82b102221c5400481eb10ce01c4303818d1202030c4164023822200a4011853280530444035806d009a01bc025804f0012034c00e8929124a19946ee8d8c804700744948a73004623f41908089003a24a469b819501160a6414f82bf0152031a011c1eb050a008c42b87bd07521d1c08886f7120213d448840239aa2007600481d71221005e011891080130134037804f00da012c03580090f5a0234047801d032a00a43d28035124a185c2cd8ad5002d00d601a892d11362442014c009014e00740ca8077056a23f40d9820b12210076004801d005224b200ec01d11fa039c49482b5009a01bc027806d009601ac00487ad011a02240478065022a249408785d3120a1b4c42b88490f7a1fd40fb81c707ca35341d783890b5e18543e586aa80cb01944928115856a0134037804f00da012c0358d7b0f4a068403b4065856a0134037804f00da012c03580090f5a0194087c06f00da01ac027804b009a1e946d187b9184d039e0048098803b002400e80a7813224a200ec04d009e01ac036806f00960024053801d1259031e36a8acf11e9029e06180a70152022404586d110b22b3408188f506422e5a061c2b116ed029e01a8e4f125900d60048029809a01bc027806d009601ac00ec6f10f590026014892d03d60074004803512521b4442b88491222082c087808d011e197c33a86ad124900d6046808f05a60d54073876f0dd22494053881d103e1fcc42486af0c2a188448c803504d20e246a640a7922a24c465987dd0a72090c4864065811a023c03b86d3032a215c2d588490c910026014892d011a01bc036806b009e012c047804d00ca249400487a50c421abc47e804d009e01ac036806f009600243d281a1003a023404488470f76368c0f982b1038e0bf2004c009003a16ac0ed891080cb00240328d131231019605388fd005224b400e8dc3038e019437989010f7a215c1998b9119b624a40a282c70e9a2ba45128012814f029c00488fd00de01b4035804f0096013468987a5047a00746e18097003a370c0e380650f7a215c66d8929028a2442053c675005224b405386f312020c3c44840a78cea00a449686f312020bdc3068913024e2442032c1a1011a02240f9400991fa07ac0ca88c5001207042a2818d005224b400e80a71252171c12d868b03a21bcc10a8900801323f40f588c500120654014892d003a029c4948ced0b8e1a1c37782a8801306542d3822d014e24a40f5891100061844243800906fd00a600e802912321e040f081950e8624a403288fd014f0ad403bc6d3150a34da032c7eb122100a603280291251019603289250b2a07ac046808f00ee029c369885710921ef435783a90c2a2982053c2b9056a23d447e80c30642284203bc59503d61d2403b82b105720ad447a88fd01861f6c190888f095e031c14c8125064e14c4215861080ef1d2448a8065124a16540f5808d011e1b4c42b885910921ef441086af0752185419087110a0e1f72032c01d0e8e19d431a860b0d86109c44f817c803b007409b8928803b045405382b1003a07ac15c82b511ea23f419087db063e0a644478469064e019403b85bd0d6504de08a80298052244208ac92d02131bbc08840a7814e24a42ee89050bae2494026804f00d601b4037804b003a1e940f5810907521efc3dd87f7108e35341c98909026e29d44964109814e) (ReplayFast.packedGroup 6 0x26e404c89bf0ea2006c32f806712ba031438982fb00b607f449d8b7d10a2215c56b8a43051a2c246d28260818b019c4ae8099137e141c29280c5132a24ec1c9885280b701fc04e89c101ae26dc3a8801b062a116402d871306ae031a06bc75100ce257404c89bf056a0adc4a7893b03fa0614062831505b2031a065c01b00ce257404c89bf0406032c15a82b7129e24ec19e81fc819701fc04e89c1013226fc4db875100ce257402d871301ae0bec23d8ad31a16253a02dc099137e141c29289950726016a063c7511906035a03fc09d00fd029e04e89c08037029c4e087490036066c02a401b814e067c4e040098442086c004800b08161f4c00d40c58e92149429588950a520c8c106406f8de62702033c0670dfa222403386f101d226ea033c9c1019a27043fe8749033e29840558249116500b60338099137e017c01689950daa2144548806f0396127a037c02d0dfa029c0b5402d80de0aec016878b11bd00b6078802c813f0aec18a836d030e05942c5402d857601ec0c684850059017e053805e80df031449d405f80de017c033c30b11bd017e0378099137e017c4a782b912760ac437e829b18c602a44ca811f164a02fa02fc06f00ce26dc04c89bf00be265437e816b013e02a43c24067936a026402f8995137e1b444288a910dfa05ac0378285018e045c5e486df0466019a063c06f05621bf431089bd0502237c444830b06721cec1b7405f818e017c4de40c780de1bf4063823f1111031e03780c58526237a02fc8df00de0ac404c89bf18261e2c02f89b680df257404c89bf056e24ec158806f0c0e237a037c6fd014602644df89a7056e24ec15a894f05621bf446f88890666039457484690da20344005884f1c462cfa033c6fd112626540b583950de6127c09e806e80b30d24341828700b205b4033409d813a237a053c6fd18d203a4444409b8d42000c4ba83390a9e1cf43f0835f0e46154c13b826506a603940e2407f8ffa2702022c21f07460bbc2e985ad01b60acc3f4848715e6011432286750145011604d85d3043e0e8c17785ad01b60acc55588c5090a121c03d8af3018a011405384d7062a0abc0778be100fe062431d80c70281029e1d182ef0ba6029c255852301e9031616280f68137087c1d182ef0ba616b406d82b30fd22aac57984a701da032c0628107142a026c0f140cb8ba62bcc10f83a305de16b406d82b30fd2129c07680f7095217241d78aab118a1214243807b008a032c6b9840702a20bdc1508e350dd61a1c04c82b11a460c546d3832b055d03b61d186470d6a031407640f78ba604ec17e40db87460872060c201168d019e22f84cf055d00ae18b80af005635740a4818f00cd02e658686a6813b1bf44448c690e7219dc04e40b182320262050c18d03d1004e0a38012806702c405c803280fb14b4243807d1862246c10d8a9901420d740608b4280fb14b431d888f0c8232d4064807d06ba386c1938b52817f0264678409d8362222204cc09901b602fc39b809c81eb202c2d4840701ea2d8c32c40f58b52101c201863d1b05027604e810b067e05ea079c9bb1842039e37889c081b70aa43678889198606444df4083810601fc08240d7913e0b52069c04b107618c2063c731067e2d1c11c80c3897a2b7a05dc6150c22238a056c349042e2902055c3211c69029e255891b015601ea04dc34f01ed019604a85ae806701940194007800e332a00bc017000e2c3a01dc017000e00ea047c007002e0672006c0070019023600385fc8117001c401402f800e00ba044c007144101de003883c80e3005c00381c880df001c183406d800e340a035c01701e9019600b8754809f005c0038a00809b001c3af404b800e1df2024c0070ef100d60038a228067001c3ba4031802e001c198402d85560b34153402b862e378c057401f803e2772011c73b02c6008a014c1df1719008e1b4800a802f005c474803501e5005e06b803311ba005c46385dd00462a0c02440238066237400b8279118d005e00b8035119e00ac01888cb0052008c45c82df006623742e88e071b3a0122011c3db006a00cc46e80f100460ac40168d890ec61d3c276402d80962362011c035119e232c1ed802b0062008c014c02911b1008e07888cb006a233c01988dd0ba2008c45f82d30ede13b46c44023805600b405b80ff00461e62025c035119e232c015803100530e4c01483e2806700cc6b24035891a234a019c8d3006623a40168031155100ce2d981d680531fbc011cb151af9005e24388d28013088c10d81290246103403440079222121c0048007002e24a2004c1110a66002447c80071252177c703800911f2001c1658928803b0c440be401b80f201a2003c0070dae00a44988023122a006c1998034803721645668533003a23f4003803300362492019c00911f2022404581fd11ea040c05b88ab121100a60118915001223e439e80e504ee1f8461089010de624b200ec00911f201bc036806b009e012c026801d0066241403287a5011a00a448440658112002447c82bd003a00cc482807710ae1fd404783e70712304c3648154803b001c47a808b0112002447c801d00e2246200ec8f5050a001c044806b0116012c0328905003a023425686d710b22b3408181010176026c3c880da80cb23d400488f9057a001c044806f00da01ac027808b0096))) (q (q (ReplayFast.packedGroup 6 0x6c00782e30062046c00885b68027016c00089c1001e015418887310672015c3868af71235003e00989b7013226fc015895d0002270400589b51126005c4ca800f134e330c4e1873100461b444288857109e02345218b1514de0cfc61080c10e46055c0b8865f009e16dc0e681c703e2253a011ccc313862a4c013400f952626ec4ba80011382003c668401795260112009c001138233143988025152626ec31d8a71113e10b421a80648003237c37e80011111004612b8016800300044de80230e76002c01388750fc2180c02c40018132002c02f86fd137e00ac4ae89b50da6214442b8859152221244108011132a05ac07d800108ca01fc2ba857b0cce19a40ae81ff00d5000604c89bf001626d4015895d0022265401e805f0da6214454886fd02d61bc44dd80fb10ae290c3de884f05c616cc44980010096253c3e0803505f61bbc4e18339093e127460b828904b2084c0c5803306f6004c06e4035912602644df800b136a00f402f86d310a203ec01a8a911a8e2164410885714862b5c2d98073022e0a2c030808f06f6037201ec3030c52045a000c099137e00ac4ae805f00161b4c42889b50022265437889bb03aa26dc37e8889067205ac548849d093e07fc0f580fb10b2208442b8a430fea212456b85b3112601243b987ab007a000401981a706f20dec14580dd05f60bcc178865f182e002403c8a150c15000602487df006a00040e7839901120ed41e08071176101863338070802302644df805f0da6213c58a801100c2197c33289c3058603944358a5504a61c7429a80d10966269a030c01103d602644df802b12ba017c00586d310b2208442b8a431092214456b8ab3136a019c03f808100f6018428783050d4a31cc6ad408186060bb203fc4651b1d01ee449808904a216da033c00b136a1aa41e086150c4226240fd89b6802331a403f81c7066616cc0088067055e122407540678666002c37789c300f60abc0338b4680ff02644df805f0da6215c5218a1f008b016c4dd4013866616cc005865f0cca270c52a8723008a01ec151855f0442004a03dc14d03d221ac52c82c501590116199872314aa2ba4157836503d20114041405b802201ea016c30b053e0a6c16781be805700ac01689c080570334015805b031a098a015c2bb0056002c4d38cc1017e213c58a84b301a22ba4662402b80160c8401589bb04fa180439880af02a61f6a015c0e7013226fc03f800b0c0603340ca82050056055203fc6f5138600b44e080cd0fb61cc4090812a80471cec0118dfd0499008e39d8801004500ae3a38057115600aa037c3931329016e15d835104123312007c731001d01165048a5504420932012c731174d005600c89b88023005419f8010802b33141998011813226fc00a89b7004a26e400889c100be1b4c42b8a4310a22b54022805b0e52197c33b85b7137a071c564819511ee237a02dc889002309f40128011115626f2008c9c30d42330c4938c170762020418d8010802b01bc02d806f004a00544938223182e0ec4347814b028e2f8450a807f074a16bc0d680a1055d01be0128015138633444ba8927182e0ec40a38011142a01fc04083a51afe1ae4049887c808b011460b83b102da051c0084045808a0094005897500de0214379827d1381021622c80810ad101be00586771aed0116493804500b709f40c44045801635da012c019004a0cb404c89bf0016270c02286d5109e2a3c58a8dbb1ae212c438b83af0cbe2f12022c099137e002c15881e5055636ec6b880f8804b2b7c0f280d1054e0ac404c89bf001636ec6b88c368033002c00c806f12ea00940b5804512760b1409d886a808b002c00c802502d601bc4ba834900b603c4061807a804b02644df806f12ea0d24222894f014a26f4042895d0016016c01280191382017c36a8859104221445598a91010614d44da85770de22fcc0ba89bb13121a1c048893b170e265402289b703422f52048c445058a11a4067809d01220bec22883b30e0501be00c806e810b026400c89c100be016c01289a70a6a26fc19f8aad01a230da00cc05b004a0cfc39880191376002c398833f018205b445b8a9280cf05c4060405b80b625d4610806e80b70d2462080f28037057c0b084b280270d8c00982f88017006c033809b1386002c02d874910f9016e02d809b0036019c22c80a706b61a6c66280851111029e053809b00ce006c19b825f06e633141888888814f026c033857d198a015c444409b80ce016c4de801b0e7a1c7c13b825f0d1e26ec05383730afa1c3c4e086f30135029e37889c106222a4a033c06707ea270a033c06710f90276162805c80ff145c1b5406780ce1d24385874900ce2254191870c80cf02644df86d10dde270403f818300cd01fe30a86ef13821d2402d89bd0036197c42b8849017214ac033c88f01c1016e00d805b014e1ad435b87510c9622bc44f852b03060dcc2c7800b84d605cc22c800a80b7029c04c89bf00ce257402d8989069a253c15a847d0ea201fc38982db05f624ec455899514ce2dc203fc5070a4a22544ca832304fe019c4ae8099137e2de416e893a80b7019c4ae8099137e01fc4db809d1382035c02d894f0342031429289951516296a062c06712ba01fc4db805b129e068404c809d1382035c4df875114d21c4a02dc07f013a270406b89b70196) (ReplayFast.packedGroup 6 0x18e2006c00d00020fda006c6f7001e0084013804d00020b1437e888712b21b444288ad515ae006c03186ff0019006e4b886d110b220844278b15151e215c521885115222b54443806712f61994575808b0faa0bd409f89730e2e006c12b832e80cf25c407882f5005225cc003896e809b008400080d4804f009c37b897900020142013c0210da2214456a8ad7004e0134011878900a5013601080270da2215c424804d1b4205541618311066622dc601804906da0fac034826d007e3602026c29702a9009e010800f0da221445488ad50dfa18e458180010dee009c49c895912e22e1c32d804c80a72bd437e86f503023194006402d940a2a64373802c8003000401ec31100d612ba000c001007e223c034821b00dd008e2d2802280431ff400b819f00ea003c3a48067134a27cc4d989dd13ca01844f686170e5a264c01e896d00f61b5c02982b70042252203dc9f310a22b5437c8c27130a255c161811c80cf01d421486d10e92215c52186f70dea277c4be8aeb066622dc08e81c7058a085a010c4e50042019a03ac03d00ea067c4f989dd12da1d244f6807b0dae0ac408e815480f7214456a86f9184e261414b895680eb1d2403d82b1023a01d203dc0fd033e00f436a885115aa2b5c57a81810dfa1bd437b8075001a0a5c632403d807a02aa03cc0590e2101de31d860d0c1623141bf8d608053178401440758dee07b2039c5af032a2eea038c0310c2101be138804a80cf1d24033810d05b611dc44f404b8436367c1a2804b09d501362868509061201343e8406d8a12084425140658d120192033c74908321c4c13d889480430614329874900ce195c219802080d7012411b801e80cf09ec1258418806f0c9401b4065806a182a010c749112a164a003c8310a721b442338d7905d2215c427802110922c540fa84b302b2001c18c806a80c70a1415a802280c30a0c4f9401d8dea007202cc00100b1017e06681b3003d016e01f871080b300fc0344005807e001202bc70d0e1600fc44f40558da22144548849f0a0e0972027c063033100062908000809713f40004049824e0002022c4fb000100fe28f8000807b1464000403588260002019c415000100c62078000800b0afc002402b8bda2032010c88d0041008e06f8022803f082c00040118022007a013c011177900960088d22804700444a94021802222a200ec01113d100561c085ae8007000c1a580a2800700040018b9b002a124c0978223003a184c0a78916803b00540018b9b092604bc00e85570a062d3200ec0031736005409682750042124c09782230a0602ec00e40218022352a00ec01d00062e6c00a812d04ea038c249812f00421bbc36888571792290c0ca88f7195a071c03a8aeb061a278a010c003007e27e200ec9db0dde0a5200ac0031736070c00a8003173629342078a57041500560018b9b002a104c304860505f232a4107401580062e6c00a85050416088c30887c3046d00560018b9b02fe082a008c011048e1b3c37b8014803314740004017891a000200ac0410027000c00040118162003e24380008017347c6638b8307262f4451c82351b8a068403680770ee2119c35d4005800a233406c4009857e001446680868003002444480010029002600089b90012004c4d38011001e05cc05980090022003c0b680011372004c4d380170056002c3c488b712e9003e00089b90012004c4d380171386003c04c89bf001626d42b483d308b200840a189bd1312330c5fd83110a0e35bc0704011800226e40048013134e005c04c89bf0056257400589b7002226f43a380190ad2080c00e894f056a1b4c0d08e2b10a2185456a80b5115616740378988803b0a042ed8c8e80331d1c004817302ce00641408342803300044dc80090026269c00b8099137e00ac4ae800b129e1e2471589750c2a31ba008c9b7000226e40048013134e005c4e18099137e00ac4ae800b0022253c66182b50da6214456a8c27137600642b4845908a2295c1314019800226e40048013134e005c4e18cc302da22da008c0011372002400989a7002e270c37a80111375005e588824c8027002400089b9001612b400c8562801300044dc8099137e00ac4ae80131386002415a801d129d002604c89bf0056257400089b90daa214456b8ad5002e269c00989c3001e1bf444986f51376330c171831106660a5c45b82f1182e2a644a781bd0012008c3058b6f01a20abc2df8781136e06840064023813226fc00089b90026270c015895d19860a5c4a786f51376185431d8e2b136d005e0058001137200ac00989c3003a1e244ba833306221bd400b89ba803b00044dc82971985003e00089b90a6a004c007805480271cc45888ae505d5003e29a80011372004c4e1800f1985004e3988c4e8023077c13383150889003e00589b5197e0c4419980168003003c1998001138200440058013001e007402a83110e621c8c3f0824d04ca1c3c44280ae803b00044e08011001e0c4400bcc1704c5004600580011382003c0088017003a015200bc74706220ce46938723050e218435b8c6e802300044e0800f0b66002c00889bb0dea270c3988339051e1f82008c00b013226fc4de86d1109e2a3c00780011382004400b89c31982077200bc3110e620ce43f08723049e0a1a008c9a7001626d404c89bf0da2215c521884f162a)) (q (ReplayFast.packedGroup 5 0x26943688851152204d40084009819a06543ed832118c603245ee89ed111e12bc48d823b048209c404f4007800a00840038009004633e2004c007000a25b40108039001e1b44428885715222124521800900462614005802b00b2005c6cc400b800e003c011800d02a900264d289e503d627444f988b11326006423389ed00c21ab450f825108ce0f0430d82311a3e0222003c005004227cc4ee8009000a0084003800119f1001e00289f313ba00844e8800f134a001c16280f112da22c4005899300860bd401489b313ca004430a80150a0e00041628057004e1c4200ac6d1109e2c5408d885115aa196c5488cc71a3e216441088571486351c61782c9071e14ec017400b8c061b4442b87f510a22a4456a88b10dfa002a004c9ed0c2e0042003c021000a25b44a48b7d10a22a4400789a515ae0adc4f989dd1162004405b803b1c5d00160028015000e0c84004864f00b5001e0028035165e006c00a80050042008c003878912b2018c3698857109e290c58a80330dea00b4180865d0c76007a016c665058a1c5c19685b7038e2e9415687b712e5007e16280650059001e0028007004600540158059002e0552003c01b001e00540028021003e1e2401189710da22164410800702a9007e00280190046055200cc63b00ae005c02c870704f606a400f40178c76015c00c8d6f113e0c8c1ac80311589001e00c80f112de001c00b8972803318ec01e8059007e006200ac015000a00d601184be802b001402f8005002a008c6724033802e04fa011c8b7009228640228c30802b008400780050c76000400680230f12358c36a895912ee24e405b885110ae21645488849159a005401983131add00ce17d889f074201ca00ac94d12b202dc44386030b2a1bf403b896f0cbe2d2c2338bb300da05e411880d2801b000416180150bda1e040db80590019005631d8057008e009c6b78059007e13140db8015074d009e44f832306ce01c40188097012a081a00cc04b006a013a006c0371add00160028429000a1bdc000897e800b001400c8050800b00340668019000a0c9c02683f6800b00340028019019a06ac01383f6800b03343ed8321119a223c2578005064e00cc0d78611085613fa019c327017a00cc308402d862a0172002c321119a001425740198dee003406681950fb602a4190802d064e01345e486150e22006401f805512e101361998e52805b03340ca83210c3a2f2430a8078804f0ccc03e802c801b003402886f7001a009c368885115aa2b5c0c0806300a5009e006804d02aa003401380210f3a1b4442b884f14862c5437a89df0d0a2bac06885e6809b0a5c670401b8042) (ReplayFast.packedGroup 1 0x1800700260014020801d000a0002003c74700ae19344578059169d00060008024800b004c003805f000e0c84010800513e627743ed80a90012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h61 h64 h91 h96 h105 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R u1 Z17 1),(R u1 Z17 1)⟩,Z986,Z1848,Z2699⟩,⟨⟨(R u71 Z312 71),Z3906,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1207 96),Z2061,Z2839⟩,⟨⟨(R Z552 u44 44),Z3987,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1488,(R u105 Z2315 105),(R u61 Z3168 61)⟩,⟨⟨(R u96 Z777 96),Z4087,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u105 (R u65 Z1675 65) 105),Z2468,Z3382⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3762,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,(R u6 Z1923 6),Z2764⟩,⟨⟨(R u65 Z399 65),Z3929,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1321 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2859⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z4005,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u96 Z1520 96),Z2365,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z860,Z4120,Z860,Z860⟩,Z1731,Z2579,Z3439⟩⟩,⟨⟨⟨Z164,Z3825,Z164,Z164⟩,(R u70 Z1095 70),(R u7 Z1976 7),Z2787⟩,⟨⟨Z457,Z3948,Z457,Z457⟩,(R u91 Z1405 91),Z2214,Z2904⟩,⟨⟨(R u6 Z653 6),Z4027,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1569 96),Z2399,Z3302⟩,⟨⟨Z895,(R Z4138 u45 45),Z895,Z895⟩,Z1772,Z2630,Z3524⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3872,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1148 71),Z2019,Z2807⟩,⟨⟨Z504,Z3969,Z504,Z504⟩,Z1421,Z2265,Z3098⟩,⟨⟨(R u7 Z706 7),Z4056,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1623 96),Z2427,Z3328⟩,⟨⟨(R u91 Z935 91),Z4154,(R u91 Z935 91),(R u91 Z935 91)⟩,(R (R Z1820 u44 44) u52 52),Z2683,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1000,Z1880,Z2742⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3912,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1286,(R u121 (R u105 Z2098 105) 121),Z2844⟩,⟨⟨Z557,Z3993,Z557,Z557⟩,(R Z1505 u32 32),Z2340,Z3204⟩,⟨⟨(R u1 Z795 1),(R Z4104 u45 45),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1693,Z2482,Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3780,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1054 u69 69),(R u70 Z1938 70),Z2768⟩,⟨⟨Z421,Z3933,Z421,Z421⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u105 Z2150 105),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z618,Z4009,Z618,Z618⟩,Z1526,Z2369,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z872,Z4125,Z872,Z872⟩,Z1743,(R (R Z2588 u113 113) u122 122),Z3472⟩⟩,⟨⟨⟨Z190,Z3829,Z190,Z190⟩,(R u70 Z1102 70),(R u71 Z1991 71),Z2792⟩,⟨⟨Z466,Z3956,Z466,Z466⟩,(R u91 Z1409 91),Z2253,Z2909⟩,⟨⟨(R u70 Z668 70),Z4031,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1573 91),Z2411,(R u96 Z3306 96)⟩,⟨⟨Z899,Z4142,Z899,Z899⟩,Z1777,(R (R Z2644 u113 113) u123 123),Z3564⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3877,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),Z2033,Z2813⟩,⟨⟨(R u91 Z512 91),Z3973,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1456,Z2269,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4060,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1629 96),Z2432,Z3337⟩,⟨⟨Z947,Z4159,Z947,Z947⟩,Z1827,Z2687,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1004,Z1890,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3920,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1295 u58 58),(R u121 (R u105 Z2106 105) 121),Z2849⟩,⟨⟨Z569,(R Z3997 u45 45),Z569,Z569⟩,(R u96 Z1511 96),Z2346,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4111,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1704,Z2486,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1073 6),(R u70 Z1946 70),Z2778⟩,⟨⟨Z431,Z3937,Z431,Z431⟩,Z1375,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2886⟩,⟨⟨(R Z627 u69 69),Z4013,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1558 u32 32),Z2377,(R u96 Z3294 96)⟩,⟨⟨Z878,Z4130,Z878,Z878⟩,Z1748,(R Z2593 u122 122),Z3491⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3859,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1116 7),(R u71 Z1999 71),Z2797⟩,⟨⟨Z474,Z3960,Z474,Z474⟩,(R u96 Z1413 96),Z2257,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4043,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1579 91),Z2415,(R u96 Z3310 96)⟩,⟨⟨(R Z919 u27 27),Z4146,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1786,Z2675,Z3602⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3883,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1176,Z2042,Z2824⟩,⟨⟨Z527,Z3977,Z527,Z527⟩,(R (R Z1476 u89 89) u125 125),Z2273,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u71 Z730 71),Z4079,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1636 96),Z2437,Z3352⟩,⟨⟨(R Z973 u52 52),Z4163,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1832,Z2691,Z3653⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,Z1037,(R Z1901 u69 69),Z2755⟩,⟨⟨Z368,Z3925,Z368,Z368⟩,(R (R Z1317 u89 89) u122 122),Z2117,Z2855⟩,⟨⟨Z578,Z4001,Z578,Z578⟩,Z1516,Z2358,Z3245⟩,⟨⟨Z849,Z4116,Z849,Z849⟩,Z1716,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3810,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1086 70),(R u70 Z1951 70),Z2783⟩,⟨⟨Z440,Z3943,Z440,Z440⟩,Z1395,(R u105 Z2198 105),Z2890⟩,⟨⟨(R u6 Z647 6),Z4018,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1564 96),Z2388,Z3298⟩,⟨⟨Z886,(R Z4134 u45 45),Z886,Z886⟩,Z1760,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3509⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3863,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),(R u71 Z2004 71),Z2803⟩,⟨⟨(R Z495 u27 27),Z3965,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1417,Z2261,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4049,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1617 96),Z2420,Z3319⟩,⟨⟨Z928,Z4150,Z928,Z928⟩,Z1798,Z2679,Z3613⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3900,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 Z1198 96),Z2049,Z2835⟩,⟨⟨Z532,Z3981,Z532,Z532⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2307 105),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z752,Z4083,Z752,Z752⟩,Z1640,(R (R Z2460 u44 44) u64 64),Z3375⟩,⟨⟨(R Z977 u52 52),Z4167,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1841,Z2695,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3710,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z990,Z1849,Z2700⟩,⟨⟨(R u71 Z313 71),Z3907,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1212,Z2062,Z2840⟩,⟨⟨(R Z553 u44 44),Z3988,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1499,(R u105 Z2320 105),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u96 Z781 96),Z4088,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u65 Z1679 65),Z2470,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3763,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,(R u6 Z1924 6),Z2765⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3930,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u91 Z1353 91),(R (R Z2143 u44 44) u58 58),Z2862⟩,⟨⟨Z609,Z4006,Z609,Z609⟩,(R u96 Z1522 96),Z2366,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z863,Z4121,Z863,Z863⟩,Z1733,Z2580,Z3441⟩⟩,⟨⟨⟨Z187,Z3826,Z187,Z187⟩,(R u70 Z1097 70),(R u7 Z1977 7),Z2788⟩,⟨⟨Z459,Z3951,Z459,Z459⟩,(R u96 (R u91 Z1406 91) 96),(R Z2221 u123 123),Z2906⟩,⟨⟨(R u70 Z661 70),Z4028,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1570 96),Z2401,(R u96 Z3303 96)⟩,⟨⟨Z896,(R Z4139 u45 45),Z896,Z896⟩,Z1773,Z2639,Z3545⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3874,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),Z2023,Z2808⟩,⟨⟨(R u91 Z506 91),Z3970,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1428,Z2266,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4057,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1624 96),Z2429,Z3331⟩,⟨⟨Z937,Z4156,Z937,Z937⟩,(R (R Z1823 u44 44) u52 52),Z2684,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,Z1881,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3916,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1291 u25 25) u58 58),(R u121 (R u105 Z2100 105) 121),Z2845⟩,⟨⟨Z559,Z3994,Z559,Z559⟩,(R u96 Z1508 96),Z2341,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4105,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1695,Z2483,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1057,(R u70 Z1940 70),Z2770⟩,⟨⟨Z424,Z3934,Z424,Z424⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R Z2169 u122 122),(R Z2882 u52 52)⟩,⟨⟨Z619,Z4010,Z619,Z619⟩,Z1532,Z2371,Z3291⟩,⟨⟨Z873,Z4126,Z873,Z873⟩,Z1744,(R (R Z2589 u113 113) u122 122),Z3477⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3830,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1103 70),(R u71 Z1993 71),Z2793⟩,⟨⟨Z468,Z3957,Z468,Z468⟩,(R u91 Z1410 91),Z2254,Z2910⟩,⟨⟨(R u70 Z670 70),Z4032,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1575,Z2412,Z3307⟩,⟨⟨Z902,Z4143,Z902,Z902⟩,Z1778,(R Z2645 u123 123),Z3569⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3878,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),Z2034,Z2815⟩,⟨⟨(R u91 Z516 91),Z3974,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1457,Z2270,(R Z3103 u123 123)⟩,⟨⟨(R u71 Z726 71),Z4061,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1633 96),Z2433,Z3339⟩,⟨⟨Z951,Z4160,Z951,Z951⟩,Z1828,Z2688,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1028 u5 5),Z1892,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3921 u45 45),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1306,(R u121 (R u105 Z2107 105) 121),Z2850⟩,⟨⟨Z574,(R Z3998 u45 45),Z574,Z574⟩,Z1512,(R Z2353 u45 45),(R Z3210 u122 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4112,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1707,Z2487,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1074 6),(R u70 Z1947 70),Z2780⟩,⟨⟨Z433,Z3938,Z433,Z433⟩,Z1389,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2887⟩,⟨⟨(R Z628 u69 69),Z4014,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 (R u91 Z1561 91) 96),Z2381,Z3295⟩,⟨⟨Z880,Z4131,Z880,Z880⟩,Z1751,Z2594,Z3498⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3860,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1118 7),(R u71 Z2000 71),Z2800⟩,⟨⟨Z478,(R Z3961 u45 45),Z478,Z478⟩,(R u96 Z1414 96),Z2258,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4045,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1614 96),Z2416,Z3311⟩,⟨⟨(R Z924 u27 27),Z4147,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1789,Z2676,Z3603⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3884,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1184 u32 32),Z2043,Z2832⟩,⟨⟨Z528,Z3978,Z528,Z528⟩,(R (R Z1477 u89 89) u125 125),Z2275,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u71 Z732 71),Z4080,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1637 96),Z2450,Z3353⟩,⟨⟨(R Z974 u52 52),Z4164,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1836,Z2692,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3759,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1039,Z1905,Z2756⟩,⟨⟨(R u1 Z370 1),Z3926,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1318 u89 89) u122 122),Z2135,Z2856⟩,⟨⟨Z579,Z4002,Z579,Z579⟩,Z1517,Z2359,Z3246⟩,⟨⟨Z854,Z4117,Z854,Z854⟩,Z1720,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3434⟩⟩,⟨⟨⟨Z161,Z3816,Z161,Z161⟩,(R u70 Z1089 70),Z1952,Z2784⟩,⟨⟨Z446,Z3944,Z446,Z446⟩,(R u96 (R u91 Z1402 91) 96),(R u105 Z2200 105),Z2892⟩,⟨⟨(R u6 Z648 6),(R Z4023 u45 45),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 (R u91 Z1565 91) 96),Z2389,(R u96 Z3299 96)⟩,⟨⟨Z889,(R Z4135 u45 45),Z889,Z889⟩,Z1763,(R (R Z2619 u52 52) u59 59),Z3510⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3864,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1139 71),Z2005,Z2804⟩,⟨⟨(R Z500 u27 27),Z3966,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u96 Z1418 96),Z2262,Z3095⟩,⟨⟨(R u7 Z694 7),Z4052,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1618 96),Z2422,Z3320⟩,⟨⟨(R u91 Z929 91),Z4151,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1799,Z2680,Z3620⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3901,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 Z1200 96),Z2051,Z2836⟩,⟨⟨Z538,Z3982,Z538,Z538⟩,Z1481,(R u105 Z2309 105),(R u61 (R Z3129 u45 45) 61)⟩,⟨⟨(R Z760 u32 32),Z4084,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u1 Z1644 1),(R (R Z2461 u44 44) u64 64),Z3376⟩,⟨Z978,Z1842,Z2696,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,Z1850,Z2729⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3908,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,(R u121 (R u105 Z2093 105) 121),Z2841⟩,⟨⟨Z554,Z3991,Z554,Z554⟩,Z1500,(R Z2326 u125 125),Z3198⟩,⟨⟨(R u96 Z784 96),Z4089,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u105 (R u65 Z1681 65) 105),Z2472,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3775,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),(R u6 Z1925 6),Z2766⟩,⟨⟨(R u65 Z405 65),Z3931,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1365 91),(R u105 Z2144 105),Z2875⟩,⟨⟨Z612,Z4007,Z612,Z612⟩,(R u96 Z1523 96),Z2367,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z866,Z4122,Z866,Z866⟩,Z1736,Z2583,Z3470⟩⟩,⟨⟨⟨Z188,Z3827,Z188,Z188⟩,(R u70 Z1099 70),(R u7 Z1978 7),Z2790⟩,⟨⟨Z460,Z3952,Z460,Z460⟩,(R u96 (R u91 Z1407 91) 96),Z2250,Z2907⟩,⟨⟨(R u70 Z664 70),Z4029,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1571 91),Z2409,Z3304⟩,⟨⟨Z897,Z4140,Z897,Z897⟩,Z1774,(R (R Z2641 u113 113) u123 123),Z3546⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3875,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),Z2025,Z2811⟩,⟨⟨Z507,Z3971,Z507,Z507⟩,(R u61 Z1437 61),Z2267,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),Z4058,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1626 96),Z2430,Z3333⟩,⟨⟨(R u91 Z939 91),Z4157,(R u91 Z939 91),(R u91 Z939 91)⟩,(R (R Z1824 u44 44) u52 52),Z2685,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,Z1884,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3917,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1292 u25 25) u58 58),(R u121 (R u105 Z2102 105) 121),Z2846⟩,⟨⟨Z560,Z3995,Z560,Z560⟩,(R u96 Z1509 96),Z2342,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4108,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1698,Z2484,Z3410⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),(R u70 Z1941 70),Z2771⟩,⟨⟨Z425,Z3935,Z425,Z425⟩,(R (R u91 Z1373 91) u123 123),Z2170,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z622,Z4011,Z622,Z622⟩,Z1534,Z2372,Z3292⟩,⟨⟨Z875,Z4127,Z875,Z875⟩,Z1745,(R (R Z2591 u113 113) u122 122),Z3488⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3854,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1105,(R u71 Z1994 71),Z2794⟩,⟨⟨Z469,Z3958,Z469,Z469⟩,(R u91 Z1411 91),Z2255,Z2911⟩,⟨⟨(R u70 Z673 70),Z4034,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1576,Z2413,(R u96 Z3308 96)⟩,⟨⟨Z905,Z4144,Z905,Z905⟩,Z1780,(R (R Z2646 u113 113) u123 123),Z3570⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3880,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1163,Z2038,Z2817⟩,⟨⟨(R u91 Z519 91),Z3975,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1462,Z2271,(R Z3104 u122 122)⟩,⟨⟨(R u71 Z727 71),Z4062,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1634 96),Z2434,Z3341⟩,⟨⟨Z952,Z4161,Z952,Z952⟩,Z1829,Z2689,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3749,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,Z1895,Z2753⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3922 u45 45),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1312,(R u121 (R u105 Z2109 105) 121),Z2853⟩,⟨⟨Z575,Z3999,Z575,Z575⟩,Z1513,Z2356,Z3211⟩,⟨⟨Z845,(R Z4114 u45 45),Z845,Z845⟩,Z1710,Z2541,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1076 6),(R u70 Z1949 70),Z2781⟩,⟨⟨Z434,Z3940,Z434,Z434⟩,Z1390,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2888⟩,⟨⟨Z633,Z4015,Z633,Z633⟩,(R u96 Z1562 96),Z2382,Z3296⟩,⟨⟨Z882,(R Z4132 u45 45),Z882,Z882⟩,Z1752,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3500⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3861,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1120 7),(R u71 Z2002 71),Z2801⟩,⟨⟨Z481,(R Z3962 u45 45),Z481,Z481⟩,Z1415,Z2259,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4046,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1615 96),Z2418,Z3317⟩,⟨⟨Z925,Z4148,Z925,Z925⟩,Z1794,Z2677,Z3608⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3897,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 Z1191 96),Z2045,Z2833⟩,⟨⟨Z529,Z3979,Z529,Z529⟩,(R Z1478 u125 125),(R u105 Z2303 105),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z739,(R Z4081 u45 45),Z739,Z739⟩,(R u96 Z1638 96),(R (R Z2456 u44 44) u64 64),Z3372⟩,⟨⟨(R Z975 u52 52),Z4165,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1837,Z2693,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3760,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1041,(R u6 Z1918 6),Z2758⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3927,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2857⟩,⟨⟨Z580,Z4003,Z580,Z580⟩,(R u96 Z1518 96),Z2361,Z3247⟩,⟨⟨Z856,Z4118,Z856,Z856⟩,Z1721,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3436⟩⟩,⟨⟨⟨Z162,Z3817,Z162,Z162⟩,(R u70 Z1091 70),(R u7 Z1965 7),Z2785⟩,⟨⟨Z450,Z3946,Z450,Z450⟩,(R u91 Z1403 91),(R u105 Z2209 105),Z2896⟩,⟨⟨(R u6 Z650 6),Z4024,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 (R u91 Z1566 91) 96),Z2390,(R u96 Z3300 96)⟩,⟨⟨Z892,(R Z4136 u45 45),Z892,Z892⟩,Z1768,Z2626,Z3512⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3866,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1142 71),Z2011,Z2805⟩,⟨⟨Z501,Z3967,Z501,Z501⟩,(R u96 Z1419 96),Z2263,Z3096⟩,⟨⟨(R u7 Z695 7),(R Z4054 u45 45),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1620 96),Z2424,Z3321⟩,⟨⟨Z931,Z4152,Z931,Z931⟩,Z1800,Z2681,Z3633⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3902,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1202,Z2054,Z2837⟩,⟨⟨(R Z550 u44 44),Z3983,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1486,Z2311,Z3158⟩,⟨⟨(R u96 Z771 96),Z4085,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u65 Z1670 65),Z2465,Z3378⟩,⟨Z981,Z1846,Z2697,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,Z1851,Z2730⟩,⟨⟨Z315,Z3911,Z315,Z315⟩,Z1283,(R u121 (R u105 Z2096 105) 121),Z2843⟩,⟨⟨Z556,Z3992,Z556,Z556⟩,(R Z1502 u32 32),Z2329,Z3200⟩,⟨⟨Z787,Z4102,Z787,Z787⟩,(R u105 (R u65 Z1684 65) 105),Z2479,Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3776,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),(R u70 Z1935 70),Z2767⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3932,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u105 Z2147 105),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z616,Z4008,Z616,Z616⟩,Z1525,Z2368,(R Z3261 u125 125)⟩,⟨⟨Z868,(R Z4123 u45 45),Z868,Z868⟩,Z1741,Z2586,Z3471⟩⟩,⟨⟨⟨Z189,Z3828,Z189,Z189⟩,(R u70 Z1100 70),(R u71 Z1988 71),Z2791⟩,⟨⟨Z463,Z3955,Z463,Z463⟩,(R u96 (R u91 Z1408 91) 96),Z2252,Z2908⟩,⟨⟨(R u70 Z667 70),Z4030,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1572 91),Z2410,(R u96 Z3305 96)⟩,⟨⟨Z898,Z4141,Z898,Z898⟩,Z1775,(R (R Z2642 u113 113) u123 123),Z3550⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3876,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),Z2028,Z2812⟩,⟨⟨(R u91 Z510 91),Z3972,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1449 u25 25),Z2268,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4059,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1628 96),Z2431,Z3335⟩,⟨⟨(R u91 Z942 91),Z4158,(R u91 Z942 91),(R u91 Z942 91)⟩,(R (R Z1825 u44 44) u52 52),Z2686,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1003,Z1886,(R Z2750 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3918,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1293 u25 25) u58 58),(R u121 (R u105 Z2104 105) 121),Z2847⟩,⟨⟨Z566,Z3996,Z566,Z566⟩,(R u96 Z1510 96),Z2345,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4109,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1701,Z2485,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1071 6),(R u70 Z1944 70),Z2777⟩,⟨⟨Z428,Z3936,Z428,Z428⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2188,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z625,Z4012,Z625,Z625⟩,(R (R Z1555 u27 27) u32 32),Z2374,Z3293⟩,⟨⟨Z876,Z4128,Z876,Z876⟩,Z1746,(R (R Z2592 u113 113) u122 122),Z3489⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3858,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1110,(R u71 Z1997 71),Z2796⟩,⟨⟨Z472,Z3959,Z472,Z472⟩,(R u96 Z1412 96),Z2256,Z3052⟩,⟨⟨(R u70 Z674 70),(R Z4039 u45 45),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1578 91),Z2414,(R u96 Z3309 96)⟩,⟨⟨Z911,Z4145,Z911,Z911⟩,Z1784,Z2674,Z3591⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3881,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1170,Z2039,Z2823⟩,⟨⟨Z522,Z3976,Z522,Z522⟩,Z1468,Z2272,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u71 Z729 71),Z4078,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1635 96),Z2435,Z3351⟩,⟨⟨Z957,Z4162,Z957,Z957⟩,Z1830,Z2690,Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1035,(R Z1900 u69 69),Z2754⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3924,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1316 u89 89),(R u105 Z2112 105),Z2854⟩,⟨⟨Z577,Z4000,Z577,Z577⟩,Z1514,Z2357,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z847,Z4115,Z847,Z847⟩,Z1715,Z2560,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3791,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1077 6),(R u70 Z1950 70),Z2782⟩,⟨⟨Z437,Z3942,Z437,Z437⟩,Z1391,(R u105 Z2197 105),Z2889⟩,⟨⟨(R u6 Z644 6),Z4016,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1563 96),Z2387,(R u96 Z3297 96)⟩,⟨⟨Z884,(R Z4133 u45 45),Z884,Z884⟩,Z1754,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3501⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3862,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),(R u71 Z2003 71),Z2802⟩,⟨⟨Z487,Z3964,Z487,Z487⟩,Z1416,Z2260,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z686,Z4047,Z686,Z686⟩,(R u96 Z1616 96),Z2419,Z3318⟩,⟨⟨(R u91 Z926 91),Z4149,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1796,Z2678,Z3610⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3898,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u96 Z1194 96),Z2048,Z2834⟩,⟨⟨Z530,Z3980,Z530,Z530⟩,(R (R Z1479 u89 89) u125 125),Z2306,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z746,Z4082,Z746,Z746⟩,(R u96 Z1639 96),(R (R Z2458 u44 44) u64 64),Z3373⟩,⟨⟨(R Z976 u52 52),Z4166,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1839,Z2694,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3761,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1043,(R u6 Z1920 6),Z2759⟩,⟨⟨(R u65 Z396 65),Z3928,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2858⟩,⟨⟨Z592,Z4004,Z592,Z592⟩,(R u96 Z1519 96),Z2363,Z3257⟩,⟨⟨Z858,Z4119,Z858,Z858⟩,Z1722,(R (R Z2567 u52 52) u58 58),Z3437⟩⟩,⟨⟨⟨Z163,Z3823,Z163,Z163⟩,(R u70 Z1093 70),(R u7 Z1967 7),Z2786⟩,⟨⟨Z453,Z3947,Z453,Z453⟩,(R u91 Z1404 91),(R u105 Z2211 105),Z2898⟩,⟨⟨(R u6 Z651 6),Z4025,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 (R u91 Z1567 91) 96),Z2392,Z3301⟩,⟨⟨Z894,(R Z4137 u45 45),Z894,Z894⟩,Z1769,Z2627,Z3514⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3868,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1146 71),Z2016,Z2806⟩,⟨⟨(R u91 Z503 91),Z3968,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u96 Z1420 96),Z2264,Z3097⟩,⟨⟨(R u7 Z703 7),Z4055,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1622 96),Z2425,Z3327⟩,⟨⟨(R u91 Z933 91),Z4153,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1803,Z2682,Z3635⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3904,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1204 96),Z2059,Z2838⟩,⟨⟨(R Z551 u44 44),Z3984,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1487,(R u105 Z2313 105),(R u61 Z3166 61)⟩,⟨⟨(R u96 Z775 96),Z4086,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u65 Z1673 65),Z2467,Z3380⟩,⟨Z984,Z1847,Z2698,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
