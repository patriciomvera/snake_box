import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2477753 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506473) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (lf 96114251522628260181950494) (lf 1603340847750594596)) (node (node (lf 1433745) (lf 3375461) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 136355548954736) (lf 4094009387) (lf 4094009387)) (lf 1646665) (lf 1941613)) (node (node (lf 6715326495144419672198) (lf 10200743941) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840803) (lf 13893198023) (lf 9372026984762365821102)) (node (node (lf 6375612447) (lf 10201735192) (lf 6375612447) (lf 6375612447)) (lf 136901614297257) (lf 12765570287405265141786) (lf 2089201))) (node (node (node (lf 172037) (lf 3359031) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 117660227125306) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969646010400) (lf 1612349146651181094)) (node (node (lf 1450129) (lf 3195245) (lf 1450129) (lf 1450129)) (lf 12684992677) (lf 936859236700815496) (lf 110016382146554406048989228)) (node (node (lf 101715094446217) (lf 15301640197) (lf 101715094446217) (lf 101715094446217)) (lf 101167217803412) (lf 14027432137) (lf 8892402629997261095088)) (node (node (lf 14966841503) (lf 15302008932) (lf 14966841503) (lf 14966841503)) (lf 11584834534455803985946) (lf 2072797) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 138551887888456) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55530505150531) (lf 128108608659625)) (node (node (lf 29139004465171) (lf 3473779) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 1679437) (lf 9298240007367613317292)) (node (node (lf 120407194837147) (lf 1187975) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 1761367) (lf 1925339)) (node (node (lf 3422871587) (lf 102264782405656) (lf 3422871587) (lf 3422871587)) (lf 8389107765) (lf 14967070927) (lf 3244303))) (node (node (node (lf 9887797121271134814212) (lf 3342667) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 139652607492186) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687883331) (lf 136904835670185)) (node (node (lf 47832447000599) (lf 3473789) (lf 47832447000599) (lf 47832447000599)) (lf 7583703081) (lf 15906480325) (lf 69826438291535)) (node (node (lf 6241624093) (lf 14630838362) (lf 6241624093) (lf 6241624093)) (lf 66524279136281) (lf 122060220711062) (lf 69826438225983)) (node (node (lf 88255274378863047984037892) (lf 119858042454056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135011022027194524) (lf 1810641) (lf 3178785)))) (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 102266795671606) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833775) (lf 130307766132933)) (node (node (lf 1695879) (lf 3506533) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 139654620758136) (lf 7315267629) (lf 7315267629)) (lf 5436416069) (lf 62129722712109)) (node (node (lf 18143619768341) (lf 12080021509) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834789) (lf 16040714439) (lf 62129856946225)) (node (node (lf 4228112407) (lf 12080783412) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 1810525) (lf 2040049))) (node (node (node (lf 1220741) (lf 3522871) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 128655343566906) (lf 127005875298467) (lf 127005875298467)) (lf 1597507) (lf 131407277777095)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 50032947060803) (lf 132507057873069)) (node (node (lf 828750302635278472) (lf 15704342533) (lf 828750302635278472) (lf 828750302635278472)) (lf 34638441930791) (lf 6107619411) (lf 203416228479026)) (node (node (lf 2214830105) (lf 15704662122) (lf 2214830105) (lf 2214830105)) (lf 855787295844155546) (lf 16980353229) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 3178821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 126458199326806) (lf 101716168335497) (lf 101716168335497)) (lf 125907571876035) (lf 136904835915977)) (node (node (lf 10268876947) (lf 3408249) (lf 10268876947) (lf 10268876947)) (lf 12819226795) (lf 5436448837) (lf 62129856929871)) (node (node (lf 837756402579759250) (lf 11275395112) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 6376054807) (lf 2072701)) (node (node (lf 11476967587) (lf 125354526933016) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 14967038111) (lf 3424531))) (node (node (node (lf 1679517) (lf 3359063) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 136354743648356) (lf 129204361732267) (lf 129204361732267)) (lf 118210990497987) (lf 9150634525732254580904)) (node (node (lf 84023517546404981246148614) (lf 3408255) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030833321) (lf 5436465223) (lf 132507192090855)) (node (node (lf 14832345243) (lf 15436144742) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 8120770585) (lf 1720444884026638398)) (node (node (lf 125905424130211) (lf 131952670539816) (lf 125905424130211) (lf 125905424130211)) (lf 4228341791) (lf 6913040483) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 125356540198966) (lf 56628540203047) (lf 56628540203047)) (lf 1144019321196232862) (lf 129757943210180)) (node (node (lf 927837191354318982) (lf 3424615) (lf 927837191354318982) (lf 927837191354318982)) (lf 90673421238059478307651620) (lf 128106595147973) (lf 68726792478765)) (node (node (lf 2214797333) (lf 12482723845) (lf 2214797333) (lf 2214797333)) (lf 11363446580124630417428) (lf 62127843434573) (lf 13577312605488510795824)) (node (node (lf 10805829787) (lf 12483436602) (lf 10805829787) (lf 10805829787)) (lf 1116994424628740248) (lf 1567320846287601692) (lf 3195139))) (node (node (node (lf 73735) (lf 3440955) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 139650460008506) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5033746499) (lf 130857454854342)) (node (node (lf 5570256915) (lf 3408241) (lf 5570256915) (lf 5570256915)) (lf 7449485359) (lf 58829979607107) (lf 139104396091621)) (node (node (lf 50029725442067) (lf 16643981317) (lf 50029725442067) (lf 50029725442067)) (lf 93694038668630720082395158) (lf 6107586579) (lf 16712007864)) (node (node (lf 10805813401) (lf 16644186232) (lf 10805813401) (lf 10805813401)) (lf 8389107771) (lf 69825364451415) (lf 3178765))) (node (node (node (lf 368657) (lf 3211591) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 138552827412566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15369576645) (lf 132506789388489)) (node (node (lf 12147957909) (lf 3506553) (lf 12147957909) (lf 12147957909)) (lf 16040583343) (lf 7315497029) (lf 62129856897071)) (node (node (lf 2214830107) (lf 12214919222) (lf 2214830107) (lf 2214830107)) (lf 31339772813353) (lf 47834326425623) (lf 208915598639164)) (node (node (lf 29139809902627) (lf 136349643374616) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 122610245099679) (lf 3227927))) (node (node (node (lf 385041) (lf 3359067) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 131956831289446) (lf 129204361715875) (lf 129204361715875)) (lf 127008023060679) (lf 61030211084331)) (node (node (lf 118207768879251) (lf 3539327) (lf 118207768879251) (lf 118207768879251)) (lf 1080961228892078224) (lf 6375989323) (lf 132507192058063)) (node (node (lf 12684861589) (lf 16107233392) (lf 12684861589) (lf 12684861589)) (lf 8120639529) (lf 52233044189211) (lf 2089151)) (node (node (lf 99517413531813) (lf 100067638165556) (lf 99517413531813) (lf 99517413531813)) (lf 8523341879) (lf 7181492323) (lf 3211559)))) (node (node (node (node (lf 1597603) (lf 3391797) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 136351656640566) (lf 96218610196643) (lf 96218610196643)) (lf 4094107697) (lf 1062977070777794724)) (node (node (lf 401425) (lf 3359083) (lf 401425) (lf 401425)) (lf 15906218155) (lf 128106595147913) (lf 68727060930637)) (node (node (lf 84122774184073) (lf 14362001413) (lf 84122774184073) (lf 84122774184073)) (lf 101716973625493) (lf 114912858317001) (lf 16175177961)) (node (node (lf 12819095707) (lf 14362484822) (lf 12819095707) (lf 12819095707)) (lf 34638710399019) (lf 14832853197) (lf 3293443))) (node (node (node (lf 1122439) (lf 3375425) (lf 1122439) (lf 1122439)) (node (lf 31339370061863) (lf 126457259802696) (lf 31339370061863) (lf 31339370061863)) (lf 13624729795) (lf 130857387475110)) (node (node (lf 10403111059) (lf 3539313) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 981897982156300482) (lf 139104127590573)) (node (node (lf 50031738707987) (lf 17046683653) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835849238) (lf 1802388) (lf 2072763)) (node (node (lf 2885984291) (lf 17046839422) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 69825364418639) (lf 3293453))) (node (node (node (lf 630789) (lf 3490121) (lf 630789) (lf 630789)) (node (lf 1400875) (lf 128657491050586) (lf 1400875) (lf 1400875)) (lf 56629748359235) (lf 128108474212521)) (node (node (lf 30238247673875) (lf 3375485) (lf 30238247673875) (lf 30238247673875)) (lf 7583703087) (lf 15906480331) (lf 61030076833871)) (node (node (lf 4093911069) (lf 13422878792) (lf 4093911069) (lf 4093911069)) (lf 3825655833) (lf 122060220711062) (lf 2072797)) (node (node (lf 55528357437477) (lf 100066832859176) (lf 55528357437477) (lf 55528357437477)) (lf 851282596235411612) (lf 1827037) (lf 3195163))) (node (node (node (lf 647175) (lf 3277151) (lf 647175) (lf 647175)) (node (lf 1053944578930204834) (lf 131957099724906) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7896134315035445444742) (lf 13355938164705535475754)) (node (node (lf 100615985488019) (lf 139269) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 14027448523) (lf 140203773452495)) (node (node (lf 1302559) (lf 16912539772) (lf 1302559) (lf 1302559)) (lf 101717107974313) (lf 52232909905947) (lf 17114587327)) (node (node (lf 6641602578041397330052) (lf 119858847760436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705583) (lf 7181459491) (lf 3375401))))) (node (node (node (node (node (lf 286725) (lf 3522857) (lf 286725) (lf 286725)) (node (lf 30239321546787) (lf 136351522422836) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 1603336999258325028)) (node (node (lf 1695889) (lf 3391845) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 138554572243056) (lf 7315234859) (lf 7315234859)) (lf 44535120453701) (lf 62129722712165)) (node (node (lf 7895918115861830975622) (lf 10201636888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959840787) (lf 14966972619) (lf 9372026984762097385646)) (node (node (lf 2080595991) (lf 11274616849) (lf 2080595991) (lf 2080595991)) (lf 136901614297241) (lf 14832853147) (lf 16980582641))) (node (node (node (lf 303109) (lf 3408183) (lf 303109) (lf 303109)) (node (lf 127005875314855) (lf 119859250413626) (lf 127005875314855) (lf 127005875314855)) (lf 1441185969645944864) (lf 1612345298024710182)) (node (node (lf 1712273) (lf 3309933) (lf 1712273) (lf 1712273)) (lf 15906218149) (lf 1044945627757707400) (lf 110016824881924623630434348)) (node (node (lf 720660063086346376) (lf 15301910628) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366241058964) (lf 16174948557) (lf 811091)) (node (node (lf 1318945) (lf 15435874321) (lf 1318945) (lf 1318945)) (lf 11584825526706189451290) (lf 1810589) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145800) (lf 139651399532616) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 55530505183301) (lf 136905372803303)) (node (node (lf 29139004497941) (lf 3539315) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 5167996997) (lf 1957999)) (node (node (lf 102814874558611) (lf 10200743943) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168998) (lf 6376054867) (lf 1925307)) (node (node (lf 3422904355) (lf 109961363914776) (lf 3422904355) (lf 3422904355)) (lf 8389107757) (lf 14967070879) (lf 3260687))) (node (node (node (lf 1417361) (lf 3178833) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 126459138850916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687948871) (lf 9150666052579048063176)) (node (node (lf 47832446984211) (lf 3539325) (lf 47832446984211) (lf 47832446984211)) (lf 91882494582086001678942224) (lf 15906611405) (lf 69826438291503)) (node (node (lf 10805813403) (lf 15301640199) (lf 10805813403) (lf 10805813403)) (lf 3825639465) (lf 8120885321) (lf 210015244632158)) (node (node (lf 88255274414894044026257412) (lf 125355600674856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1564735) (lf 1810593) (lf 3211553)))) (node (node (node (node (lf 548899) (lf 3260715) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 109963377180726) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833759) (lf 130307766132901)) (node (node (lf 1433759) (lf 3539301) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 139654889193596) (lf 4094009381) (lf 4094009381)) (lf 44535120437257) (lf 68726792478821)) (node (node (lf 18143619768329) (lf 12080685108) (lf 18143619768329) (lf 18143619768329)) (lf 29140480991253) (lf 16040845519) (lf 1657386792662171728)) (node (node (lf 6375596055) (lf 12214255633) (lf 6375596055) (lf 6375596055)) (lf 136901614182553) (lf 68725718605901) (lf 139654890193136))) (node (node (node (lf 1351813) (lf 3178809) (lf 1351813) (lf 1351813)) (node (lf 127005875364007) (lf 131953878499386) (lf 127005875364007) (lf 127005875364007)) (lf 4765294659) (lf 131407277777063)) (node (node (lf 3422724115) (lf 3309935) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 58829979623499) (lf 139104127639781)) (node (node (lf 828750302635262088) (lf 15704563818) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339772698647) (lf 5839151171) (lf 2039929)) (node (node (lf 10625473221738958618640) (lf 16107044881) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1548349) (lf 16980353181) (lf 3211529))) (node (node (node (lf 7379382255801213173892) (lf 3195205) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 128657222615126) (lf 128105521160359) (lf 128105521160359)) (lf 13758931139) (lf 136904835915945)) (node (node (lf 10537312403) (lf 3424633) (lf 10537312403) (lf 10537312403)) (lf 16040452267) (lf 6241787981) (lf 62129856929839)) (node (node (lf 981871590655615122) (lf 12080021511) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465886920854) (lf 5839052823) (lf 68726792364093)) (node (node (lf 11476983971) (lf 126454038577176) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 17114587343) (lf 3227925))) (node (node (node (lf 1679533) (lf 3424599) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 138553766936676) (lf 102815948431523) (lf 102815948431523)) (lf 127007083520195) (lf 9150666052579047833768)) (node (node (lf 84023517546408279781031942) (lf 3441023) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 797232803100295312) (lf 6376005711) (lf 132507192090831)) (node (node (lf 10805813397) (lf 15704342535) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 99517413499043) (lf 136350717116456) (lf 99517413499043) (lf 99517413499043)) (lf 8523341883) (lf 7181475939) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 126456051843126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1144019320927797406) (lf 129757943210148)) (node (node (lf 1187857) (lf 3457383) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 110514274869385) (lf 68727060930661)) (node (node (lf 3825410069) (lf 12483338298) (lf 3825410069) (lf 3825410069)) (lf 11363464594523139899412) (lf 62127843434569) (lf 1657386792661942320)) (node (node (lf 10805829783) (lf 13422362641) (lf 10805829783) (lf 10805829783)) (lf 1116994424628641944) (lf 1810651) (lf 3219847))) (node (node (node (lf 188423) (lf 3522875) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 117661166649416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97322144410151951708749891) (lf 130857454854310)) (node (node (lf 82814444134824463330082835) (lf 3441009) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3154468903) (lf 12175256455500821782594) (lf 132507057823949)) (node (node (lf 50031738724379) (lf 16644087928) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835947558) (lf 14832672917) (lf 2089213)) (node (node (lf 725166411895472272) (lf 16912449553) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504365) (lf 52232909938719) (lf 3195149))) (node (node (node (lf 630801) (lf 3342663) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 139652339056726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15369609413) (lf 132506789388457)) (node (node (lf 12147990677) (lf 3539321) (lf 12147990677) (lf 12147990677)) (lf 8781505959783715651750) (lf 7315628109) (lf 69826572574799)) (node (node (lf 1946378261) (lf 12482723847) (lf 1946378261) (lf 1946378261)) (lf 31339772813337) (lf 12617996332616565440534) (lf 1711436585126035516)) (node (node (lf 55528088969251) (lf 138548666662936) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 140202699579599) (lf 3424537))) (node (node (node (lf 647185) (lf 3391835) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 136354877866086) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393151171) (lf 59930565173291)) (node (node (lf 100615985504407) (lf 57349) (lf 100615985504407) (lf 100615985504407)) (lf 3691421747) (lf 7449731147) (lf 132507192058031)) (node (node (lf 14832345237) (lf 16643981319) (lf 14832345237) (lf 14832345237)) (lf 8120639513) (lf 51133398278219) (lf 17114718431)) (node (node (lf 125905692598437) (lf 102266661453876) (lf 125905692598437) (lf 125905692598437)) (lf 8523341871) (lf 6913024067) (lf 3227943)))) (node (node (node (node (lf 873787397950718084) (lf 3424565) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 138550679928886) (lf 100616656707747) (lf 100616656707747)) (lf 4094042145) (lf 1892455)) (node (node (lf 663569) (lf 3391851) (lf 663569) (lf 663569)) (lf 11879686309) (lf 128107132035269) (lf 68727060930605)) (node (node (lf 101715094462613) (lf 14362386518) (lf 101715094462613) (lf 101715094462613)) (lf 103915996881045) (lf 14027448521) (lf 16175177937)) (node (node (lf 14966579355) (lf 14630469649) (lf 14966579355) (lf 14966579355)) (lf 32439015923739) (lf 16980353243) (lf 3326211))) (node (node (node (lf 1237127) (lf 3408193) (lf 1237127) (lf 1237127)) (node (lf 89462576903014139050622984) (lf 128656283091016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 111063963566275) (lf 132506789404901)) (node (node (lf 84672462880915) (lf 3359091) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 1053955576194228418) (lf 9298240007368016167116)) (node (node (lf 10404224882845128286226) (lf 17046741118) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579116744491030) (lf 1605780) (lf 2089195)) (node (node (lf 3422855203) (lf 92369177608216) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 69825364418591) (lf 3326221))) (node (node (node (lf 368669) (lf 3162443) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 131956025983066) (lf 58827831877675) (lf 58827831877675)) (lf 56630151028807) (lf 136905372803273)) (node (node (lf 47830433718291) (lf 3391869) (lf 47830433718291) (lf 47830433718291)) (lf 3288703017) (lf 14027432133) (lf 61030076833839)) (node (node (lf 6241394717) (lf 14362001415) (lf 6241394717) (lf 6241394717)) (lf 8120639543) (lf 14899929238) (lf 2072765)) (node (node (lf 55528894308389) (lf 102265856147496) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429913260) (lf 14967087265) (lf 3244315))) (node (node (node (lf 647199) (lf 3318163) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 136355146301546) (lf 1417261) (lf 1417261)) (lf 8486430125394151096454) (lf 13355929156955920744490)) (node (node (lf 118208171532435) (lf 1187845) (lf 118208171532435) (lf 118208171532435)) (lf 3959873587) (lf 14027448519) (lf 140203773452463)) (node (node (lf 2214846491) (lf 17046683655) (lf 2214846491) (lf 2214846491)) (lf 101717107974297) (lf 12765570287955625001034) (lf 17114833137)) (node (node (lf 8412490009117514285188) (lf 125356405981236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705567) (lf 1876069) (lf 3408169))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 548869) (lf 548869)) (node (lf 56627600613411) (lf 138550545711156) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 13134568224772871192612)) (node (node (lf 1302663) (lf 3424613) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 139654083887216) (lf 3288703013) (lf 3288703013)) (lf 40136939708425) (lf 68727060930667)) (node (node (lf 7896026205551422750854) (lf 11274616837) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1482805) (lf 16040714443) (lf 1974385)) (node (node (lf 4228112411) (lf 11275477032) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 14967070923) (lf 2072825))) (node (node (node (lf 565253) (lf 3424567) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 125356808634426) (lf 100617059360931) (lf 100617059360931)) (lf 1441185969377509408) (lf 1612349146650951718)) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 1044949476249747592) (lf 132507057873125)) (node (node (lf 828750302635278484) (lf 15435874309) (lf 828750302635278484) (lf 828750302635278484)) (lf 846777897163456660) (lf 16174948553) (lf 811059)) (node (node (lf 2214846493) (lf 15436226662) (lf 2214846493) (lf 2214846493)) (lf 11584834533905444192282) (lf 16980353229) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 3424579) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724719606218129416) (lf 119861129461846) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11953832472922519257092) (lf 132506789404873)) (node (node (lf 10182728842672787832836) (lf 3252619) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040468655) (lf 6241755211) (lf 62129856929895)) (node (node (lf 102815008776339) (lf 10201653272) (lf 102815008776339) (lf 102815008776339)) (lf 104465954168982) (lf 5839151175) (lf 1794235)) (node (node (lf 6644129827) (lf 117657945423896) (lf 6644129827) (lf 6644129827)) (lf 8389107741) (lf 14967038159) (lf 3293455))) (node (node (node (lf 1679505) (lf 3211601) (lf 1679505) (lf 1679505)) (node (lf 10994736881380318601250) (lf 128658162139236) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 98530627489893313900199942) (lf 9150666052579048063144)) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (lf 97318524526761) (lf 1695823) (lf 110620845065368920025317422)) (node (node (lf 10537361557) (lf 15301927012) (lf 10537361557) (lf 10537361557)) (lf 3825639449) (lf 5839069209) (lf 210015244632126)) (node (node (lf 95119098552483) (lf 126455112319016) (lf 95119098552483) (lf 95119098552483)) (lf 4228341815) (lf 1712289) (lf 3277089)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 117659958689846) (lf 56628003266595) (lf 56628003266595)) (lf 1144019321196298414) (lf 128108474179749)) (node (node (lf 1695903) (lf 3359079) (lf 1695903) (lf 1695903)) (lf 7315234853) (lf 12101424440460528091144) (lf 59930565189677)) (node (node (lf 2214797335) (lf 12214255621) (lf 2214797335) (lf 2214797335)) (lf 11363464596172608782372) (lf 8781650092566125297862) (lf 1657386792662171696)) (node (node (lf 6375858207) (lf 12215001142) (lf 6375858207) (lf 6375858207)) (lf 833265998702641304) (lf 68725718605853) (lf 3162371))) (node (node (node (lf 1613957) (lf 3359035) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 136351925076026) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033730115) (lf 128108608413863)) (node (node (lf 1812127763) (lf 3342703) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 50033081278531) (lf 130307900350669)) (node (node (lf 1269787) (lf 16107044869) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 5839151123) (lf 25233924152)) (node (node (lf 10805829789) (lf 16107315312) (lf 10805829789) (lf 10805829789)) (lf 4094124085) (lf 1826911) (lf 3227913))) (node (node (node (lf 7379454313395251101828) (lf 3293509) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 131955757547606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15369543875) (lf 128108608430249)) (node (node (lf 12147925139) (lf 3449251) (lf 12147925139) (lf 12147925139)) (lf 12819226791) (lf 7315529805) (lf 69826572574823)) (node (node (lf 981886983952629915) (lf 12080701492) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 52232641470535) (lf 208915598770268)) (node (node (lf 93469629776035) (lf 128653061865496) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665309) (lf 17114587295) (lf 3277077))) (node (node (node (lf 918828892453732484) (lf 3473751) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 139653278580836) (lf 129204227498147) (lf 129204227498147)) (lf 118211393167559) (lf 9150666052578913616040)) (node (node (lf 87421443301523) (lf 3473791) (lf 87421443301523) (lf 87421443301523)) (lf 1080961229026328720) (lf 7449747535) (lf 132507192090799)) (node (node (lf 12684894365) (lf 15704580202) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 52233044189267) (lf 2089199)) (node (node (lf 125905692565667) (lf 138549740404776) (lf 125905692565667) (lf 125905692565667)) (lf 4228309039) (lf 6778806339) (lf 3309861)))) (node (node (node (node (lf 1335443) (lf 3309873) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 128655075131446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228358193) (lf 127558718357668)) (node (node (lf 139273) (lf 3506535) (lf 139273) (lf 139273)) (lf 11611234469) (lf 128107132035271) (lf 62129722662989)) (node (node (lf 84626873552489231146975240) (lf 13422362629) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608667668) (lf 62127843418185) (lf 1657386792527724592)) (node (node (lf 12819112095) (lf 13422960712) (lf 12819112095) (lf 12819112095)) (lf 1116994424494424216) (lf 16980353243) (lf 3227907))) (node (node (node (lf 319495) (lf 3162431) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 119860189937736) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 127558852591782)) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 12175328513094859710530) (lf 132507057823917)) (node (node (lf 50029859659795) (lf 16912449541) (lf 50029859659795) (lf 50029859659795)) (lf 11437260579666835947542) (lf 1802436) (lf 2072811)) (node (node (lf 1335331) (lf 16912621692) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 69825364451407) (lf 3244301))) (node (node (node (lf 237573) (lf 3424585) (lf 237573) (lf 237573)) (node (lf 8560118009301034123400) (lf 125358956118106) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412634141899923931268) (lf 136904835899593)) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1450033) (lf 13758980293) (lf 69826572574767)) (node (node (lf 6241361947) (lf 12483354682) (lf 6241361947) (lf 6241361947)) (lf 66524279136309) (lf 122609976533143) (lf 1711436585126035516)) (node (node (lf 55528894275619) (lf 139648178307096) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 140202699579551) (lf 3490073))) (node (node (node (lf 253959) (lf 3277149) (lf 253959) (lf 253959)) (node (lf 1053937981860438178) (lf 138553901154406) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023044291) (lf 61030076801067)) (node (node (lf 118208171548823) (lf 1105925) (lf 118208171548823) (lf 118208171548823)) (lf 3959857203) (lf 6375989319) (lf 131407411994831)) (node (node (lf 14832607389) (lf 16644104312) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 51133398278171) (lf 17114587327)) (node (node (lf 125906229469349) (lf 109963242962996) (lf 125906229469349) (lf 125906229469349)) (lf 8523341855) (lf 6913024035) (lf 3309863)))) (node (node (node (node (lf 1089541) (lf 3473717) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 139650191573046) (lf 127004935774371) (lf 127004935774371)) (lf 3825606689) (lf 61029808365607)) (node (node (lf 1187977) (lf 3441003) (lf 1187977) (lf 1187977)) (lf 12685025453) (lf 128106595131529) (lf 68726792429645)) (node (node (lf 101715631349911) (lf 14630469637) (lf 101715631349911) (lf 101715631349911)) (lf 103366442524836) (lf 132505178595529) (lf 16175145169)) (node (node (lf 12819095703) (lf 14630920282) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051498) (lf 14832853149) (lf 3350935))) (node (node (node (lf 1368199) (lf 3440961) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145828) (lf 131954818023496) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1613893) (lf 136904835916005)) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 1053962173398221003) (lf 9298240007368016167084)) (node (node (lf 10404368998033204142098) (lf 1187847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091751) (lf 14765555860) (lf 2089179)) (node (node (lf 6644080675) (lf 98966247473176) (lf 6644080675) (lf 6644080675)) (lf 4094074925) (lf 12913148743045081579550) (lf 3162383))) (node (node (node (lf 630813) (lf 3195211) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 136354072559706) (lf 58827831894059) (lf 58827831894059)) (lf 56630687899719) (lf 136905372803241)) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (lf 62125695672361) (lf 15906513101) (lf 69826438324303)) (node (node (lf 4093878293) (lf 14362402902) (lf 4093878293) (lf 4093878293)) (lf 31339772715033) (lf 14430027926) (lf 16980353213)) (node (node (lf 55528894341157) (lf 109962437656616) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022429913244) (lf 1827025) (lf 3277083))) (node (node (node (lf 9961593105864873607174) (lf 3342687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 138554169589866) (lf 3288703019) (lf 3288703019)) (lf 8486466154191170060422) (lf 13355938164155175485482)) (node (node (lf 118209782145171) (lf 1089553) (lf 118209782145171) (lf 118209782145171)) (lf 3691405347) (lf 14966989007) (lf 9372026984762366017742)) (node (node (lf 2214846487) (lf 17046757502) (lf 2214846487) (lf 2214846487)) (lf 136901614297269) (lf 12765570287955625000986) (lf 2089213)) (node (node (lf 8412526040113556504708) (lf 126455917625396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216672815) (lf 59930162520101) (lf 3424553))))) (node (node (node (node (node (lf 286727) (lf 3195179) (lf 286727) (lf 286727)) (node (lf 30239724216359) (lf 139650057355316) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 1603340847750348836)) (node (node (lf 1433735) (lf 3457381) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 138555109113976) (lf 4094042157) (lf 4094042157)) (lf 5436416071) (lf 62129722712141)) (node (node (lf 1253401) (lf 11275378728) (lf 1253401) (lf 1253401)) (lf 33538930286643) (lf 14966972615) (lf 62129856946257)) (node (node (lf 6375596059) (lf 12080021521) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 999920078253801626) (lf 2072817))) (node (node (node (lf 1122437) (lf 3473719) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 126456320278586) (lf 127005338427555) (lf 127005338427555)) (lf 1441184869865881632) (lf 13208364209366475784230)) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 1044949476249731208) (lf 132507057873101)) (node (node (lf 828746454143238280) (lf 15436128358) (lf 828746454143238280) (lf 828746454143238280)) (lf 1499191) (lf 8855378520966094717072) (lf 679987)) (node (node (lf 2214846489) (lf 15704342545) (lf 2214846489) (lf 2214846489)) (lf 12819325083) (lf 16980353181) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3490115) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 125358687682646) (lf 101716168335525) (lf 101716168335525)) (lf 13490495683) (lf 132506789404841)) (node (node (lf 99516071190675) (lf 3375481) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 7315497035) (lf 69826572574827)) (node (node (lf 120407194820755) (lf 11274616839) (lf 120407194820755) (lf 120407194820755)) (lf 101167352037526) (lf 6376054855) (lf 1144052859522465978)) (node (node (lf 11208532131) (lf 119856968712216) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 17114587351) (lf 3326223))) (node (node (node (lf 1417373) (lf 3342673) (lf 1417373) (lf 1417373)) (node (lf 96218878664867) (lf 131956697071716) (lf 96218878664867) (lf 96218878664867)) (lf 98531217785703672605851654) (lf 8855486620552901755048)) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030849705) (lf 5436465227) (lf 110621361574202983892762670)) (node (node (lf 12684861595) (lf 15435874311) (lf 12684861595) (lf 12684861595)) (lf 8120639541) (lf 8120885273) (lf 210015244501054)) (node (node (lf 99517145063587) (lf 128654135607336) (lf 99517145063587) (lf 99517145063587)) (lf 4228341807) (lf 122060556337312) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 119858981978166) (lf 56628540137507) (lf 56628540137507)) (lf 1144019321196298398) (lf 130307497435301)) (node (node (lf 1695919) (lf 3408231) (lf 1695919) (lf 1695919)) (lf 7315365933) (lf 114912455614661) (lf 68726792478797)) (node (node (lf 3825410071) (lf 12214902838) (lf 3825410071) (lf 3825410071)) (lf 11363464596172608782356) (lf 1712209) (lf 13577312605488510795824)) (node (node (lf 86441664369572614550798358) (lf 12482723857) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1116994424628740264) (lf 1567303803656044572) (lf 3187075))) (node (node (node (lf 1105927) (lf 3391803) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 138550948364346) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5570601027) (lf 131407143297191)) (node (node (lf 5570224147) (lf 3375473) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 58829979639883) (lf 130307900350637)) (node (node (lf 32437673631771) (lf 16107217008) (lf 32437673631771) (lf 32437673631771)) (lf 34638307581975) (lf 6107586627) (lf 16712016057)) (node (node (lf 10805829785) (lf 16643981329) (lf 10805829785) (lf 10805829785)) (lf 4094124061) (lf 52232909938767) (lf 3293449))) (node (node (node (lf 237585) (lf 3342661) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 136353804124246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13758963909) (lf 136905372803301)) (node (node (lf 10537345173) (lf 3473785) (lf 10537345173) (lf 10537345173)) (lf 16040452263) (lf 6241755205) (lf 62129856897103)) (node (node (lf 1286173) (lf 12214255623) (lf 1286173) (lf 1286173)) (lf 3825655861) (lf 52232641470487) (lf 208915598770236)) (node (node (lf 1351717) (lf 131951596797976) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 122610245099727) (lf 3162391))) (node (node (node (lf 253969) (lf 3490135) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 128658296356966) (lf 102816082649251) (lf 102816082649251)) (lf 127007486189767) (lf 1925227)) (node (node (lf 100615582834835) (lf 3506559) (lf 100615582834835) (lf 100615582834835)) (lf 1080961229026295952) (lf 5302214727) (lf 140203907735783)) (node (node (lf 14832378013) (lf 16107044871) (lf 14832378013) (lf 14832378013)) (lf 3825541145) (lf 52233044189259) (lf 2089183)) (node (node (lf 125906229436579) (lf 139649252048936) (lf 125906229436579) (lf 125906229436579)) (lf 4228309023) (lf 6778806307) (lf 3162407)))) (node (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 131953610063926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228325425) (lf 129757741613220)) (node (node (lf 270353) (lf 3539303) (lf 270353) (lf 270353)) (lf 12684992683) (lf 114912455614601) (lf 62129722662957)) (node (node (lf 88520954929301) (lf 13422862408) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447573) (lf 12396576851988690042896) (lf 16175194289)) (node (node (lf 10671579287) (lf 14362001425) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 14832853149) (lf 3252619))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 125357748158536) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 120410416455883) (lf 139104127590605)) (node (node (lf 50031738740763) (lf 16912523388) (lf 50031738740763) (lf 50031738740763)) (lf 11437233557518980268054) (lf 14765555860) (lf 2072795)) (node (node (lf 2617548835) (lf 17046683665) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 69825364451359) (lf 3260685))) (node (node (node (lf 368645) (lf 3457353) (lf 368645) (lf 368645)) (node (lf 8560118009301034107016) (lf 126458467762266) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 136904835899561)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 3288719401) (lf 14832738507) (lf 69826438324327)) (node (node (lf 2214830101) (lf 13422362631) (lf 2214830101) (lf 2214830101)) (lf 3825655849) (lf 14899929286) (lf 2072813)) (node (node (lf 29140078370853) (lf 98967321215016) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 9371950412022486253726) (lf 3162395))) (node (node (node (lf 385031) (lf 3342685) (lf 385031) (lf 385031)) (node (lf 1053944579064430763) (lf 139653412798566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023109831) (lf 13355938164705535475786)) (node (node (lf 118209782161559) (lf 1089543) (lf 118209782161559) (lf 118209782161559)) (lf 3557187619) (lf 7449862223) (lf 131407411994799)) (node (node (lf 8117414157133615939732) (lf 16912449543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94300641405253634983526424) (lf 52232909905995) (lf 17114718399)) (node (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705591) (lf 7181459523) (lf 3326247)))) (node (node (node (node (lf 73733) (lf 3522869) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 109963645616186) (lf 100617059377319) (lf 100617059377319)) (lf 1441185969646010416) (lf 1612349146651181126)) (node (node (lf 1319057) (lf 3457387) (lf 1319057) (lf 1319057)) (lf 15906250925) (lf 1044949476249747652) (lf 68726792429613)) (node (node (lf 101715094462601) (lf 14630821978) (lf 101715094462601) (lf 101715094462601)) (lf 103366442524820) (lf 16174948559) (lf 16175145137)) (node (node (lf 14966579351) (lf 15301640209) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051482) (lf 1810637) (lf 3416479))) (node (node (node (lf 1630343) (lf 3473729) (lf 1630343) (lf 1630343)) (node (lf 10920688686960707141640) (lf 136352864600136) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55530236715075) (lf 128108608659657)) (node (node (lf 29138736029715) (lf 3424627) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 1053962173263995074) (lf 9298240007368015970476)) (node (node (lf 87421711769747) (lf 1105937) (lf 87421711769747) (lf 87421711769747)) (lf 101717107859607) (lf 14765555860) (lf 2089147)) (node (node (lf 2886000675) (lf 100065759117336) (lf 2886000675) (lf 2886000675)) (lf 4094074909) (lf 14967070935) (lf 3211535))) (node (node (node (lf 630829) (lf 3293515) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 138553095848026) (lf 58827831861283) (lf 58827831861283)) (lf 56630151012419) (lf 132506789159081)) (node (node (lf 47830836387863) (lf 3441021) (lf 47830836387863) (lf 47830836387863)) (lf 7583703085) (lf 14832738501) (lf 69826438324271)) (node (node (lf 6241361941) (lf 14630469639) (lf 6241361941) (lf 6241361941)) (lf 66524279136297) (lf 122060220711062) (lf 2089087)) (node (node (lf 88253503491431971867082756) (lf 117659019165736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1135011022429847708) (lf 1826977) (lf 3522847))) (node (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 139653681234026) (lf 3020251173) (lf 3020251173)) (lf 8486466157489704943750) (lf 1071986469458493610)) (node (node (lf 118209782210711) (lf 1187973) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 16040730831) (lf 9372026984762366017710)) (node (node (lf 4228128799) (lf 10200743953) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 12765561280206010400794) (lf 2089209)) (node (node (lf 8412526040113757855876) (lf 128654940913716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216672799) (lf 1603340847750594628) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p2477753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c01083830716243448282f3062220643cf883b0f0a1e243bf8935125a24e41e082e107e2107a592c3f10ecd2c86011801f04160902435c8cd10d521a6473886880ab2e3c02a80d716422c9c4864b2180aa1524011801f07e21d9c47287a90ff222045908b51125a0cbc4828b4704812c86075890111f30e2439847fd8046007c2afc2e104890cbe32b864b0abe2484492832f0bd21b345908b8683132bac4404055923203ac48083890e62035c00088f3031224340748b3715de1f3c1f182010f1e1f845c780eb00aa23e4011801f164a241412087fb0ffa1e7c3d08883107a2d4449682e1084a05f40d54b518c86193c443cb8b12490626075890107121cc40c48b8e8abf195c3258921124a2e1c36688870eca1e8c476418987e203ac48080d711f623d4011801f003a2c944828189125a0b8412287f90ffa1ea43d088e5107a157c212804d034604a20c4c023003e2d44321864f048224940c48920964b195c3258921124a2e1c58f8b2497172e1c4904b7b88ba187a5b5c1f50ca61a94309487d89d62daa3e3c87d0f3b01f43ce87c696b30edc1cf4b4f963e1d8a593c77f12721e244968785126a0094011801f166e2bbc1be873107c6080459f890504822c9c3fd89250f3e18f44418b7a959b10d423d47978dc21d8a11dc37d0e6103ae0868b4f01d506265ba8b86821f1acc03640eb847624c406b8919163a24e42b48915021e2d6448c80d711f623d447c8023003e000447983e303120fc41f980eb121a1f443cb855d0ab60d2c3e0850708e216b42e4820100fa249404886e1043e1d8c566890490071e9c4014b5992622c7449c856916b224525c4c8cd0ff92c7e583888084772e2c4868919021e035c00088f31712062407587d10f2e1f045c783e3166e242447c88f307e60fac03e891109ca2bdc1a282010702241411d87a911ca2c7c3b186d30f1224b211dc0230042007c3fc88170476105418a4b8997122e3658e893897132e3457782010046007c5c4890504821fe43d488e5163e1d9a5c5c10f021a2e2c1f88b8e97172e2c5c7c77f12712e2e5c58b8d92121e143c48935167a24b25c5c023003e2e244828789125a0b84212883d0f421ff41224b89804a008c587865d0cae192c4968921124a1b342f4876511ca1ea44408602970f00940118afe970b11443084b839542206a5c0c6cd16ff17a430f4b7d8bd2188a5bdc9210d26181a5bcc5e90d9a18825bbc2230c652d3e070890d01ae008c01085670aca15240878931122a1e143c48b4f126a24b41f18b3712120f041a2831507022064482879f05c220ec2134b7596c61fea5a7c7850f121dfc49a892d12721d9c47287a91072108421283c105c22d3c4844b7388e218c25b8c2cd01212dbe2da86dd0ed52db65b4883a96d713b43b14b6991ba20625b3cb530ec52d962df855a96c7237444147d590fe1f525b0c72d0d9a2c2a2afcb250ece24942d684710abd2d7e36b862696bb167c5adc44f0a69208641088e710712d6601280230aba156c23885ad0bb224943b3853511ca11443d4892111022bfa5abc72d16ab1e844654b5396121cb23ebc8d50fad2d46321865d124a082c4824b4f920a2d363308b0e969706842094b498ece13dc3b247d991ae1f625a3c023003e082c122892505c2190c4964b458d262ba25a1c6d30ec52cf6011802107820c5440b8819167a206a5a0c7ff083e1e8c41f4b3f8efe24e411186570cc224944908915164a11742f488ed1126188a59ec7a90f3e1e84472883b11be1d9420f87090e9d2cee46788930c412ce6229806c966f0df41a24b3587621d42599c7a30ffd2cc635c806c965f1d44596c8c91657237446d4b29960e205a593c023003e2c94566c241159a2392592c7890eca1b344964b238b92156a590c8830c421e7c4474b1f8b5a156a58ec5c70ab52bf657e87fe963717442b04b198ece24e258bc6c30c652c561d6839c903f1e9c40f4b1386f20d1a588c4570ab92c3e1c38730961b2b0c40e4b0b8eca2c264638b0791ce2392582caeb118d2c0e46588cd11652c0622d861e95ff17a43014afd916e233a57dc78512691fce46287f295f30e74416c7a910592bde1a588fb11ea1014201809095eb0bd4579c02300420c4242cc4710ab9200622884a68f4b20043d2885895e311c431a4ac995922062577c37d068d202e3ee88a910152bb617a83b706192bae473888c95d317a43004ae785e6239447587a90f42205c41c8825061e1084084833495cb0aac1304ae38c2a184c27086b500d92b4e2848ad295c31bec284809095bf17ac341867895bb073c1914adb8bd61a2c33b4ad98bd61a2c556867715af236456ac8e711312b4e168809095a317ac33e4acf911a2b3647387f89597220c564c8dd11912b1e1998621104e224e45b8892958b073c30b4ac38f46221a560c0e106692afe10583328f7f10f429d47b38f7e1e4e03087930f652af636286208f1b1e340064abb801a01843c688d50f612ae61998ab7918e2ad647388209567112c29a4ab187ee1d92557c693155b0f043a74aab88e2155a554c20f04222a9e006807d0f22235c3df4aa58f7e01f2551c74d15431e8446f4a9f81ee157254ec2230c692a6e066853a9533079c1904a9781a214ea54ac37113b12a4e06980d100da2604548c35913192a3e505856314192a361ad836713e1) (ReplayFast.packedGroup 6 0x7bc3b2801b04ea0f8c05c83a8985f1d7c3c54c2d8ad22602612c7890ab6155c22b8c2498570f8c1a14c25935a30944c88c2b180a308a615c0d7135a236447388e5185a0fc46158765069a1b34398863d134930b64d6875f131a30b44d28c230d9a237c466889117b530b604080830c7a1cc43a1833f0e0218ca615c8d911ce239446f88cd104a0fc419c876504021b0c36689a5185318f43194c2581ae0fac59a88df11b22334473882511ca1d9436186cd134a18f4319873104020d3419f8339131930762d089b50b1230744dc877f0e7e26c44c88b3511be2334465872d06ce2ec260ec99d133216c460e89b10f1226b46128c2791b2239c472876717520fac6104c258b4230744d88789135a26d42c48b35180a30866118990983b16844cc8c211839308e3a189a898431d7c40086550ca21e2a60fc655100130762b18994983723b43898c19916e22d260bc48b04892ec65d88988982b07d4320861498270fac3b24c118d06303e2f58600981b1c9419947c18f8201f2605c63b0c2130265e18334980f01fc4a080d1019a0402602c6850e99300e41d8420980312844ca4ad795ae19e25ffcbe10ffd2ff606b833497f7027c04e838917d12fe60e78600968f2d1c46d4bf78d02184a5dbc3b70ea12ec61ad8373176e26344c080ef01a22ec2400c0a3013a20025fac6450ca226942f489a08f1f1cb4349878e97e72bac46c4bf191c6207c1864bef91ca2fb647388ae97d7027c04e834d06aa0d844c4898117d303440954be781d21d425f2c0e90ec52f8e3c7872c97c32d5c46f4bdf813e027407b838302512f763628bdb8be2187a588c0d716212f66179830c9773027c04e834d06b60dcc5dc898c97af0e3c068839297ab076c5744bd38d861d8a5e8c2370e192f3e34085fe979b028c04e8bcb88e219242524bc9841618825e3c3f1164a2f161998bc391d62f064668824977f23ac5dec8cd11212eee04f809d069a0db45dcc98101ee04a25dbc09f013a0d341b9812913012ed60ed831497670b841214bb1813e027403f8941020604141bd812a975f0b843864bad8d861c825d5c0a1013a0e043d14ba98d8e1d8a5d3c381068d2e965658600974708a431c4ba1845218d2420c8f108421e9e3d38840973f1b5c30f4b9d85f60cd2550caa111092e6e1be831c97331b5c3104b97888617fa5cac0e117270f9419a4b198d161d3a57ac3f106712a8e2f588ab8d0617fa44cc00d0fe21e4646b87908f671ecc03e488385e60cd233ec67d0cf2131c259485b8dae2cfa42bc0c3061d20ae1d6842090330d9c17a83ad06191ec63d880608f1f2a8c465478d8f1e1e323ffc3c10ea11ea603e86e50f8a21ec45543dd91aa216a1edc3dd00ce0f6a3d1c22304a9137626e84db0c211e8637982270c65179623b85e48f3f1d5446c87a9113222ec33b85770e51177e237863085cb086c1a340eb916e215a000c2e5000203ac48085df1232158c48a879f008e0dc4482479f869a0004075890101ae1e7c09345df81ae156c172834d000203ac48085df024a1e7e068836712111796378863085cb20ac484800101d6240406b88fb11ea007444189190ac6152c48a87a3008e2e4c094812702d606bc2f280c90f3e249432684a7094a10d4227846f003601b4048821d05ca09523cfc00101ae008c010872d118e23243d4879f111a2064188872505e61e823d1c883123215244158909120a000406b80230042007c39688c71192233c3d4879f0f46239440c87ff06222bd412082f312220804486834b07c6101c58c4b93800203ac480802300420dfc48682f317230c445c6c8190f3e2bde464872c91070004415890901d6240406b88fb11ea0094011801f0aba156c22b85ad0a0e2bdc4828b8d163a177c2ec85c9127204a40488047122a2e444928221172618cc32386410e5a24b449088c71192233c3d4879f0f46239444188570ec6181c383848c97271b0c5b34b9191ea186c23d84350a692e3606b855b0b5a20ac48480eb1202008c010837f121a0bcc18888170f5223945928b8c95ef000406b80230042007c39688c9119e1e7c3d188190ffe0c4457a824105e624441008af712192e3e2ec85389717114429f4b5192521a2c490482b905603ac48080d701a204942f18538967f0fc43b24afb840218ca415c00101d624041c2890506f6243457d892d105624642a4878112722d4c5924b2788a214ea57dc023003e0b843968afd048920ae075890101ae03443e7c5390bb2156a3d0c90d0c460156100834680030154498800106560d8c48286570c9619744908925125a2e1c44287a111be2abc57d437781d21d32195c34d0e6103a658388d88003242402a893100020d3439880eb1202035c47d88f50046007c00e80e9121a2cdc57783e304021e24496832b120a0b8411f87fb0f3e220c593804d065f0344093432b84022cfa074c32b06ae241432b864b169a248449289150bd211745c381890c45000648c893100aa0d34484873101d6240406b88fb11ea008c00f801d000223cc197890d01d22bbc3e782010f1e20ac1bb82350f1224b4170823f0ff61e7c4418b27009a2cf609485df0ab52c9e32a8649110d0cbe1ab89050cba24b41978b8e80ab24c402a890901ae2c9c3c287890efe24d44968939167a0f8c1f8834512192d1e46e87fa964f03ac48080551212)) (q (ReplayFast.packedGroup 6 0x23164ba801a918725f400d48c192da006a45fc959003522f64a6801a9177251400d48a992d2006a450c965003521fe4a4801a90f7255400d487392c2006a438c941003521be49f801a810f021c00d4085810a006a01fc03f003500f601e801a807300e400d402f805e006a41bc8f500350226044801a807700ec00d4061906e0182006c83700191fde41b87f680fb21ec03e479990f61e6242fc87b10bd1ebe43d87ae8f6f22a43db479b91521e6a3cac8c50f291fae46287ea8fa323143e847cb918a1f2a3d6c8c50f59217646b88a0908f235c42e480791ae201a3f4c8d70fd120d646a8834900b235440247ef91aa1fba3e4c8cd0f9110ce466843281672334059484591ba22f2421c8dd10e520be46e882e8f8b239c3e2483391ce21c2148c8430521063e421818e901f210c41947bb90fe1eea3efc87f10dd1ca646187288f9322fc39447c591761ca23e1c8c10e5110ce42284328f77211c2194291901e0a420c7c7df031d02ce3e480b280fb1f1403e47b78f8601f2030c7bb00c11ed63da80608f371edc030400d8f3600323ccc79900191e563ca800c95530d4c57341898bd20622549c035155100a60148a9296bf17a462f4ae18be22d7a2d3c03f0b4d145e01f8ae081cf00cc07342e381320b8a0d5c0970355031601080c483c7008c0f141df8046077a0f0c02303c1085601a8214842700d41094217806a085a232c03708c9119e01b8466888b009422240458136145a00fc01f0089010e00f8042994319543984c81852a32025d5c0a119412b3601f8acc95cb192c5d5447f807e11fa23cc03f08f111f601f847c88f700fc23d404d80720132293c0a30a4d035601480d485d7028417542ef81420bba178c0a105e106ce04f81b2809300e4024404b8072012a569c27d15c9115601f8ad2820300ec08041038076040a118c03d046108b601e822c820b00ec08242ed81420bb20ffc02b03fd08ce01e8232845f00f4117402d805a11520fec02b03f907ee01581fa83f300ac0fc4c4589aa3112651cc5d18b5328614982ec993f01ac1f04c9d88ee18e264dcbef0ec9120e241870a9933011c25248b78cae1cc244fc8b7113d325e2d685e6992b0c3440dc8cd1035226e46e889a8893112421d4c938d4e1aa403647bd8f7a01f2648c29904e92f6e22e8bda991f0f243a84c8d857a0aec1994c8b81860f241874c8982be0c3a3dcc06110f61ee2643c6850e9d31e663c870a990b2ea40748c048f231e44006484d90f62132641c0bd061d212e46b884a990307240fe4c7f841e17d431045218a42179a63ec6d70ec52fb621e8602911b2fb44464c7b8e1a31e63a78c77965622c235ec6810e29043e35a810e8d771aec03586bc98eb180430385ed088931ce111834291232334448862098e30bec1fb839e98df08a41a5440f833a06842ad440d881e022c2064c6d87fe31ae2dd876698d31c94613876498cf1894632c891119a23ac3b24c6385c20fac20f45a7880a2b4a2d2c5a50b4e01b2630c1a10821317e3968b050c45317639e87451461316e5308c598e7e288a62bc3b1145131561ab8c5385f631461f28332917b22f43944ac78be22b1a627c1e90c252dc601e8b70989b00a4016853a98970bd41798a08961b076c5868bd4989306742b04c478bd217ac53747bd91aa1ef2586cb0d0619311621b84ba8313187c0c485fe98870bd41864c41880e0d2a61fc2f3158130f6345874c98770b8438a4c018146027422b845d1801221646688848fa723343e94c27984e23b261cc3f1186930de1c68730986b0bcc3ff834f185d30ce3a089a890ab233442a4c318be21b5c5e44c2f91be2f0419a4829908620a2613c8930c3d309622b8556983b164c41245958b2a20962d0882497d714cc0914bb183b60c424cecb530ecd236e5c08bbf0ecd22d65df8762904b20944d0899d0bb216244da88b5069a2ec44d686930e9a237c466889117d626c43bf88db137226642ab873108ae2e044d2864b130a0dbc1b1898117f626225f5c8b517d62ffe5dc899897d7027c45a834d013a159c4c0812b01a20d9c4c44bb18f1226c4472c36717722ec245ac99d136a20944d08589116a266446d8beb1361236e4da89a10f121dfc4d689b90d2616c4613874c916b176403289b5104a268447f89410b122ffc4d887890efe156c4d689b90aae1a4c22b874d11be238446c88db119a22dc47388dd110a224445a889f11ca20ec5c089a5179a11d460e8455132214ec1f583b1016a1d9420f801b0d860b844c2864b184308743194c1d934223fc4a08065179a11d422a853b016a006c3a189a90bd61b1c56f86010eca1c3412c81cf07e20b840e6898d044626125ffc825134226d42c48beb8e5a232446e88db0e9a2cd43458c20904b16242d089b5183a20944dc877f0e7e26c44c88bb917772f8459a48258b4226d460e85d90b1230944d8882513122eec5ff48cb91ba236c3ff48258b12176441289b10ebe250404185570f16232c23d86511001232e21a84690a7626540688c2c904b26c43af89b50aae156c23a88251312232c31d878a904b155c23889950ab6035c3ff88df119a20945dd8569130203dc4c683f111052eee5f58bbb1319232e4da89b101460284040806311fe25046178bb90e5a232446588dd119a236c4758b350e9a1d444c8868107561d0c39086130d86) (q (ReplayFast.packedGroup 6 0x35026d3c4911b4b10d40164da38b2614e23e3c7c70b7936866cf87851506361e1b18d869823076c6084d9f999227b44f589e919520fac5a987650d8e1cd44f34d9d90c601126cdc5c90b8a33da6c0caa3163e2ea26a0cd411b01366656187c29b2f00c401a896303b609026cac09b01321c4a6c9c3f916631b543b246b78d6e2cc26c8cd0303b6267a6c7c8850c0136262d085389b070114030886699930bd41b18d831b12363c4b989af07d633226c7c72d11a636363d38d8b87d636026c4c36305ea2a044b7892d13560fac1d6872d1192231c5b4882f160e0ecc40c830f073e0e745a4876503a2061c0548153056e01f43db8aa50f2220343ee826319a604f26c1c3631b06361e1f58d811b0b32f43b34d8399b62a02664ccc9075a350641e883b1072206c4178b070766310c1cf8d41073936061d68cc69aff168468e4d7d8b263472664c3ad199135ee32187309af30ee46bbc69b0e9d2f465bc869317a22ba26bac2b10576090a6b9c303073d35c631e86129adf17d410286209adb14d46b5c43709aa00b263ac84b0f26076463a4d698c7e2e12680c1cf1a01166e2cd85389a9b35340d54d21838a3482696c2f50b1215c429c839f017a34b26b3c81b061d35065a4876503a2061c15b8aa50d8e35026b2cb2b10452e0e5c18bb69ac72e0c1874c278dc2116c61387969ac32cac6854d5f85ba1a6c3864d598ab614e405a8d589a6702f46994d5d8c922dca6adc3eb19770eb465d4d598a7214d46a380d5086a161c03487411aaf140425d4d558d4a18426a9c80504c51ac631d86b10c25354653d85eb14d12ec605e8bb09a9f066c05d4d4d8f6e1f926a5c22b0c71352611283429a8f059405b80d49a8b082c3968ab71949322617a83b51911350e26987929a83201c131485785ea0ed442b4d3f919e224c3124d3d87721d3c141839c9a771a7c4664cb985f632e269cc39d07420c0c09e4d3785f6342a450c989001e004c00888a09a6b2324463882f160e0e7c2b887669a67162429c4d3185ea33b2697c7d902792be617a83b7176e1d3c2698af91a5205540af839f1a5b0c3c695c81b106134a62c7879b10e9349e00888709a4b004445f4af985ea2be23e5c7cb0189348e36b8a729a4319cc1314d1f88a2186268ec4510a69346e0e88aba9a33113429a4af987660a0c57c88168ceb19d41314d1791261f0a68ac5eb13fd344e50086cd13f934464ff86c71401343e3228b729a1b17bc2f6879084e7072c1394d0b904623a419a8ce10ecd34261f28a1c9a0f1f1444086009a0b08a423b8cf69a07025404c82448fa30ac415d823c81cf0cd464687d101cd340621e861697bf26344c08bdf1331202e09e880b04c533fe53386c714c933f62f58a4a99f717dc3e44cf996da0c3a67bc013001e00f267ac6a519e133ce357861699e318ec3094b8d83b62e346214cef83b6181a676c30f19d702f429c4ce98dd218c2673c6c71561339640788f099c70dac1d9c2f5076533862d680d70ab5337e669884519bb14c43ca4cdb87d633661b8899c8d471a8c03088a499af268c4b387b299ab03dc2ad4cd38bee33462978844999f08241028aa6999b0eb41874ccb8c2a184415181f8999327ac65d8a80998f0b8420f4cc581ee0d121d9c3b31987075c1864cc1848a090c0db8216997f14c42978137154d32f63d388f099770b841b1841e99730fdc19a4cb7869e0c3a65ac5f10dae211447487629967142423c4cb18c7a18c2657c3fb07f21eca656c13915751f2e3e587b491af0b8446b4cab995604ea3e8c7d10f81214e49f8467908a23a2006c03709de119c006885296532ca43b34cab8fb22a92654c37106ce275a653cca706be0dac4f84ca793ae0d544ec48f5875a23d2652c2fb066532062e985d50025317e27e850709492eae1f283b1083d0d861b089d906ea26fa1b0c36106be26ea5ccca150d162842573c10f00da114c30b497d85960b3c0e64979844e18e24bac6450c6125c601f803b0ab925b62f88b98928b25144b4c3eb0ecd25564aa896594fe1a2c5364961927e257650b8ba914292566362867692ab29fc4a08a6c92a3311c4a6c68b0bfd252653f8a6d07622c624a2cb25141125062f585fe925724ac53c868b14cd24fe1fb87669277067c0814937888e1282026c09d009924ce49789d906b226ea497c36f06ae26fa495c6850d262992493ca11120e27c2491c9c701c2283a48fc53b02e614d248dc0fd068923fe00a88fe922f0edc349890717061d3a489c03f007a18e2487c551066d23760e488dc921726f41c189f0920f076c576490394220e0c4e448ff819a23f6190831f054207ea47bc6490e6123d617a836303b60c32473c3e506ae107a46ec29503f1235e17d83e506ae082c19988d59042107a466c1d915d1006e497801a918b246c46b48c3921e2352460c937119922fe49988c4917b24ec46148bb92562302454c917117d228648588bc90ff240c45d487b924e22a2439c923114121c6483887e90df244c43d4837923e21ca15fc8ff10e100e647e886e804f009c01c402f91ee00ba00ec01d106d00ae0158c8081230afc5d5404d804e0132024c0270091012e013804a803f025400f4043812a010a00fc031003d010e01880428027004c048401180220242007c00f0121006e4b8801a91af257400d48d592a2006a466c9790035) (ReplayFast.packedGroup 6 0x2b9a043cc4d010d021662680848077313401d4089989a022201ecc4d007925c66268970807f313401f4913989a244a087cc4d021d169662685a4992731346494ae3989a2b8a036cc4d00d937ae1a88dea9cf713840164e7982d6179a73bc563115139d62d887629ce7135425c4e71853a0bb26dfc4eb1b7d39be2dd83f50ed139b610487d10c412aee0ec81d315753106626803d00760bcc17a88c3188221ba735c1d505ee0c425c1cb8315d939a62d88cda9ccf16c45d44e658c8e2dda731c13707d2063a586c3ad05ea2c32730c3c50b1a1d4272fc5b70ecd397607f834a9cb716e43cb4e5988ca006a72bc6d70ec9395616a872080ab035c02a4e538b621d9a728c22318e639341264e4f82fe06043b34e4d85860bb2725c2cd045d392617083c118f5391e20f8e458e9e390e595883a9c831b143864e3d857238f271fc1c1036e0c3271ec2ad083d38ee0538aba9c73038419c4cc3877a330a71bc3bd061a0a16142841e9c6b1fac0f04e3389ea187a465c8cb107538c63f982149c5f0f041f882f3069e23ac478881b17821e9c18683331c5b08dc715c3c1083d38a6179834f07de039419a4d1b83ae346a415c34f07ca20aa713c6c70ec9389632587309c471d9c5a487c69c43358c3a74e1f8d8e2b7a70ec6dd0f790ffe1ff833503161d9a70dc4cf0e993866054813a9c2f0f1c6bb4e1587fe037419a4e138b1214da708c42d09652cee105835f16761cb2243c70b090e187a0acc42502b2107a646c2d9191a1c32707c3fd191a1d92706c3f10665382e29284a6974b076c5d2872c9c131b3463d4e078346179a702c2e111cd380e22e8bdc9c03076c1708dd5107a107a6ffc6610e6137f63e288d8981f07746074dfb8d5e1ab40364df9841617cc19b80e30f2937de1c48df581a20c7a6f9c46108c62a9a6f8c3d507ae01b26f7c525094911fe21a847e9bdb14a43e44deb85e60f045864de98762235a6f3c70b1bcb2c0c3964de3856606fc1304de183ea184a6efc3c106c6076c6ea4ddd9b1a17fa617c3f105e630bc556407b8d260b8447488ed1656306403d87149bb717ac36385ff1bb32ebc5b188b098eb011463a88649baf0f140d484269b7b0cd46de83ef0f7901ee349874f07860f141d8874d1b06132c03d84e709d213b42758d290f622ebc29487d7116622c443588430b0204ec05685529b071d3c3a683c50786132c6c14dd5910a206c6e9c6011ba31c941864dc7898611126cccd990bfd2e1e2f782f70f9121463b2884b840230aa2a3c3c70d3e1d3a241c5ef05ee2112232c6930bd21b345c3876508ca187c4478bbd165622cc3a784150e1911963668b870ec617a4349848309ea371c45988b1110a2cac2ff874d0856212c428854708c9212e267884b0889372e1be83429b8f1b345c3876309ea120c01b87651b8e06342f486931b2a1c2c3de88631b9617fc56188e10e9a373626580449b9713d45e8c4c900892e1e36685e90d2623ac47488ed110a2ef45958c1915d217fc5c38b7917a21d343a78d95051606dc26781610f721fb455681de89071b342f486931b961d8c47588ed110a306424185fe9b971b346e586cd0d2637346e7c4870e15373601b86cd0bd21a4c45988b1115e22145958b0715d217fc5c3874d0e9e1d94145844302c2371c3c98dc09b9717a43498d95116622c44428dc9965617fc3a6843d0b1214d26e3c6cd0d260ae41578b791b8b22343864dc3832e04026e0c4f51b7f06345524dbd866a0ae419b4dbb817e0be41874b398a7214ec0ba8b38957b17c455e4db98022004c01d4db78b6a1e5a5c6c36b171936d637486329b6715746d8c507159936a62b48565149d363621e85349b17114c6054d418b6a1d8a696c5b1148d33ee05a80d499931e1c52f4ac98b42164c52f41c59a8207444f483eb0389268e57c839c901f2b2418741c5928e24144c183b705ea07144d188e91b261d945a486c713ce203c46f88d9103620b41ce839f030e1edc03e87cd101a2be457683130152054c1b280c495f306e413f8262901f251c4828983101e1d044f041c5920a260c1db82f50ece23ac474881b165620bc5db874f1af20e741cf81550d321a4c694879b0f7215d43e687ed0f9207140f08aed0626044c6d4491799521cb2483c5bf19a906f60de81e083a33504664890703a20fac1b1891693470edc17a8b2b105e2edc3a78d79101e0e7c34c81551a51245e4d1891715f1268e17a8af316d220ec6c54917922e0edc4cf8cfb134618f46c5883d1076206c5958aed0e9e073c5fb4cfb8d9a326c6ca4af995f2363447141d1920e0fac0e84671906223ac33841d186c626ac496896f076e0bd469688df11b2206c4168b0715da0c3c1d9839d073e1d945a481d1017a02a40c382b70f8201f43ca8da3101a296c131857919f534b64d5892d15f30edc5db8d2d15f1241e6c389069b5f1a4c38a4cdf8be61f22483c3b705ea25bc49689ab07d61d9c47588e9165620bc5db874f1a7a0e741cf836302aa134c3dc88a30f6a206c17a890715da1a840e8867319be34a2407c5b70b6a0edc17a8bb71af215c42c5858d073e1e4c4078aa511e2364a6d6c6930e1519c61ce86710ec936ae40788e29b5304e409980c48f4b1e942464d9f811a040a6a0cd9f1a821e144f64da185b2107a6a0cd9f05ea36843c2897713662a0c1f583ad06c6)))) (q (q (ReplayFast.packedGroup 6 0x263459288e900f62cac4c28aaf169a2622032c09f183a028c01489950bce018c4d8877f010601fc2ca89b5183e26844dc8789135a11944d28bcd0bae027432484a7087a1a4c54889851bb630ca031c09f183a028c2f3807f010604344dc8ec30bae2ee40148995183a027c05185e7021a020c03f89b91d86175c68e89a10b5a018c22b855508e226945af872d0402231c5838b250ece26341f1834a80c7018c4d68029132a307404f80a30bce04344dc8d1d134216544da85ad013a1284252843d17ea197c39689851192336c5b189910bfe1a2c61140638052265460e809f0146179c086808300fe26e476185d71a3a26842ca89b50b5a0274040806300ca1c14232872d0d8226944638471160e24dc5d48763097226a4361867f0c721d0c13942bf8d022b12086c09f183a028c3b785e68143056c2104029805226c40508991183a028c04f85e70b5a043447589691daa26e2086c029136223945ab40298b2a26d4050899107623074051809f0efe179c4dc85ad07d6166c29c82bf131a24fc17d88eb11e2206c5e087a700523b9419a810d084100a64c6808100fe018c041806500520d3c45042bf8b3602844c8877f13720fac04f8c1d0146179c2d68789135a16544da83b1064e2a445ef8985057e0b846c2841e8b3702844c8877f13720fac04f8c1d0146179c2d68789135a16544da83b10ece23c43d3859b152226141708cbb083e262415f8bfb13012a463c489ad15ca0e044d288b71d65166e05089910efe26e41f5809f183a028c2f385ad0b2a26d43b388eb1782206c041807f0a82175c6d180bd076202044c682fb0b3632dc450459b931a018c0328bfb00523b244c040a19dc216544da808100fe020c2cd89b10f1226b4050834d057e26045fd88a10e620d3c1b18ecd13190afe7688a908143166c4d880a11dce3adc04f8c1d0146166c4d885e70b5a16544da80a10902020403f80830a7202f43b188eb11d223b440d8b2b18323ba44c68ec1183a14e429a87890b2a018c0418065019a301c2ae8743159a10d435f82bf005a07bc6b84ee98f1226b42ca89b50e8626a43428aad13120df4398870d05c23b364c28ae50cae3b32759ceb313413b9e04f8c1d0146179c2d687630b2a26d4041808100fe26045fd88a10f1226b44748b2b155a1a146114ee58106020403f898117f6228460e8bdf0a720bcc641459b81423074051809f0b3626645dc85e70b5a2d9a760c8a1185b0f04179830e814316544da86c30e7e1d0c4dc89a90d8e1b5c4d689a50f1226c40508ec1183a14e4616808100fe020c0688ee51141028605180a10d021a2c390863b13413b962ca89b517723b8e5f08aac9dc326e43bf89b11dab158c76a4edf80822eca76ec7a7084d3b6e1c187309db30d6c19c4df185b237c276bc69b05be1c3276ac0a3013e266460e8ed38b8e179a768c0a1013a0d341b78365130a262457289a508ca26840fa865704ad3b3e1fa818e9d9b268475989a48abf01041b7855e992f0ec43a74bff8786107a275c4eb09ee1c2a2cac0a3013e16543c287870efa26c464b8bfe9d971b1c6094ec987e22b02763c64115393b1617084269d87028c04f8ec30bcd2ffe5ff89b89d8716fc760c59b13312ffe4d68bff0e6a26a25ffcba911d62d54396859b17fd3afe144841e9d7b0d2c12583449d77069c2104eb98d161802400c693100217fa75bc56513313ad672184209d671e143bf89b508ca26e2412c8b116563012400cac311c21d32233c52908ce394a2cdc825134a158c4ca8801134230742cd493d87823882400c63f100104160958129016a0412412c75f0a82028c04f807f0106158c4ca893d134235f42eb88250bcd166e2a08eb30ace158c4c089950b362624737c0d10a71166e3af808300fe027c05185e70bae23245b48b63014202741b38e6f136a166c29a80bd019210f422382bf1802073c0ed89850c9a08741284c018c061c94188493d9d663074395893d1802262223fc4a508fe129a600c53901a2159c4c0493d918e2c1c467889311922d8c2f485410146027c04e8e6f136a16543c385e7135a16b43668b810ed2115c22e8c0107e2265421e84a50c06075449e4e6f91922cac3af80a3013e01fc04183c10ffe2c642c489a90bce1d042eb493d918e2c1c46788930c3617ec49e80a3013e024c2ca87870bce26b433285ad0d9a2de45c082350ed239bc23183f300fa1fd41094eb3813e0274040807f01061cb41a68567130204ac068836711413ac61d88a089d5f1a0c33b490f8e4e243a756ca09146230c45144eab91e23aa63d3841e9c970d1c72583449d430c8418e81711d413a9e18e8ea587960f340364ea386420c74309861502e21384750c2a500d93a7e3ce88ac96630abc5984e9d8c962c3a74dc3870712012274cc4e302ea01b266ec52f19b93a5e2c387450322058c0a44cab8b0215ec0c2815519553a563238e93844218ca748c69d172d3a3e4c68011001e004c4614e8d833e0402745c7651692393c1588aa498a328bc6288a1a9d13009401186069d0f018445286a09d0b17f46e84e838e5a2b2c5514e81819a034c0a5487f93020044009800f10fd39fe179834f066539f636289fe9be30b7c3d94c4d989a37c26cdcc4d1b3536e66268db88d6f313435b4dfb989a37ea59ccc4d167134166268d0499ef313467b4ae7989a) (ReplayFast.packedGroup 6 0x190431a4fad88ea18e27d5c00f002622f27d4c28505b609127d3c6f70dea3b0a7d2c6f10de63b0a7d1c7eb0f693e8659982429d533aa44714f9f86f231ca7cec1a70f653e6e1708c7a9f3311d423b800f007d3e5e11480110df232727cac013001e00444624f038d0a3c0a7c9c22b1a0a15827c8c3791d653e3e7998f891f1b01b47c5c4530a693e26034816b1f0f149c2f34f858c6608ac2ef4f839e6614e27c0c1ef06413dfe37c86fb1d853df60fb8ea10c2d3dee23685588fdf06dc159827f0fdd387636f8e1c9c77088c1a3471f8e3e1c6415347ef842a1fbc0f04d4387e218742f98e3a85130f0441e88df11d638ac2108aad0ffe0a24745815b1a853de620f8b6d06193dde1c1838100913dd63308f7387021cc27b8c3791d413dbe1b9835b137d3db61b989cc9c770f041a782f30eca23ac47488f110362f0459587a706660cd43ff8aad1c6e0c3c71f815f09a638ea13bc29704ed3dae36b88b512d93da65958b349ecf079c18e4cb38c6632cc31a4f6587620fac59a8c970842107c2c5858d051e1e4c7454d5387ca354a7b1c27100213d86114821b0cd53d7e38e85e69ebb147c2f34f5b8366179a1e9c63f0bbd0f461e983d100d93d6625587b29eaf0c745eb83229eab17ac58c868b15ad3afe22e85b114691ea63b28b490f510a3e1478ebe850b0a2c1424e9986ae0bf41018e0c805300a474c4e9b80523a6a750c0291d413a9e0148ea69d4700a47514c4d805231326cdc0291b3536e60148db88d6f00a435b4dfb805237ea59cc029167134160148d0495cf00a4573401180520042007c029001d004e0148012821f00a408745a78052169a2d2c0290b49324e0148c928a2f00a428b4ae380522b8a024c0290091012e014804a88ab00a422a406d805201b255cc20b15721cb27a9c6450de23d4623786368b3b297c7298a8a8b3300a42ce859900d905be068816f0a713d3e1b3872c9e7f0dec0688f3e9d7317ac75c4f4d86fe33127a5c3651b7534961518322998700a40098d24917f00a445f85d50ba6003a640c7910f260bdc66148bf805217542e98011190222fa7a4c0290b4a1afa7a3c02903ea378430a84e11d413d161f88a849e872bac55a8f291e831c9419b4d5386b6354c3964ea580523a9279fcdf506423cf6150817507bd3cee15282a306493ce67218c969a4f00a40098d269d3f00a41a386351d3e18ca79bc55b1e6b02d40804f338052167c2d1806c9e632efc0514f2f87e21da2796c0290022003c009886e9e5700a42288d1d0c22185448f84e3054601b2794c20b0c453c9e280843909713c96325863295e319345784f2381fa0d2a790c1e912f93c7e045808f08f23c7600b81029d93065c7644f1b8e36179a78cc16b03653c5e34289fe9e2b18ec3194f1385861c82788c5c519a93c3e2e28f0d88da155a785c6d713fd1fbe3f787e69e0f3c1c4fa4f0987860b7c20f4f078ac627da6a9c8d30f4e231c55a88c9105e2cac1d882fb166a325c6bc8ca5073e0e7426981550d0a1ec471e81bf1aa538662bf857b030e3862782c0fb01090cee1fb82fb067503b607680849e0730643864f0197ca1d3277fc46514013bf614982ea9df7304c0748c969df308741294ef7845618ca77ac84511d21daa779cbe51879070e0e182629de31b5c0c44eef8efe281a776cc971dd703a44b44ee9844e07324a6c5eb12993b9e22e81889dcb27cc17d89f097270d3c5c94ee19bfa1d326f5ca2b144a276c5138deb14113b5651281db13b5249e49389d89da30d3c1b189d89d9b28ac3498a249d9302e40a44ec38052003c6dc4ec18bd217fa73eca011cfa27f275bc0f50ab53ace10f83429d5f00a40088013001e230274fc19d08a93a561678c1f8052307a6f5c6931bd5074611a81d09bb71a0c6ed4e0186b23b224a8c66f12a130fe1a98c3e981f1a3460746ff8052059403646fd8dfa023c37f4c75813631d26f9c3631c01377e3498c7a9577008c55d4dc7806e37ca0e2c3050389333e01a8cce985f0d3c6174ba586d62e9266bc92519ad370e1cb89449b8317ac7574b0d86c62c32661c3631985362e3598d8a801b10c40064b9f8be22e7a6dfc6f31d29361604d8dbe9a4300dc6e04cf7885a371a141c2831a4109ce163827280c714040314cdb8172370a65bc4a309f6129a64dc0290022003c009887a8bbf177c619c029001e004c0088912984727ac1118a7296e300a45b84c1f802233da60ec3831941301e1fb8ca497f70f045ecc34f17b12fd63298de097bf02fc1884bcd880e0d0a5dcc0f706f60d1a5cec01501a92b961db8e20958b0ec47024a9181a226e61c28320936b0edc3a749b187e239fa4d6c201162d26a631e8730934b0ec464b8e431c0926861e08ddf1333237c3a7499595862646467872c931b086c1a1498987ca2e72157c421084e0abc171498585e60cda4c0c5ef036e180249bce9f0dcd226644c821285731b8c3b282b9014523ee00b80d491cb2f9c3b2476f96d20c522cdc289051e109a2cac28705c5043607e80ba814717a4310409f8d1617ac58c86010756073c18e409d838e07ea049c3710e59020e34b87b081030fc42f4820b18ca188203fc6c719362eba032c20b1121018e21c847a8053028c04f809311f616544da8c1d005226542f385ad00c626c43bf8789183e26e44d689a108ca26945e6899900ca)) (q (ReplayFast.packedGroup 6 0x3712462ce771189413e5168a7b150e2a048278a028ce3395c51382f5076e19c44da503d94fa286c53a8c3113d940465188a8b140e41dc4da4b59a0f6405446488cf118e20bc4498b07207a1d947858c4b1d5a2d648084ead944e3ab44ed503d9462287417d903c98671c04619507fa0fe28ba688cd11140d420e51386cd145540de7648586829328b454481c51405046639b90370e7a10440a482c305920464306844d08a6021c29c80cd01960f6c153806ca10328bc545907f838a281283eca21038a27da83dca8914f628fc5278a731cae11745df8b9ea0f328a43428a2aa0ef29fc3428a84a0eb2884839c567138140de0468c45206d416e17a83ad073d04663a28737023141365298a430ac62a2276aced513e53c2e78589fc9ff3004c00789708a8b156c239c5571d8603f4239803e82331cf42a2814907c610f4208840d011e0b4416690730b5a04642df901f1ff218e47fd905b129341344a488aaa0b714e45778e6f019a040a7fcc08f203e10f47fc86391ff6198c82684470a720334043501f892241b208cc7890a8a1cf420882d1058641cc1f1840d0b7e16b41668149011e10f4837900f20260d3429c843d068e02d40438103088e0464334905b203d41be322906e8a8b02342a25073811e022c6229071a0c6161a837c63920db10d423c506b94fa41a636b8a74a0cf291c2b289c89be70f046f95065945228945168e831455418e8198538a0c3003c00d505f84162af282ec367069e286281cca7f150a415c5298a77148622045758e02a02740e482b876711d62d543969012954729b453f8aa31509416e0e7824ca06702dc81948ab94d629f44558a82a09724ac3a74c5d8e6e1cf462e8a8b12ca412c82b505988ca2a0282bc9551515402e8078ffb1952402c39688c9118e2d8c5b48b070eca403480b88f5945e281447a89eca0ab3a5c2f3505380d201ac1ef41498e8a0522826c92b209a1d9c47588e9110a2cac2ff874f20a30f044fd504d94da281c542895515422aba823cb5520630d6c3964149a062151400882c916e2052430681cca06b28fc527856513a14076520856314a115160d081990b0e1d0462241498e821cf416482cd011640c400a843d188a411c0a4901d039a073c2a286610cb61cdc81d85ad1ff60f8c3b388eb11da221460c860314d6403453389e312562eba2a2c08b059a0b240e680152062311480e90470e7a10f429c8737039e16b47fd83e3201e16fc81a876711d622145de8603144a298c5328a47173e159c2a289c90f92034417a89faa06b0f8c53689490c0540762c390330a7105268239031188a1cf40458019002a10f401680690292161c81a81cf0b5a0f8c82685bf2039413e34289b4a09b073c39b8c5d14da29fc5458eb90d16412e56188e1192d407e7fd90490ece407c47550499486158c529504785a2411c2488978a08f40c462282d10116006400a802d00d205242c389790b7e11e2821c92b208629aa822c26f0399410e53e8683150540fe7b7872c906f29b453f8a85106e2872565ca8b159640fa820c9e314c629945088e57177e30c281fc09313dd40f64f78a89140e0dac4f78a7715122ae450e503b93de2a2c5368a77146229fc54282e10d8a0ec46ef500fa01e2a224a4c73711022b0c58388e10ece31744a48a8aa07322045618b07119e1d9c3968a88a06b40d481bc1a10332161a81ac01116e20b240e6503382ca0522818c7450e7a40be046808f082135666ac8556a05b0bd45ac502b93fa27dc4ff8e0313e940a62f88620a04f287c51090258aca2702811c4910aad408624d85e6a03b40747fd901f910a2ef4301901aa03b23ac3b350179ff6405a80dca65148e298c51b901988ba2e7a80bc60312a227fc0ed89e6a02b329c396501394f629a44a68a86a02329f472b8a74a01f29ec5348a73150e395c58f895095972b2c4aa4d239a4629ea806ca650dae298a805ca8b151227bc5368965174a281a7b3c3871ecd40261c3831c9de324ac5428a7114f2299c52690011de13ffe7ff8a52a00f2a145388f6b14f140165208a51200715944e9500194e2117451e4fff94863ff62b289d49ff7311c53285f114c53fe65418a8b14fa36045354ff7948e29345518a4a9feb158c4fa4ff386ce0bcc55c4ff1940627c450089ff13f620de1ad8e82880f02f401d803d06960f8c0438089010a22847f8872d1192231c5b48b07080e3eac62086c31866326c72b88bb007e00ec3b385ad0ac21d044628e53106d31061f18764880f3104203830f075a21ba7f8c34d06aa0d1c7474fef850e34a27f6c4cb1a513fae2c985251b463fa678c85e69cb339644394fe7825622dc0264fe583b60d8c1204fe381463f86582872c9fbf19445c24fdd84121b6e36d86209fb717242e28fab80223eaa7ecc4db0a4d3f5e1b38be1155d3f5610e8fae9fa718c431c864104590c960f883249fa3155c2ad84771f9f03d47614fcd8c8218ca656c13319593f2e1b88cc69f931a147244fc78c7e3caa7e2cc110d0637627e1c22b06963dfc2aa89789f8336ac1cf4fbf8a76247c06a4fbd843e0d227dcc37f1f713eee2ec85349cbb3ccc29c8f8901a91dde72e8f7f08121ddc7cc86389ea31be47a84fb988163ede07983489f6b11d401f4f7f9cba0d2c7918f7f1f5a00ea72ec40b1cb93ece1e084209f630dfc02681229f5f) (q (ReplayFast.packedGroup 6 0x13e604684f91fd1018e09686550c7a1834871811900c637a43a086550c7a14e473780d310e240dc2e885cf1e6a11ec2ae48718c9e1954229887109fb149c04684fd20e121c6229853901a601b40668e6f0c7a193c32a86570c1a41542d6872f200a409c18e8d9f07d625a41d58297215a21c447681cd183208048038f5b1ed61a145d789e49eb7285453788d713cd37a63a08c45011a140c27c85391cde034c7ad4d9f946229dc54289ef1bd22872031cb3706fa0c8406880cd0e82018c86b90d50205018e3a0858500c631142ab8d9ea1d73dac86d5037a06e156a6f5cdeb13e543a655085fe934b1a4c4d250e785de0a9a586c693161943961708ddea1c71dfc0964eeb9dd62cd285dc55708ae2e7a826cb3501d2304a81ec6cd182540563a883b10ffe27ca62ac20b18a92b0e1d883c113e504b62c9812c957303cc76146718ea21d3462b8685166a28aa203ccbd182504b639b812c84f3287c2b18a20825b1cf413c8741025a3af4328863b0ca6101c86a8670951f40f45df8ac28ce3413485d904d163e39bc80a88c9119e231c5aa8b2b11262c1c756903d151e29bc50989fd07ee19c2547cab91cae0fdc547507b81c232e255cca2913ce2ae450a4407825a1d0486a873d04f23af43a081190ca218ec826907b0ca218ec871865107b62c7c3068539019e032457384070236072c38f411b8686046c1a550e3a09a41ec7378b1f963e36a42b38a32a1c30fac50f50df82b6109a462c00f11894376283847aa1ab16fc8388c450a02155a7f7c6850e1925864b090d514513c5e8568b6696b342fc29c4b1b945607145004b058d0a321c60286c70e1a1c2c0b084cb1fdd1c7651481c513fd02e605c803a84ef3c5c500412d84f23af4329863b0e7a1d040468c4521ae194423d8b1b0c1a1c7409685c30b0d04b60458231025a051c04281cd04ee3d5c5ac8d0921760fac654872d160a3ab2684cd0914611c76045863b0ca6023462290d702320d2c11780150e3941ee51683eb20f51c7638e85c320a9436e1f58a26a1af067c86b50d994622a2c83b8c96a17728b485d907aa1af065c2c350d5975228aa869c0cf1f052ae617d835f157143461b38a06a19f0de418e50cd991234a20c2c39d030a04f276ec2e11dba234a865c3a3073e0ad413150c9978220c2863cfa303bd4316303870d21870b844f150c185f6286213cc73704f1203e407872ca17f02d401d50bd942228546c08a16a16728945588a109cb3003c7578c9b002239647d5421984320732834c1e50399415e0a38084a02707c418e500f8b7e155a565cacb201d3b965088465142d09e613c8ebd8e7a1e2a6dcc505188925e60f581cd052e0c8a489c91312f241542e185c10021329e1f88a0898970edc1d14b4f8aba02d44b84ab987ee2ae213cc74104f125365df8c12921f0f9450d48ff98963b92286c345068600ec1128ec284f31e1c3c08119087a14342d685930b7e09e4322865f11fe0d847fd8a6d14622a245298a8b20ae259453b89ef143a0bec440820b06be36645758ab5121e188a47fc43d129a16b447f8a6914f62a1c53989510dae2d3a47fc43d0b26170c2df894d0b5a10f4565834d195223fc737810306892b2e809872d216a3fac46488c716c62c1c4a890690ec525365658a8884f31e0428685bf0b2616b408c843d005a01ac13c894d0c8e24ec8264bd3977e1daa49dd0b312760d6c5474b1f938a158c4e1494d8b7e16b4826836186c228b45348a7b150e2864345893f163e25021b0c93b06c239bc653493ba0261cb480588c916c6253213cc5bf0b82170c21e8db90cd216b475e8ec305ce087c1a1834d06fe317449d900f002a1cb413c88c705a62c1c5e9506f84560d2a6dcd06f001e36e460f834aa0df1bcc115906ea1770fdc50c500b945e0fdc50d494d8c560fdc4a64ac3945e29d453e8a1b0dae2ac24a6c94d144918ae3158a10929b2534514462b942a2e644a0450d8f0204642c9843d18ba143485d849b0c8a197c2f38d45201e18ac8058ca907d642d47f58ac313e542ee2c98d6b005a136c80b50b9944a28a476a85eb0c05405e2c385e7032241c2286c43d18ba143424d86450cbe179c7fd900f0c56402c654872d11922d8c7f5860307d63b527f5c3eb144918ae29c80cd1cde3a5c80b8fea8a1b35ac016858700d2136c764834b068a092c3348c6f0c5a18ac115803d0a1a051c00750b787d628ba807ca2d07d6403a85ac3eb145142ce5168a1907ee403a858c1db140935165178a8713da286c1af83e51a89405e0468c449587405c3458ac3119e238439689b5145942be8478751187a315a856d0ad0d9a1b1c53750ad94e21b5c53c50ab8b82143267eccfd148d42a65288a05143630fc4e950a7833a3b0a852ca150d0a285a83ec6c51c9136ae83e8a52976f0ec46d58bb6a1470d7c55c50a196e218e284fc6c30c7142761bc8320a1370cd451080e1138140ae8158a00a13329f45208a5114ea380c541509793d62a047e48a02a12b0dec1905093833a42460cc80bb010936ae6d5839c9a8b28bc50d8a75150e35144f6508f966a289208cc5930e820462846cea50645422e4b88f94a113285c4f48e2f1401421e52990858ace275282ccd6711d521ee5348a89150e416453941198e8a0462438c8c3117a22ec00d887110f6417c73bcbbf1cad371617086c50d0a) (ReplayFast.packedGroup 6 0x215c3c9514785420a74126514586ce27f28a0c7372281450e79d8598a27739bc0688a97227616621aac3551105450638c878aa27f0d9c4de503d950640f4517416d82d605b418f513d949a1194528513b9e76018a89cc56914851c7e13581eb0e3d44de17a87c4979f2d8c5e75135875a0d9c20f513382b60aba898c96913e544be1e5901287731a7c1dc874ea25b2cd451344638dc2118c30f512b84020d0a894c4050806330a550cd3b1542448a38cc71921a9449e04b80990849349e0078d26a24b13a430f51238d3e0f0c3a7512184121b8c051511f89a617fa050c8d30f4e232459583c501421d4270dcb2b16c61a7470d8ec0a23b00dc01a862297ff0b6c5ff511ba18a2f3e21e8bcf00c544662788e10813f2d8c595809e832306440b181b2a22f076c75c4dcf8d8a373a428c6d711be23645de8b0710a240a288acc1305c23c0e78188ec9efb01ac7be51139ee2414c867511186e20dcc4dd510f944e1b5c514510d982627ca0c1c2fb20b62e4c0c180ad1525442e44f88ec9b9f237c4708bbd1832373c5ee4f9b87623e6a077c0ef0075442630586ad1d4113d62f9861e89d713ac27a88b3177a2e7a15fcb69165626d415f8aeca20f0bec8515105876e0bd41ce4df98bea37e2881c569138144060d487b2a1ff164c73750fd8ad2274a87dc60900c543e62698d28a1ef1d9c3b18f5b0d9a3bc287ad0ad0ec943ce44d8676a1e3435430490c4a1df2cac55650b1a1622a22876ca4108ba2942875c405080600421bbc3770ec9439e53e8bdd1505330e0078cc2918b004400988c4a1c707dc84650d580c643162c98534a0c7269c4b58929051229f27f9ca7513da2a1c50d8ff314093a5e15083e097a70f045014b0587d6342249dc9df1492292c506820b2051243e3ff89fe8e3b17a45bd46fd921e28ba286c03f007615621b0c2cb058e18e2031c59300c504665508eb880c7018c1b0873702321e2421b8745002e3a5c223844b093713f42f3411986c21dfc3a28bd300c61d041b081191f0e111c22685ad087a15ac2df872f09361bf432590551276143447588e911da22145958c1916091bf624d90430b5a15ac333871d0dfa23ac47488ed110a2cac60c8b0514fa27b485b807f15052c168258c57013e24844cf8b0514cd1c762d6871ca043142c3804f878b82170c00946fda0aa1bf485c4ebd9d7a25044ff4ebd928233bc4f34bd38f120d8249dca7d148229d452890b70dae2f4c5ed436180c60d8449d8017086e3a5c81084370b0e1d1400b8e9720c602347ec85e6959702347c3493b80c6005c21b83611d2e3d7a1b0c73706c23af2334c4d30e9d0d8603184470e7a018c3a28741089a10d408c843d093617042e180130b7e16b4334864706c119a63348acb12760d3475943618b5a170400986f31a960d8285cc76721322ea47ad50b187e22862855cb2514212a561ad8a94a1332c9450a4c1b98361d8a82ad0ad0ec541161f88a14a083114c036503b8a0e142c31c50399292089c008503784d60732813cffd14a52b5e3428ad7190d401e85889ec9fd32a0c3638a8a9eb73d1450b4ef187e2284a762c89b0cf13ab61e08c869bd729e476289e680c71d140314d9f94220fc48204d49839e181a4a8c95115422c6262ec011044a2522619c8eb177a4262586ca7f20ee2a3e3628f9a92934114008412d9472158c5244063825a1e14031491394ea29ac54189ed14361616366808089231194512447d9b3e2a2a031c12d00c6438c08c843d0b26124432486430c9635ac01684db0e82405c23e85ad0b82170c80f8c330b0a1c7632187412086192c24d86fd128a1c74475888521722504438c1c513f51bf639785cf84560d0a2c2cda30e82405c2e085c3186616b48219007019a244c04386c312fa073c24d894511d623b44428c190c0e4314533449b8e823172248c12d0f1204b46d180630b26438c21e84911ad600b433384db202e11f42d685c10b86396424d850d8e8240e47fd89491fd642dc86d84651de1126e066808720a63d9a248c491025a198424d8da300c6164c87181190a1a161406780cb02d6179c39785c10b8639640438d491bd516168718063025a1984248850d0936368c2c98119087a1d0454785850b9e179c3978117068a21c2286ca6d14622a2c53b8a8513de2c345034491825a368c06680630b2639bc330849b0922438c08c843d0e5e3d6c3a090430dfa3fec85685cf2156405c2d685c30ec614344758885177a3ab42ff90269eb71d0481d4deb91fe3fa47ad8dea951f40dc81d887190e22a3a81bc72f0e8231741a183451ff6080476485870b5a1c748758948a04f28441fb9040a00f01ac1be8dcb013a414c18e406380c61e1409640638b26018a7f4c8ff145e29d454189ed140a286c805820b0d9a2ac41a88bc49eb7071450089fd13ae26f44f8820b0d9a0d741fb8bc5156137a6366862488fb16fc80b406380c604b432b863d0c9e438c3a0847d10e22a3c54548719b3e37a40e283b1140217464fe89d711ae27c223ec12d21c6193c32b80630c1a114c3a083db023214e443885d108f937a64ed8a27146228ac4f98a290d9a3f222e8cb6501fe435223ec64f0c7a1bf432a847d0ba121c606780c90706046c036803d1a92072c87345d18a72114c32a864f1a8e173c27e85872156170c3978345016a14322e7cc450b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1594506525f870e44ba92ec33510423eca92dc44d1995496637b8e92a4af11e474a525584460e04929ce9f18e548fe910846f0a3648fa928ca2b13b628a45178fc913e5493e1c488f6a49b430c20f524b978247823d0c7a100212f9e5f38762a4930fc450d52478a0e142c31852458ea21a4c8285243858a0b0431942cb858e0b2c319524194a6281c50e8c3f13a93f167e28a6aa32b4654526523f894a09243984605950a2ebc4f7430b910a181418587c8a4732a2c91c8a1aa47b28f43638a3aa47733fc536523987e2485a247c48f0bcd327e0348c9ea46f38bc3b252358bd61b1c9155233998e27ba918ce9516e21154319522f85a21c02916c6c70d0617ac915c67722161d9201ec03d007e18d2914c4770aad489e17088d4a44b27ec1798a10859f18d431882cf0e01488e1f88bc49d2b18d474a86308a0b14142808630a44318cc2848634a36f46a48db4ba7a4423b0c5d3522187023aca90fd1ff13a54876232808113d1486e2f88678a43329d45458a8313da286c53e8b3f177e417a90bca8b14d62a0c4f6911914f9045e08b85e6a42b22144a0521394ee2a1450e8a0713de0f04170820b11a9484617089d8a41f29d45458a1b140a27b48c391e305e648361058bc497ab29d45358a83140a2f544f651d9a39e4762905c20b0d9a2f12904c767240f03a43a7520587e22e62901c019199548065128a27146228ac2328a2e974f0e045d38b71068913668fd861109b201b289ed13d149147fe4e589cf08ca272208ec11d0bcd47f67278420a3f718541518610967f42b459f51f9943a3b945095003a00629028fbc38b116d2a3e8218a8f14cd3bfe4fe8a07140a3bfc4fd51f5925225ac4d387b2a3e724844b1899f0f6507fe0ff897ca3e303dc1c191d7198947be173821f04a946b68d68a2ea3db1a2c4ff51eb81fe3b0a8f4d1e91de21d9a8f4cc7d213145b68b68a2aa3cf0fc419a51c38cae0e1c8e151e595de2dc459b4fc594fa28145418fc513d93ace2018eb29cef39dc5cf51e3869e0d5c4eb5193a32628028f0c34f1105477e17989bc8ed31da4778876918fa41128eecbe721ed476e2018405183e0d1a8ecc2a507c10b9607b82e4a3af2dc41a351d5807600f41a34bc5978a1d926b1cd630ea12a3e53189e314d62a3c53251d385fe1e528e5d1cb14ed47466cf8a6c8ed342b43b4488d8d8a22328e7c06900ce1afa8e6c06703ee2b8a8e5ca8b150a29fc50e89ef20ee3f6c446d05f111a2eba27ac61700c6184a230c46109e946ee07189849cdb0e0445b4dd985e60d3c8dd919e909f0bcc3e448498f4e1092222c6cd17aa1a5c34a82e106c617a44428b89177a180c7368b8108c635bc21584451092213c3de878d00c20fd417c83bf1ef12f566ec8bd4a39319848cc519f85e60fc41a7919ea27b44f45234ee59dca286a8e3c789092147163c48a7090a70bec42951c383ea3a8c12b8253058208ca8e0c387116d46fe1008dca9f7b0dfc7de51bd94da1aac53f51bb9a8638328dccbd513d122a60078013002222a28dbc365137d46764748c129933149464c518187d2416a88ac6c722294466341807e9f1310247c44fdb8e0a3f6a63ace8918e9360e04d8d82a1730fc48ce449b8b26126a7e1c75f2171350e01a8d429d17026474548d5869e23525dbc2f5176d39660098e589f131bec7e1417382e63e227f3cca11fcd3d0e1058f4283a30c140e84fdd8be23f727d8cfb102492b9617a8ae497270bcc5c94fdb8c364602625c2f518953d262718f489a0b08ac6824b05872e2c12261c4c322312c7e3958b1e9ce7171c7ed4e118986384221bc4371ce500a61528028a36b025c04c8426a3671b3c55251b18152432a8d7c3eb1826339482d51ad943631544f651ab83ea433a751c1ef1d4530361058357181a2f228d4c34f06b226f28d3c803117146961c48ca0a3472a2c5419187129a2e028cec2fb069e46725cac2fb06b22e528d0c1930365467e3e48288a33b0a245e08b929acf359c144519b869e342a8ccc38b0e61465e1b489d4a32b291c4fb89df1f8a292a8c9c9fb0d0627fa8c8cbaf13ad1c668a087850e31462e1d68aa8a02f27ec0e28a6c8e3343c438c918a89fb13f480b518f85c23de2703c50f1c0d46361a88369137d235646a8e7e9a2f345c5bd518ba18a018c3a086ba83070f940c15189a15a2f6a8c3ca830d9a2a2a8c2ca670d9a29b28c1c2c50e0542ce8598a6ca30342b43628a7ea0c30044830517fa17e23f28bec29b053a0c8a248ca31092228aa8bdc017020145e652986d7149545de7858a06a2eb40345364c7787622ebc63b8752a2e703841ae83369f830bec1d88c9707ca3f0216cc2d90da2377a8b8c1f70c2d45be5158baf13b545b65388a1718aa27a28b5ca271456287c5148e03144145a60fa909ca2cf228440c8f2c9017107c21082ab02f6202a88fc4cf223d45964fd85e913f9458e2848505087602225f9c1b10bcd25662f8895881472fcc05151619242267c5338a251aa628428afc195033a04a28aec74d0ea20ec47664fcf9f9e156a8adc6bb21a9450639e9140a2b3233c7a75157992e28aa8aad15514e51c7e1e5871ea2ab315450c51538d1a2332196c623065a1f128a8cc971449453e078803a8a1b1434078855aa29b224c60c86d101460ab4386417d82fa06aa420c8411cad452e1b9872ca293) (ReplayFast.packedGroup 6 0x23ac392806480271d9465e8e2a80230bcc95e400f80360d2400780110026006c4b88f95007e22a401e856510fe1dfc3c28fab1d5e198474780130022003c01c8027003a00bc761812701a202f425188a08cc3004c008800f23a9128e1f8834f05e6359a01ec03f1152004c008800f12e23e542b2887f00361dfc7d5872f0022004c007803d19361e147578edb07120e2c74788a11a4e082c1f883c1244d00fe382801b0022004c007803f004e198439784a30f0a11443bf803d1cb119860098011001e19848ea88c28cc3004c008800f0036328443988f719361cc43308d2710de16147d5486f8efe006a2edc5b1178d128632d8dee86931e24830401b8022003c00989711986176c008800f0026128400d8f95118a159c43f886f06922282437c0130022003c73780d10b12168429d8eaf08a21e3c439434986923a3c66180110026003c46285db0942006c179872d11922cac460887310de36245578eae90df02f4407927510dd0d266618f950ace21fc0088013001e23142ed84a100360d241bf837b1a4e228439688c916c62cac5b488c110e6076c60891670e8622ea460cd7f1a3a3abc2c487fe8693330c7ca856710fe0044009800f0bb6009c7618c1f0252049c1a481a301a20f8c450872d11a61e9c2108fb310df0eb4460873910dd176e0088013001e009c761834d06ce0dcc450832f10fd128666180110026003c01f8ec30942157498d44a197d6330c0088013001e00fc01385db094225c446244a18a4a12822edc0110026003c2ed887f0ace422a2edcc9b1ff210f40088013001e00fc0138ec30b12168429985db1d5e049c2ac834d118a1944439872d165e23241d583c116c6228456e8afe9ff310f40098011001e39bc4508ff9118a194432f88731a4e0dac0ed899515fd3fe60088ff897d7330c0088013001e00fc761931d0aba23122edc5db17d54c760088013001e00fc0138deea6370044009800f007e009c46293198a4a19142524c1b8b621b3460d452b8a5617dc422531788ae156298ac29d04a14c4e84c853a805700ac048824c8a43167c2904c5198a228bc17d8a1aa62303d407887a100754c3e2aa819f1d293e969238e95033e15726aec4711796357427f82ce9e733ce45d54f2390b2343c07a8fa49e433b1c23a82230c8248849518f23007a31bc79091eaa61b1ec46de83ed05e60bf419c8207218d4c2e25786d90ced2cbe597872ca133137c29c49999baa26626f9c6931be53ac64a28743213134de5958d369a133d4c7614ca79d62286a582cd09160a329a984cbc111d64baa5cccb99143525964b28a8aa60f295452f868b14b14c161f88a0ea6072c146524d4f87621d4a07dc0fb1a9e156a980cdb3159a023479a52ff8706475e66a8cc501ee2a7c283840f23ad4bf6105845b0d9e189297dc6c525f31cec53e52f79d4a113c54b52f5964a0fc492588eaa5e7281c50e8c2d15154bc641c8b07107a2f044a28ce123cd4b962ae8557033e4b9206ac06900d6035400a81fca5df4b9c79a52ed833e3cd2975cc13194e1d92974cf5b1402478450b4db39b66156a973c08d033e2b342ab52e59e6a040429c80170b5200b205ac53b1f7e02d400b92e38ab643742ae4ded9bda2982041c69501054b8693f806ca5bf08044c252dd838e32ca96dc1db0d26375296cc45908b62a9a24cc49900994b5e2e28f7aa5ab17e44224d678782359a969cdf701a21d74968cc4d259f113c29f52cd8a0a12ea880c41f08420b5c8804abd950229cc55e8a7aa59744f452952c983ce086c1294bdf86da0be45ef52c796c63ae40ea8c0f165617ac61e8b19223e0c241e488450f6a337469452c581a64b0e0338f8282df034c1be823b06420c7c30681750a7d04ae069838902de04aa960c56514a540564a280e920294afe3bf8a3091970f0417088cb083d38b61e083f10ffe0a24471881b17821e9c1868e2d1c194af61b283f11c024aee5e08288a57328b45728a0296170fc45859030a56f080431b5047a08e23aa95ac35913a1418600990609bc316247b44d4d8c8237820a8c17b02a23532959c8b10e294ac62878c3aa55f1a3c34887b49177004c00780111175360e6c18c3aa55b0ec44f952ab8d6a1c82954c63b0c614a9e0e5822ca54b082c1214295852a09d27dccec704464a8c7dc8516a547088c7e6528781e64a1a950cae303e601b294fc64b24b14a763de83c30f614a6e1d68b8ca4e319349384f5184463d4294cc37f008e47ba6c8c9871b22260a94bc36515c94a56023847ea52727b434989e89a4b2bfc535402980523492948ca6b16fe29d2546d05d151a280a947ca7d0bd629aa946c9ff1402321c502528b9656321a944c1f719e54a1e1bd83448fd31fa4552528585d207c412b528386ce27d2940d279140949fe0f6861285470ba412b82a30e413ef62048fbca4fb29ac5028ba513d913662828c450c22473c26c527b95062ebc4f65151a0862cac44d927b2096315c56d9150a4f72a0c53e8dc114d523d65b48b2b215e23d45355279a0b628ba93bca7b14d21a2c54352758782203a939c2211f9949c61108636a4df27b45358a2f140a0b840ed83ad05ea3de2936c363137545ae5de916aa4d747dc4f64a8fa0a22a3a934c9cb1492159451c52678aca28f2932c0c90a75450e73780d10712450c1c48a9700c61cc2931ca0b24c3)) (q (ReplayFast.packedGroup 6 0xec475447e986de0104170899f1242186c2ad8b230aba16b4283862d001e0aa43f4869b0d321d0c5128feb0762107c41e88391712206c583893f2156330457787f1229227ea3f4c36f00820b843f48aef13f6392455686d311be23844718b8918321e9c12287151bae38ac0eb851507ea47ca3f4c36f05c2267c4b18a1121560fc447588ed11e238bc5c48bc118321e9c1228fa91d321c3421281e30da6069c3f4533f94da1d2453382e12086299491d8fef1c9222cc45789fb17122c1c121820115de156c2d690aaa67b279c34589e2a6772a145158a5b149a16c44b450e1947a28ec8708e26959731845658410a673031c4dc45cd85360baa2e5c5cb0b994cde1c489a896830dbc17083b107d62d042af45cd8b9a003a99ac535188a161a999c507033e003a929c2230c8e494a7dbc37f1f6d4b0e00c8cb2a37b1ef445ec811055d1bb651882f50bf619bc37689ef117a1a048de8dfb0d5e2a2c1db89b511be206c7c19197817a033c8cb830e917b22f439a8a8a917b184c0e786ed13de28c496189d506c62e0c2c48539019e032445e52c394620edc30981cf0dda27bc7958a4305ea0da4186881d1666480e3c4855f15091bb637680cb8c22184c229844d03e607a4036808501964b0a376ca310bf619bc34091bd0d5e2a2c4da88df10362a2c45b8a31076e0bd41a6830f017a3e0a31ad2210c6a32cc83692028dd71bac376800ea66306540c9834a9ee719347b951258d9e4494385532f8bd217bc10a486f811a21ba491c923185e283a220c79108821e4a64ec8df11b22f04583876b24811bd637a8c9c987b1a141708baf128230f436186c90e2a162c3198c75091608045d9532d819e05d429c532b85c208f2197c389065d4b8623b92470aad22f629a8d1908a637ec97088bca65328f45208a3708ca28e2993cdff00954c961c58e24a6471b3473a532182d201b298fc4e30a72346498ec0cb01094006232900116f94c6e3c4874320a94c0e53b8a1d13de315451852bda12a0c7c47e81eb07bd49d61be8e4b011606741178dca87f31b8c1fc8764a44f1d04793867e99a317cc668403983ca00e483451d5812209428b1c46b088e127a7d2ca87151241345164f8d939e159c5264ea5801e089c7b186f705a53a8e113897d0c653a3623a8a9b9f4a155a305c02d1536021221dc06b04d63a941d441cb8aba4c3c2ab410d963e40d2031c0631b1618ec8e680fba58a01b2031c06313a23f1c51f92c51b52138c03581f701f6043429d86150c2e4314066843a821b018c4e88fc7147e36a407d92c509c607dc035844d021a3ac482082991d420334042916303990436226806313a23f1c51f8da901f64b1427181f700d6190487d81ca81f74b1427181f70e821d0c6fd8cf31a9a03ec30940639d4618fc3208b1f258a138c0fb80630e821d0c67980fb889a182c06680fb06420e4c0a6810c8c1702141368e8c89c73ccc7c6406389c63a8c31f8b1f0c8201ac0fb861700c611340e5c1cb1b12423419083230e8e0e4c14b8b1d067e07343bb41cb80d6033429980851d1a072c133860b08ee149c8d0c00f1f1f17242ad8f498326179a305c5570c72171c81044e39d4618fc58f86090c16410429a90c5019a3d24271843b85323a340428fb50876155c28184bc9d1b0734114862d0aba3a342ab4ea39f8e2c7c9628eb11bf641040668ea30b8e2c742ab8fb508ee07bc7c7861500d614cc2939167a342179a820c53900523d22758c6130c2207dc8204ea39d6202140f78ea3211618cc8b1c229043a0e4a864c5330bcd422e4be90210e0214242ab4eb180321134758506193aa1b1c4e64ff9a48e3a527dfc6411e8d3eae74489209f2b08740e64f518dee003a758cfb50c62458c1674c498c6648843804aa3834231224b0c6c715011aa627086a88e3723244638b63160e258455146a989c614d2353c8c9118e2cac583874d0b3a29422efc6470dd22a2475885df0d4e148c39045df95123abc50e835b0c8e3e543548f331d5e28741ad86471b6a36fc10e8f950d52324c38d86e90c623d442ef8f9920913d460d6821d0bce366c7a88a529f2b1e1c3a08db504021ba43188a8b143a3c9c3a1867f14622c1412c82fb07624c0c864839c9ea3159c86989d49d87159c5294eb18dd2191c31982d51d5e28741ad82011043287439a8743151628c45d5882126053abe11186471b691bce37986f1001d3a3e2d88a5e9cd711bc4ba4e5996562a943ce8793115a1a7470d86e50e9a37be2658c3a9a4f0e047124cc586f63312661c5350a72113c65ec0d300d9326e2c48d1c81e317942ab855b01e203d43d08fb4983f17240074beb960e2ad449f8ce119712b7623d8acd002e3efa0b6c16d036525c654881f11f0523160688d888f9707540048e6b061a05743e5440b8812102c7a8800e88ab4a8c79082231d8e11540ce83468bab17542e9800e918700cc01a8985129d0af63b182bd0ecd230650e8e75141922ee2d88e671d6122a632a8ca108a23a6c25385e11a3922864f38381142921fe384842690e7102c007486f811e104a044c37d063d021e2d28538810b02240438085001d188651b868314750d2639282f705f21e5466787c10dc61882176c6c5175d01960ea8cdd108900fe14f82ec807b0d9c144403985260942017c6c30cfd009e292865f094900761058765178a) (q (ReplayFast.packedGroup 6 0x2c128d6d20f242646b4496896f135629c402a8a0113d2285c936820b1cfd46b690991ad13e2276450986cd1c9146b68f18dd9003a27f26eccaad185e0f0446c80d724122c1c2d687650ab637628d2d2491515462612489f0a2db1b341f88e4913b1457e47180bd0f4e3f9c0d18426a1f7195479550898b464c7a7eac1ef03993f4e2d883f114193d169628dfa9dcf480c4ea4b4194b6278453089c714462d0451a4dd98d9a45225e1ca75235a2f0c9a5491b92362634042421983d20862305d345137912663768a0689233f547e9405580aa285c2488a010932296c39e8a85135625bc4968da3017a128c8db44998922280402a8a171e8a29c44d5896f125a1dfc5428499149a14a42d890f711d62f043c28dd91505126650b83f114020d3c17989ab12de24b48f8449181a214ec24c93350922182a54cc12b00d9182e0688389152237d454c81f1010a112c996806c8923005400b9265267239bc0fa84df0c15015602a8491152e2802248c0550922318452644918efe2a1424c8a3d1e8a29c422e8541060a01541c187310f0a431452d85b11dce23ac5de8b9f14f212443a1865716353b9e5428f4526364cea02ac77f07061cc402a860d21d6280432b8a85038a28ac7a283830e62015487d8a5b093240045268a850b6229c451e931b11d61d0c5de918914f101563c2877f14ce3d1424c9001149a10f451e8a71150a015482190ad1dcd015624c8f4507061cc45428a8314ce4004526874300a9400607b8db280ab01542d8908880ab28f4538845d14560fac02a874114b501562948e5311d621ac5de855300aa4002248cf450efe2a145418a71218a296c6308a4d0b6214d42c48eeb0e861242630cfbb19a912668e4877f13d23d145388c61142e082c1ab91b7135625bc4968a851eb6126473f91a5140139fe95d8e7e893331847ad91b7150a27a450b8499135625bc4968a67227628041c492f71be944ee1ab82f326b1318624c89e9236e30746308a0114ce076c1b183c126b531867a291b7093231845268383047644ec52d8c1d14ce1dfc54285b1263623a404f874314f143ae068909498c30e0c07b8cc51c964b5c8754499893215663bf8a84893346dc51583b11e8a041c8b68a2b038a28041c4823b093244ec52d4499a36e1d2460e8a2b038a280411d8499149a0e242d88eeb0b12034495e853f093a04aa24cd1b71456071450083890ebe0ec47a2810711f245b407b8bb9068a4b5c725822518c247942ac849922bd45b651583eb13d229c44d5896f142e45b417d835704162f144118bc10dc21b8c417883d073e054421050898e32296a7a2d1b7264a42240268f4517d228027a2d3250efe2a147a28a4d060a4d7458d8a670e8a18f452d8edb0b624d7a844d3250efe2a147a28a4d0c92493c76d8b1b1eb642243a28e5314b54d7699289e906c6076c3bf8a85060a2c6c1e0935ca6bf285c8448b24a6bb17ec9adc9990e8624aa9acc1db1929341e17981db1a0d3d16847877f1e89423e324908e9e8b3d1474e9335809a2fa61c48e6f0bc62fa269bca2b1a6e45727a2cfb5142e28041798a85135625bc4968f45069e47c63c28a831a162cac8d44c9585120f0464a51b78f0a2a0a8d4c7ff1a66128a7dac38319aa2a7c8d4891b1f6946a654f847719aa06848f84f93a462488492383411f253ed67da855518dd42a60d09230a0231e243334f878f1206263c286bb21aa0622792cc7d127b36e45cf41898f0a410c0a3873d0e620d341c383811dfe47e41798da3218a356405e843d259624f40c4454d87e20f049044189a0863fec5458a7d14d62a0c8358a751b0206242a68d989ab3164c2df9199161e35626dcc5ad1849046653f8a6d1516046458c4c9d8de618da28dd1a9137e0d944f8424987e2281a0a3c1470d86192c7128381069a1e1474e93250e7a368c86285930f1202f46a38db90b0e410c3a285ad248e40842e185bf1ff22c1447f8221058a41b42498c9d04a240440e78fc311d6206c5e08311236e42a20a3ce250c963e1c7928249001e18cc318821d08d602140a385930b864cd2124c46f0c6e092428d84a49f0f4d647c38f2584423c929acce9d264a16fc2c98d589f0f192c74e93251b4643142c98d471ad6161c7c392470b86495a847d08f16e546de6888a071df627ca5f8caad078246dc5f8535788f20b3a9aad24304a12a661c38a98a6a711d431843d982e20a8418d83d884630b3411853518f12285a9a7c77f23f1488e3669222803b186c4eb8a071a260fc400e534d8efe29da716c2f306c638b296dc363155e0f0496d88dea69740f453a52ad9076356a872ca01255a275c87289faa43f487c4ea53498d360f0c704526da68e49b44de534786ca0dbc4eb5345838a2702993c6572332470c1c39326a68708745784f59895e3d62972c9e10b6227ba7f2c5570aba4b940cf8f350a753ca6529852914c1121641388931666208c5b185e904163ca40ed8fe5090a2bfa9a0c3eb14454cfe72989f6a033279c4ee901913bd02ee05d80849a2b34544fd52b788ae4ada07cca3105ea281a01dc0f90075452652485b114ad34b66968a54a11f19242388aab0a16072a754c98f12a601f242fc4f104c2203442f807d0b6e130a6c7cd8f11651fa63368667146e1dfc3f4878514d51fa64e4836f0082299c53687e9267d38be5128feb211e) (ReplayFast.packedGroup 6 0x3a744d481fb00324264016412b86fa23dc99290eb1bee0134150812b00da1e148294759952e05bc1be85350a761d645e4808504520d0c3b88c61a18a3ccc3a381eb04da07325e4c16f06fa26a429a8759145e20846bd8ecd0e9a237c5c489c111ee287c74e89db008228ac5e4820106de2eca5e4c37d06862bbc0ce8f1d08ea17642ab497d833a040a410cbc9144220844be816f0476192450f85891cde40925f4c607039e2e6a5e4c82112fa05bc11d863d144a1dfc5188d2713b61e2451585890a6a10f46ed8a29179210d42ab855d0b8a17247d38d4b1e592f2611d863d0c9214d46b585390efe0df4042802d1cf608a426d834315de3e3c20882c91f4e19fa4bec16f1042349c4ed8789145616244f98785145e25f496d8a21144a14d431e8d191f8e114c9708a9b261616e47c79231168734141a5497d945e1e244f98a2b25b628944be89c10b1234742b28a1e92fb20840b7878914564c9476d878513b618f451792db144920862c48911131e254c50487850efe28bc518882113e633ac25148218efe1e140b7878910424b144be863d21ae1364838874692fb05bc74e878910421624737936f138214d421e8a0913b60d5c3bf8a310f0a28bc4c78953144a3b346b59071144616342c5897d11d622145e085ff0c0e1c942f68abb01b2479a4bec5350a721e244a285ad1e6e48a47ec8f8e904305bc74e89db0efe28c45828785145e1e245158911131e288441084811152289488c807b145222ec3a08a22904328840b78e9d143e4cd48124661a5b64daa2dcc16f01fa03fc11487a124aa18cc3618fa724a110de2dc8b4285df11c4807417d957e1c945e4416fa38e45ac6d5816f0caa2e120b7d1c710421e245158785145e289c3bf8a310d9a481c4ed816f13e6392434c82e126920d8c561916b1b5624444c78a1f05de288422e84370cc213d451185290b624c8c2b28be711d623c42c6886b0f4e1e4c2a984270fc605f2330c60d1db6409221bc2ef1442287c90389db02de27cc1b18785145e2b0c8e3916b1b56289c3c48a2b0efe28c436690c50c2e288c0e7932311d6206c5de8dd116f50bbe41082ef065f400463042ef943e481c4ed816f13e60d8c3c28a2f15860f6c8e3916b1b5620843c48a2b138202d4229844d1b664c2c82f80ff05de184c93f81cf1e66157c29c87fb017a1dba177c7410f121cbc30682c11e66138c29c816b0bce171433084371ec625f433f42c184da0a9c0e682c105dd05be8e3877f146220843c48a2b240e289c1be88a9047605bc50f804d21e2288c1978a2117d2138c03581f71efa4c2c5cd8321089a36cc14b8533010a03fc0e6816d044a179c2e28f2c865f117429485b12646159447589c110d60cbc978c0d70aa545ae51391c70f1228ac3bf8a310d9a1e14517920713b60b8451492511fde22a445992f122d54df6226905f81fa36ca410c7891456481c4ed82e114120d5c9be8a270416471c4548a1f266a27040208bb30ff22c1c575905f14521cec41086cd25d54df6513920713b628243c48a2b13e61dfc518920d8d9a4832903d37926fe0e1c4f98785145e2b0c9be838b1382289c3bf8a0914622c143669206a6ff22dc8e3537d9cda471a9bdcdb30a754de63c48a2aa38f289c3bf91c726d54dde32b8612a41b0d8c17983f124194dd6111834aa6e713dc15887bca6e32ee466a821f1b354dbe5a6804926db2f2c23885dd0aad4dae3c28a2e917b056c45e53698dc64d923d9ce1b05721eca6e9c697077a07746e94c6b87ea31aa9b3c6d526cb0fcc3b253639d9a1d329b0c5ad0aaa427c3b1535f8fea08529aecd0d0c0217fc0ea8440a1af37ec758507196ca16fc2c990d720e14d6e3098eb103ee034c29c85ab0b321d1a19dc8df11b22f045838ab1135a0cea9acc47115354d162d080cf1a321adc271927f01914cee0f980c91f054ce601d813f01754cb629c8d1901914c6e32c8f2aa617149c27d85c50aad4bc645988af177a2c1c5ee8db9175144061b79100a4bb0c9c9784e7f869e39fa5f8c30517e147763af91dca24b0bcc92e4df98e4a37e2547c5e92249232e3a48a8e82970d8c46540cd8be24c2a042c0cd0109050e0a18084827f04fc0424145828a021207ec0fd010903260648084818f031c04240b7816e0212052c0a50109005e00b814a802b00540a54101802a0402081c01502054bfe54189ed0abe290297bc1e9049a093c32c804aa5af2a2c8c391a50ec94aee8c392fb15051aae3558dab150e37ec2d185391a3a033c87e8a409717033c2d18b8aa40f2aa43b24dab9b56195c7a28dfb1cba481c8cc80b51cda36cc2d192ef0a71481e3578dfb21a636ac72e86571e8a1d0435586a50d0239b43bf8743200a126490389f7141a29341f88dd8a40f481c2d8892313f1481e87b88e91656481c2b28aad13e9481e55689bca3e315945284e5d8cae3caa6d5d0fb0d4a1aac3bf92490d021d0c6d58a75230e40f45f7927a9b571a946fd87410efe47c43a192491e8a1abc3408dab21124aec72e4dab9b56481c2d892bd93f207145114e5d802a168c29c92ff0aae39740b584fb0bcd4aee352874324923d1434085ad240f2b0c90390838ec625a4841526580aa273a924c77f1e8a484c304891f1bf5484e3a184988ddb19543a186eca41727849058a56a3e31aac3bf86810d4a1d047a291ad0e86)))) (q (q (ReplayFast.packedGroup 6 0x62a3cbc2e30849062e090920509422d240c5806f00e2403a0c5c121240a1d245cc8b250b5a2d241ad84a10f2e403c63585b71c9e062c7d49307224a2aac73d8f9d0ad243fc7194797824248143b2874917322c942d68b51055201dc15d8e7f1cf61e5c7ce8aab1f52159c7298e3311eb43fc98347978e561e5c2b1801b24523ea23cbc5630ad23ea471985c91d6d0b9e514868b144904961739276824304840928fa889431a743478a648243128447a812112561d242358d050696426407b8643094b129471944a191ea11dc250800f034203fc2ad44a191ea0f8c4958749055208ac204840312ca3274717892b0e92191c250864324ed12863a48f2d09421cb446488c711a602845958b070f4e1e5c5a4874b09a647f48074e2fa132156a64ec8f50e9210244b2822b07c624ac2d68555068e0d343c4899d24ed0d061a08638983f171460f4aa38c8e088c31b48f589422e8c090892b0e92157407b80fd1c664d4c32184a58ad249da250c92b0de604947d4846b81fe2c8a092c92b0f120492173c5631f5104963a492770ac604864958f9d02421bc473541219f3a048449586450a4a458a090cf9d024a0b9c09080491c6624ac5518fa90e92159c250927685270f045f34121925619145d0846b0242031c1bd834521263272090c92b08d60a4c3228ba10e920b9c7968f13068a0d2c1c1822b24ee003c29281af094a048457b874911ea16242f3819b017532763798b710c6d0a4e14991db06890a4e3228ba105260d2c115800f028a032405d4293867a101464e41259f3a11ac5518fa90e920b9c796933d125619143408f530a4a1e2493b812506f639ec7898c6f06960294115862f001e1c843c082d505d62594149829d1c5e05141d44e2f878238bc3458b8d145138be1e08a6512c624844cf8a251fd638bc347828905ea38ac40d8f79107632242958d1a9e271d24495878924ee149417386450d02479c3798f13001d479e73d83c10e923cb40d781a10bce471e2c48b2e824b1d24495878924ee149423582e71e5a19141a2834704522dc485481af080a179c0928589018e426e5618b2e9ea73e744958e3315463ea43a491c688d72a8c7d48749125619147a9846f08d6426c71991c78ace3c7284dc0f30f4203ba7a9c2e71ea603cc024931912553d4e49586450de618c228ec51d09492a8e49584978c8a11c45d0885901fe426a173c92b0d02088c17384971f5203fc2388aa30695125e49587490d02125c1c0927706fe159c71942e784463d4c322800f0de60b9c2928720892f088c7a9864518e638ec0ce800f0de60b0c8f79271092e1c828b7ca630d1629ba8b5d277215f1e24495509b8de64d4c07e509988ea11dc07f87a101f941c617e92d49ff315742ab80f51ff1409623a8477262140563798720a01f4004532869f23e94006348868b23e53f66345869f134e1ecc5374fa994961a2c5234f9d94761a2c51b4f2da0863e7479689ec9dab3b5493b4f9da67a410c796c3711e3b1e2493b4ed58f12410a73dd1ed13f538ce4e6868b1391208641081970029208605c8197002d1e5e3388f15215d137e26f802c8eab1e5c3708e328cc33a7c1a145b98dc22c0222ac3f100790c2e5848e52861316dc1fa876683f717a45b18b2b108a2d14184874e82df0e0422a402f8f1205bc1858fc70cc2276c515816f061618f43c281fb138200bc4f98365145e20843ff88df1712052c1f189a9071a287c0208bb30aca080451092211d1a16e41a546618f0a00bc4f98a2f02de07ec4e088211222263c4a98660861707ec4e0802f13e620840b78911131e254c1858785145e19863bf8d2714622824008901518723384510450f8b5a2aaa185c02f1daa07ec4ed89f3144a27041b2830b0402143c401932b26f1143e01788e30a1e1e0c330430b8616238c3c2850f805e27cc41087ff145d0c2e01789f303f627041b2882102de207c3c28a2f0a1e2b0c5158315061a37443218db5017a1c9c514868b0eaa237c3df830a83f700bc0b7932503f60e0c6bd89a90cc327cc5128a2b0cc2276a287d2db145d07ee504816f264a276c01789f326d62084488898f12a638b495f402f82de00bc992807fa49e4cd2017c78502de1e2451581fb070e276c74d834d005e28bc287863d0efe28c45828bc90d0239ec357807f145139ee01781fb069a3a6c1c3816f0f1228bc287863d1792183c30a845301f5183e18c81f70c1e2f2e799853e9793184c75881f703de42223acc0410c7a157c5d981cf0402184c61486810d860dda287c9db14560b844e08a09104224444c78953144a3b348ae88df11c2238c4428b89178230643d3916f1876375c27687530eb22ffc2878c750f26010455282071765143e287882102de14542648a1f10022f2c392909a8eb31dfc582475387de069c21241fb82de23dc50f8d7b1456270401788211222263c4a9877f1d3a26a45188b051266276c3c282e1008228bc766837726c61b4c36a88df11c2238c5c48c190f4e3ea461d842502b214547ce402f904205bc1be8d7b11ee28ac3ac843d03f6034c74e89a9144a35ac5e48b9b07561d6c5178ecd10021d4c2f588e11452306482983df22de3a8414b802e979305bc1be89a91af63a744ed812b1382073c0b788f7143e28ac4108785145e157c3fd8b2b26c507ee0b7875906fa0c8418f82a111ee) (ReplayFast.packedGroup 6 0x1ac2cf84db09c214e486a808508b616b42e285c90aaa11ec00791e50c9618a431682f1081a1d0c137894920860b4c0e783e30bc6181c440888b160e200c3b387e98efe290c77389ee8bc71fa44f1440d881a3a943a3445ba58a459c2ad432f82320e2447c8e6f152e03442f185d90b3e3f9c6d3855685db27bc5868a7685cb0b944ec8a13142a429441282ec85cb0fc485690f506ee23ac3428bc1177a29bc60689e683070b949b8411d951629b450e89a513dd04663c2811901ea01543bf811d0c963bfc0c1845b23f20bcc1978a8b14da29dc1e0834f0d26249c55647bf8f7e3b02197c0f50efe046408e864b1dfe060c22d91f905e60d3c1f88d0b01ea046408e864b0efe060c22d91f907e23bfc1a78055065e156c06b91e1178223ac713874320c50cbe3bf91f9069e2da41798af316560fc402a85ad21ee23ac4788bc7065e1e9c01a91272351116e2358cd50b8a2e9a197cbbd178229ac53a8b8108ae157454f80d723f246948f0418381ea1dfc08c811d0c963bfc02a802f065e2a2c53589351366290453a934b234623ac474845708b611645e08bbd105e2a7c5bc818323f10cbe07a877f023204743258eff15862cf419791f8967b00bc17a8055064e2c1459e834f1216342c3498b2b133e258c49091a8967b0bd45368a7710b60d3c34989278bd2237c7108885017a1efc2ff411d823203d43338fb500aa1dfc08e802f160a42044818a6d140e37cc4f74903838a108a08ec77f023203d43338fb500aa062c481892723c60fc43a19043121604744fd49279422276496d89f092071dfc07a81190cce3ed40c5805514da281c2e8d2db13dd047659e89d6823303d43bf87850e62466476d811d0232062e8d28743242d04663bf810701ea1e143988edb00aa466408e85d112060d3408c89270315046650389ef0782076c3a18118924f249c4eb91890e862cf688c89fe924f1744485c2f31215240e1a68a6d120627ec535922512170fc46b08aac8ba31d0c821411d869a015401788ff160a4204561811d192e1a4c80b411d91be238c595881b0f4e249c685923281eb01548fb85d11db6242c54d8e8d08ee137408e85d91e66156c07a8b3d229d04763988e8d153611dc29c811d019e03242e484e3167b003c0f68ea2823b04742ad490b8e620d343c2877f11ea1d14495801d0e86472c48591ad22da3bc22e8d1f7009a01543c2872f167a03dc2e84b5185320ea22e8c63d0efe17445a8874323952d463bf863d21e2007449585d116a227645098b9990e21d0c50a4b51925617441f88dd90e86242a00ec9fd13e2478c00e492ba34a483a485d219239609dc852868513ce483453745d1805e11f484081c50762174247ac02f08fa07144fe801d13e122f66e28e0290e31a1483e46d18da246ca168c2d1214d216e3498c9689bb1374293435da31a26f41ae89f0902727cc29a843d0e86376c4ff442393f628043498c9711be2d5421189171405108e47187a71402275c2118ac513e1108e47187a7072e28043af8eff13ae3ed4561926d18c5070e58d802f0ebe42044388693192e00bc58d81c513ee275c4c3894b11b2238c583882d0f4e364c56190e507d60b8463586d3083e108c3de8aa5268e054488a87e1100e0e7c1d081ab00b6070a3cbcbaf094b2fbc73a44a193f62c3c11d91d085cf2d8c6e4418b820e0e2c1c489d91342242a093c92b0e92048478e41258e8a00ba090c749193a031e39581251f3a38bc0908ffb12561d240c588c9119e231c5958893160e031c8a0865f0eaa4c1c99e83091cc239aa063c1251f3a24ac292818b11a61e9c4638b07119e224c4648e2f02423fec3408749018e4cf479681270eaa39ac1fa8e4f0eca10943618e54824f1d240c588c916560f143a8858d260e12841f5874505cd031e0638373024e38ca250c18b118e2c1c71787491cae02847b681271e59031e11a8e2f0316231c583936911a61e9c467889302423fec250892b0e0a44743aa84a507ea031c8078e3300b6013c1e281a923791296717818b118e2c1c9b488d30f4e2d44250892b0e0a449c050828f0f26403c4098e4f0f2d031e252823510b639ec0928f9d1256031c902485b8316231c58388cf112604847fd8e2f0eaa44749b488d30f4e23245958b5516a21284495870507821ffc8da803d07ea403c3de805b117912960c588c7160e2d54717874906fe0e145cc92051cf6216c8314127824a3e744958749069a0d6c1b38b991cf6031e02392c90a4a32642538435018e03bc093418b824a3e7449587490e5a0d34796837306ce197c7198e7b008e4a147998e6e824b1d248579277024a062c39690311b622e620c5c749215e49dc2b48e33031625945a888c716aa1294583806f00ea0fd401e87671cf616dc47a44a59c5e1d240c58965118e2c1c9b481211ff6233c44985b9223a232459581250a821284807804f078a1d442c693070f8e16fc8f48cd509493ea61fa91fc824b1d2485781249ea70dec6fa4db18e9242bc93b848102420dcc1b38e331cf633546d88a96894b1d2485784a49d6b3ad43a84db19b622a7a789c38306fa02d275bc0c9024d39ae0908ffb1c5e44745a884a1201e3f647ee8a64991f16346474e2fa2de04863a4916b0e92048464ec96503171e0449541218e9204845cc835b240a062c0509030831704843a48b99208e)) (q (ReplayFast.packedGroup 6 0x1dfc54281271632237c442881b0bfe10f429d80bd062a076c4f483811a4e214453847038056159452642338efe00bc17a8305135624b44b79265069a2a141f581c50512359c1c08bc1142e4ba483d8109149a497441540918466024468c8b588467156c2ae85070e06114422684531b66012c31e90a90bb214e498e806d1646003c83782328e073eec2ad44bf8c7a195405a4091812214ec48f88fb217d02462268453097e1d2422684510b121dfc79985a30bb202442ab46f7864207dc59c831e818b031400491b08ba316bc2d987c08b5719345bb45858ebe394c2d88b050e863f0a254c6d30b6a2d9a250c2cb1dfa1c82177c5a507aa16940fb82ef06450d86226861685df16940fb85ab0d6e14cc30b42698f1203d2103c9d70942280c10389fd13e226f48f1903f140617444638b0704d216b42e38b25140d09a64678893118e2ad417780d718aa27cc105826906661c9498b862285df31544f9820b067209a639f8248840f128450189bd13e2478c4eb89871212252c177858506c2281413488c9118e234c5958843160e1e9c2b389f70dee281c8c48e991eca2c941848b4901422ffc2d6855b01ae0cd419c872705fe081c3db8aa50fba1e4c3c8813b0b1612a42bf46f793e2478c4de84a1140616142b389f70e7e27cc360c9890bc7035c58e45d18ace27da1b0c77d0942280c3c38a0706c21cd468845858942280c41488d304d10bbe2508a03137a159c4fc89f70942280c4de82ef0ad227d2250c38d094216142e88d7b140117464fb88f70e0a26a40154585937a23dc2b289f48943275c4f889fd071a478c25085d113f61cc432d8a010b0a3bba2e8c9f113ae478c1c684a120221cc2250c9fd041626f44c38909129632844fa80410aca27dc05a87311b66193c06b8a0105c22ecc3fc8b33156a3d0c41f8339066e1d4c1f682ff05fa4b621b0c75f23121d944758b5504d340c44f840d591d62d5481f401d8ebe0072052c04b02020234566863d13520e3410e80388123115c0258f0501fa146c11980911516281c5428a770ffe029446f8a7f177a2f72048c82101ae03540488a0481ab035c06a8743014a00bc689904c81ab115c06a918913fe39dc4fe42338c7a26a47cc9243071a08840e5c1f304a10356566808f10de08cc06a8b051eb60b9432b81cb03e647541d441cb9d2e4c5206ad0ad21ea0ddc47590a51782220a052cdfb0e8600bc1ed8b05176e2e0c12c81cf0cfe0a9c2848fa72305024654191a514360bcc19a8bc111d64b5c3b28e2714ea1b0c53e8f991bf609a433f402b865e0b4401585d90b3e168c2ad855719f6369429d402b85a21e14197804b0efe14d429c80bd1a8e00ac21a802d00d201ac06a8c9f173a42fc2ad8db3164616b47cc80a50c96349c94f82210a36410c1288e4d01220ea401788ff03963f0c47588e910362cac64b8ccd1409072e5458ae5140d029629a802b086a14e419782d1005a01a45ce90bf1b661e143bf80a50982072c178c2c5140d07f63a189fe839749b42ad85ad16462d943c2877f03960bc40fe908085e314e405e8535087a0e5c3a182f083fb240c01741cb8b8a34141a3834b0e5e42a2015c32f05a214e405e85351ad610f43c2877f0aae15741e485c50b9201a40338171001e3cd4360802d003207f4015873103960e0477f921f058a0d845358a8313da42046ed84238e8629f21b0c42313c6232c53382e10e860d840174423878225441698a790e862c6a169c46525b62792162ca8b14da1744542402b817a012c39782d30c963acc10f824d1dfe487c017802b05aa0b1433f904306c24a5c545436185ea0eb41f58365061e2db420f42d39a8e02f493686671a960d8436186f7245e0ea47e2904305a600ba1e4c8fb173a2d3a188ca831c3e29f2178d04306220bc45358a831b0229f2188c9e313d236044f342f18efe0bc44cf8963124227ec9128a5514ca48ec71083c90ec623ac474881b19a6346c18842f19d7a22044458b07103e0bc44098a0085e3076c18882f312b90b4e5728423140d0b46962832f00960b4c2ab855d0b8a17242ec8fbb001e14e479a837d04760bc4333822b0b9e0b4431c42f1843e3e44161824d03e2079c036844b01f90b4e3c2832f0efe0b4c11d8731161e0d3417885e30b121c0c3a1877f04761e148fc8b0f060a410c2508ffb2472472c173cb3f05ce23a2381d1f9005e2c1423e8bc305f63da468545e38a6a4c0429c42f185a61cc4746847705e214d429c802d0632021426d840d9d464682178ce8d161e1cc41a6823b0f0a4b14197877f0b12164c2ec859f1e66156c01680d7104214ec18b8319010a3cdc207843b005e2c14630874704020b0434082f10e0610344df89d30676325a206c5e3081a4842381ca831a6e285a2f1c40d1436329c723440d86720cec4138d4f1666290476f89ec85e3047454242d38f0a4b14197804b0efe1cbc1698fbb0a76431429a855b1e662084206846b0bc6199c91484750c5a003c1788085080631822f1d013228e087c10d8544881b43142cf8f27258a156c41080d71e661e143bf872f00963cdc046808b081e0bc4333921f08f6497c0f88019005e08cc12682d5081a1c0c01f80910cfd10368fc9043081a2a2c1ac8f38881b42b41ac930919710bc679987850efe11d4316808508763182169c785065e1dfc21e8da7086a) (q (ReplayFast.packedGroup 6 0x1e3417f87c8848f1e145458a7f048e2a1206fc78514fe2a1454580df048f3ab450340df94fe2a14545868502624b144548a43238227bc06f8baf0c7a26a499b88b311723ac411d834d13aa2e243d3860f143a01045628615176600bc226845304021afc84690370109037e4548a43150a29dc54592c514fe1a1409889ef23962ebc45e823b1166294c8788b89065e1fa427181cf0e8e0f2c5cd40db81be036c5534131848e2694361813104ca09a43bf8a7f0d961b243ac87a50bee281c19d82fb19460bf417f87270e4a294c398838913aa038458789ef05c20d3434289b7127225ec318863308ae080426c88df11c2238c5c4886b113e1e9c2a985650ea6375c2e88a43154a1e547e384b1086648ec33d844104fe4caa26cc0e10d0a30143a7858d0b160f0c26c879310d62a942d985528677091c3bf86c3026209944d2826914fe1b2c36487590f4a17dc50387310712275458789ef05c20d345298327102620f445988df158a375c651863304020cec411882716c62ccc61e856514da22a452148138efe1cc41c489d5161e27bc5e08afb067517de3bf8a530d0a26dc49c897b1d5a0f04179834f11be38845e080bd1c522a946d18ded0bee17e43198791040246ea3d2c77f048e28743ac8269134a04c43d2823b140d1e963bf8a1d0e921e947b98fc705891e963bf8a5314863b6c7fe4759848e1dfc2acc7851515136641e88df0ea64a743a7449b88163e7a206c615038e332a19dca5322e62872134c1310e621dfc3c28269134a04c43619353048e2a2c5b9802b196218cc97084dd0676156c19f840d1b4614e4799849b012241045e4449b8a7649fc82080a4881b0cfc85f8f35038e064c8648614867717642e48e730a7234141108227010a0e32134c78507120e2c4d2908f048e1dfc503826905890a465628e431a9d09962ac8247848e46dc119c24700aa42b43af81310d8608cc688873104ca29349a9936f258a00ac6588bc909c611dc307904123f61374299840d01090996123875f04663444098823b1eb6285c8568731069a499436180e104ca257429485b11ca623ac5e0886b06724adc2a942658e8a1d7c3a490ad0262431412382331a2208ec7ad8a170e620d3453c802f076232e419d8bc1163220f44758cff0842370c26c88a908a6068c2d6849a8467091c9328365078229e436f875f135624b44b790ad0c3604c43988233046a0e0450b8f5b0022128c1448e7f149a030c40d8e3f042a242c3f992ae8467091c09890ad0e6208cc3a2926507820c1402a86c3071a204c614822901223f1c52685652479091e85686c70f0a29f4123932513ce0a4496d826519fd0a463af813111f23442132c24702621b1c3c28a7d134e24a44b590ad0ebe1b0c99b8c291db634441008a15208a39fa123c6c70ebe41843c28a7d134e24a44b581310e620d3412382651a22243c47187a7052222841f884a3186a04247d942918da61b54363896b134e1e1453e875f20c204c48568731069a09946888247121e238c3d38a3b0f6e1f741e088df103636ec46c88330d8608d417092db0296356c1c68dd719fe42d43b0813b18521d14114895d012215f42948a4a84cb04c485686c70e620e1c4f382e106fa28548228247069a1d7c830878514fa1b0c319820104ca410c3a688df11c62e245e087a717660ce4085842484cb1b1c09890ad0e620df41c389e7208a091c1a6875f20c21e1453e88a9179248f43408759168e1d32123c1310d8e1cc41a6875f20c21e1453e86d30daa091c1be8387142a41144f382e104ca20ec41c8b2b160e0a4451987a5078635da519c14f078a1d3c82586811d611e964d38929167234a2148c6990b161d3c52c874518ad0996784841f1bae1d4c8fa8c570b161d1452c424782621b1c398834d0ebe41843c28a7d134e24a44b586d30daa34441e0824711be238c40d87a71b761e94519895d0b1628ec2c691f51be201f45528f09101a0fc41f588a11902075c0058265052128ee1fa81a71f6528ce6d180bd15ca04923d2c7090d321a6c43f8dd7034e47d2123c6c70f0a29f41e090ad02621b0c556904b0d021c1c6588d6910de115c6148613247a10f412381cf13ce157c02087a492bb296c3638a588c4328f451a8a3b13ba28dc5198621141627d429485eb1a0d122606f8e6282631e144d2863d22b6269431e864b12ba1dfc0988fe9134a18f44ae84890e0728f438192648913269431e877f24762574325813120861b1c4f782c51a2212243bf8b0d148512263bf8a4316320eac6fb802b204d04c63bf923b208629e453e89e714b229fc96d82e10da61b544ff81310e9a1d3c891858d0b160eac01591f514960fd46fb8c6b20c223c41b781a7109104c653c877f14fe28ec46f88e111b2221460c8b07106630ec28a84890bfe181c0ec81310b1a2ce618491f4826317b439189a7125225ac18491f50f3a2a944308d0d096a04c42bf4489891228ea586c5eb11be23844428c190bfe122461d49a5934a2c34856934c961b1dfc7ed49a5a15a15624aec649215a156432490ad12ba1dfc53f495d8c9242b4362934c924f4b045214903a1aa1cc2445d18714e9220e2ab855d0b9245ea437c63d0c2121463638dc08f4719343d142d78b8a003a009c36305ae0fcc36f8012904b0c243de8e1d1a81204e3c28a8314f2299c2f5926506ca) (ReplayFast.packedGroup 6 0xedc3a889b509a6385c64389a5105e2da417a8c4306260db4010815f0f361ee43e6880d018901965b482f516561e045b2836715e60edc3a88c89134a26d42698aed051a018445287b51a5204444b785f900ca1a82088cb2b076e1d445b48b6506ce32244d282f515e626d42698aed051a34a43dc880d0fda1e6c3e6830f105e321c0628b6d0aea211408881bd1dba1cb25b6c3b705ea0e7c62582b515f12d9659587810e9204bc18283970e76413a2fcc9a516560edc4da87510b1a4abc26989a5105e0edc17a85f916da21122fcc5f90d222d92553c97312622a9a5b2c82f19a619cc5b24b6d8aea33740dc8c4a96cb32b41d1406596d20edc17a836710323a14032412f8efe04ba5acc28d1f4606f2097cb3d0dda2cac53689b50d2604ba5a3d24721512cf65b48b2b076e0bd459e8731069a23d259ec6ed0cae1dfc11e4353860a0d744ec835313752ce63988539069a320a2c7cb2b0ffe20bc1f5902d02aa2ab426982f5108a15d42c746ed8f122cac55687ff09a620bc1f5902d02aa0bd469e89a5076e2da48828d33061e0c4c1b18365004606e493287b9155e1bb24d2cb6916560edc17a89a5135e2ab43ff8b390d0216244d58aaf133e14e405e830f06260d8c0e7937713052ce64d28b0d8f1226ba581c77f136d2bee5ab883c957302f418981cf09e928ce59583b70ea216245b48d30934b2da459583b705ea0d9c47ac7ff1a660c3a432c563132d06f62fe81bc909f384c3ff481d8b1a2cba409c23d13de0dac54447e98a661bda3d2caab10b2067c080475996061c523a9c5ef06021f12376c7ed03c1181607b834b045611ac00745f78b9e2ae41a24559854205c403644d987e2394a252c76308821d92250d1210dc60fcc6324499a59634b48a485b108fb119452f42938b620a4a22dc9cf142e2e5452644419fa64c12219c4a105d601ac91342f183da01b215fc0d10ded08f608e812f8f122a1208ec705012204bc536878515160afc50383c113de0d8c11e82e105da492408e81cf038e1d0c07c847d09323de43978c2a85db29b431e9212823b1c140488743047a04bc53687050122184c31e878508fa0afc1ed80f9005e1cbc5458a07078227bc1b1811d14860b042718f330a72033c8cb89d5103a2da40208b3310762ecc4258cba857f08f43828091025e29b43c2811d14860afc0f786130c2e18f43978f81063a05c422980d10a661d0c27189d508fa09b47ea82250aca294c9858e7308b508f60978a6d047a0afc9628bc909c61cbc0fb86f7058b185c2268084857f1c14048812f1e8a29b211ec705012204bc536823d1bf61abc844423d8e0a02440978a6d0f0a27bc1708a0706c60b1411e87431516281c1e080f9057e184c39782ed0ffe457c6b142ed8b1211340648538857f073c3068f791db62c1211ec705025e29b404887851516281c1e089ef06c60b84665886f0c2e1cbc0e78743005e03e447a82bf1ef21fec1f1912b04790b163828091025e29b43c28a8b140e27bc1b1811d148627541628617039e480c3fd82bf06750b164ea870501221d0c4f7811d1486281c1b18705012204bc5368785089a126431e88f520be4b02097c5590bf61d2408e870500560bc408e93351ffd04764f789b7127225ec240811d14ee0bb453687850f122a2c54280910cde1d0c17086930bd200bc1d88c971f360b6446f88e111b21b3c4428c19105a2d1469d85ff0e2a074c264804510c6219440287bd0f26098c1f4812f07410476176811d0f121e14162411d8f122a1432487850122281c11d811d06771d0c01742ed85da22a450342ed8f121bb4048427f87d6304c0e288f113ae1e9c66342658b622f9a123c4a50e25047e047808b0bad037e60e80df115232841c58fc71255037e0488131183a22a4650838b01be285482289ff246e279a06fcca1071635f445480550caa04c460e811f13b2283c4f888711d5a284c46c80df160e230208fc0910262047c074c3f11d5a03a43b2411f915202447e3801c81bf11c46ae82cf023e491c7bd40918f0a02445298247140e2a2c53f8a850d0a037c46f826514860f0419d8f75143a0bcc1a78e21017a368c5938ded0bd629b2132c09114a62a1453f80df11be2ef47018a77048e281c545868511c23064098826513de349c50e82f304fe29b40c485eb1bd909fe4f78a5323ee3ff2048ca7f150a2a2c342824701be238460c88df10362214098827f0056046402582ed0c0a18f46ac8091043a07a49aa8c4885db091c53f80df11be221440d827f02322754503813100560d9454583c1150a1a14470889f178229dc05a921b1b660bb412c80d70cae35647368091143a07a496f81cc84ff2a145038a8b04fe2754342836506763dd497980bd0a7214ec59385d9087a29b45558ec114ed0cee5458a8513de0b144388fc714ed09fe8e4908f13de21c453b4269909e2872123c13114fe037c4708c19048e27bc3c28a8515161a14132cbaf1509091e8e08387048e37fc015424794fe037c54288df177a3a745298a771c062d3452140df84ca091c96280df0f0a2a2c53f8a8514da1a0c86c874d190e497c2c483ab00da14d429c8f6708960212132c78515162a1406f8a7f190e0f0c53686830e9a058412385eb136e24e44bd813113de181445988b1110a226c04f8eb9223e2b6c1be81d30f6234a42588573143a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac44d986bd135618ec678861500a201cc0298071009e01bc07591f506ea26bc189898706d61ac44d986bd13561d6422889928eb315a4088897e8d7b026404d86850eb11ac61ba89af0626261c1b586b113560144039805300e2013c03780eb23ea1cb44638b070efa1ce44db8ecb131d1ac61b5805100e6014c038804f00de1ac48f981db10250dd62fe8313130e0144039805300e2013c03780eb23ea0dd41e083631c8a46d21bac07300e201bc029804f0d0235c4800431381d60c4c4d786bd06420c8c1a683ab236a20fc60c878906ea26aa35ec313135e03444bf80eb0f1226ac1ba88b90f4e0dbc8da912707562e6c4c583f116050dd638281311b290c4e1b883750626264c1af8997017a034404a809712fe216404980d711a21f5408a43138ad20c4a1bac32307562bec8da40eb81d61f344d7837106ea267c35e89ab0d4a33c40e788128d7b026404d88130e5a073c467861318321af21bac7cd135e1efc4d980990136024c4678c1906ea36bc4d5437581321f344d78371012a03ac1ba47cd81d60cac3c489ab0f7e26cc3e68865a36a0ec42fc47598eb21cb226ac6a51aaa1ba43a0867f09aa3c9c67448138e5a2bf468147bf8f7e19ca3e6c0eb0132025441e883f171230643e647bf8f7e26ac0758099012a0dc439688cf18322ccc3e6cd95135a090a3dfc783135e0dc40758099012a0dd639688cf1666090c1008db481d703ac1ba86738f0a26ba1bac37106e903ae4d9837501d60dc44d740eb80a2014c037807100e6013c07591f30132026c32189ab0d261c544588b2b192e17e63a1898e86eb0144029806f00e201cc02780eb23e6026404b809b06ea26bc32189ab0bf21e144d986930efe00fc38a88b3116222e45c48b2b0f4e340c3a78425039e0eac1f88b9b131517e611a8375135e190c4d5805100a601bc0388073009e03ac8f98d91171222cc2fc85fd8f0a26ca2fcc099013636ba1bac0eb046a026404a872b0e5a233c5998d910486340c1ba8201039e262c2fc866d0bfa265c2b3835f212a25fa2fec4710c72157407f8fa68bf319144c985630ad2265c5dc897e86eb03ac11a8d911a06073c1ba832307561d0c39d898f0e821cd44db82fb133626cc1fb872d1a6a2cba1bac32701d608d46c8835f132e03444bf8569132621649768aaa86bf159c189c0d112fd03ae075863f0c7a26bc189898706d6264c4d78099012a158c4cb85570aba17247d3872d0c72233c1008fa0862703ac31e89af0c7e264c0318563132e1d0c0688e6f1b12155c4c78589136616b42e38eeb136d03ae31684570c7e264c31d863d135e03ac1ba835f06d625fc4c5898717722192075c9ab135e026404a809b0e5a233c60c8b3301d61c54681848d0d023402176ca8b20d64a42134c06506d62bda11ec0850a7106f60de858d0b161ee20dec7510e9a0f1434e87b8807f08f401f8785151606f41e08305046a24e44bd87891eea2a1450e8e5d05e60d3c5368693239227545568e2111be02f405f8bc11b4609a453b908f14a649040708ded07da0cdc68687f1265d09a60de823d007e1e145458789150a39745368693155a237c4428f75143a0bcc1a783c11c4202f43df41bd847a00fc5a68a0681233ccc5ad806c807f1e14545878901222a1411e82ed161e281c01f8aaf242629b201fc23d05da1cc41c08a1d161e281c3c28a8b0f12024401f88df10362fec0e786130f0a2a2c11e82ed0e620e2c4ea8b0f140e0d341c08a1d05e6237c40d8c8b078236ec5fd88e118322f0444281bd0f122a1411a893912f626dc536802b0d2607749ae8a531e5232343f880e104d24cbc4c242ed8f0a2a2c0de8789150a290c11e86570c9629b40158a770d26294c7948313140e17e446f82ed110a27545a280d1039e26e22fcc789150a024442d836d8e8628c2176c789047a195c0158926807f00fc11e8a43037a2a1417685fb0056294c794836d140e0e1c2b289d501a23cec7c1458f91022364300874f039e0eac804436d85da29dc34083138bd2117411e8235127225ec3c28a8b03f62ab41e0888f11be0b645be88851bda2e1c2ff82f305f210fc44c403f85da17ec0158a530d0208f4992864b1a4e389474e92590f0a27540258a1d069a281c01f8a8b01c20bcc5568bf111be073c5e092df04a10bb65368789012237ec6d592c505d906f63a08789012106160f481f3263d044e3a08f868223043c35a90d280cb0194097811115120c148688a3282232cac4da83b70ea2134c088828d004602c44d2882f07d6441481681550f721e6c45188750b1e0a342fe86730d4104465b482f5076e0c4c5958d330ea103160588b69025e206454040b1934a20bc5b48b2b076e0bd44da8751190e385c26980b10b1a0444621831300421e6c3dc87cd101a044c0624111816220bc59583b700ca1c146438e170ea226d426989a50b1a008c3dc880d16da15d43f6858916d20bd442281bd046a07444098cec81632cac1db8751136a134c70b89a516d20614088802301620dac86640b1830a044459589b50d260edc3a88e17190e20bc0584185965604bc4da86810d260edc3a8858916d20bd452e8a69157214e2058c0b102aa312c5b681b91c6a2022058c023165626d434983b70ea2134c70b8c87134a20bc17a879b0f722d643ee87ed101a21140f08b6d016206e40c241119656) (ReplayFast.packedGroup 6 0x35f44b18b5f0ace250c73783671295025e39e897b0b261e244b7809712861e144bb846512c634742b28956812f025401a8e6f1db6252c4a7834f05e6488a04ac035006e025c4b185e916fa223c5b180952236257a04ac09512e600dc01a809712c62df444a87df006614a42a983698b6204763bf803e812f02544b9864f12de195c01a8033006e1dfc08e86cd0c4a22543ef90f1012d0d46232827f8f0a25da04bc95f0a5216c42a94095806a00dc13f894b012a258c5be889322b102562b389430ac6255c13f894b0ca219642288095012d09fe01a80370ace250c13f896316fa224c46780eb0126251a13fc5671286158c4ab809988a22a5a04bc0970cb2158c4ab409792de186c39589470cd60dac228856712862e2c30b80371bf625ac7f08bdc812b073c04a8a97129502564a3803500620dac13f824080e70bf48e940719f3e0de474f406f9d1e2942029d2450e9901462ea8fd0809f00fc77f8b4d2651006e04a89af0bfa006c4c18095135e013c1c389870702262c179834d07821af441e883b10362cac47a404f812a26bc037807100a201cc0278053012e335c00d89830efe1e143c489b7136626ac45b846523e5025e00d8983012a26bc3258097161e261a04bc01b130602544d780971a4e262a04bc09906d2265c1a889b3012a26bc00d8983012e0fc41af80e1264a25fa1b4c09906a226cc00d8983012a26bc3258d27161e262c4c382f3264a1e2428d89ab12161af492e86850e86269a1afc34f22490d4604a8672813326dc04a877f135d025604c809513160fc41f28351136d0c4e177853d08a6313419140c58d06379a04cc0951316031404c903084e33e0c06784e2812b02544c380c504e2234c3d391b50d7a0eb44d98739131d09c6062872c822b087c6cd854481370de432c8f46812b006c4c18379018a025404b809b12fe15a42b38993132e11ac787800f1d663e4410f83e31626035c893883d0fa6045405e85391b120c8479e831e8137006c4c1809b0036260c1bc818281d703444b840c5869a006c4c1837306b60d9c4bf898b130e060c04dc99706be25c200dc0c5135e0dc404d806f00e20144039804f00a603ac66b80c5135e0c4c3c389b30e5a234c3d3801b0dae21944d34099812e026442488d2803701bc038805100e6013c02980eb19ae026404a80c5135e026c189878713661cb44678b330486082c4c5820111a61e9c4638b070eca006c4bf83e30d7a261c1bd8342803703144d7856700de01c40288073009e014c0758cd70132025406289af01361cb44678b330486082c4c5899716ce16b466a897f00de01c40288073009e014c0758cd70132025406289af01361cb44678b330486082c4c58b670b5a08044498813039e15a42ab855b1326115c234846d01fe2e7c07e801b134e09c40e64313813601bc038805100e6013c02980eb19ae03144d789ab0d9a37946ca409b813626ac3c089b6813726dc06289af062626cc04d898704d20d4639f898e81370c1406289af062626cc037807100a201cc027805301d6335c04c8095012e026c1b8872d1026233c4698c1916661e9c61d8243236a1094349820504160ec40f18401106a1f9a189c77d136d09fe5998990818b17f4037807100a201cc027805301d6335c3c489ab018a261c13f877f136e1194454899e84ff09fc4cb8789135603ac4c9806f00e20144039804f00a6335c22e8099012a026c3bf89b70d9a365412388b313362154862843d091909fe06289870f1226ac037807100a201cc027805301d6335c04c809504fe2e24189877f136e1b342328d95133e22bc6508b07065e1d944bf83e307e20dbc4c591bf04850c4e062898700de01c40288073009e014c0758cd7013202541a6837d0486082c4c5427f8f1226ac037807100a201cc027805301d6335c04c809b04fd03163c489ab00de01c40288073009e014c0758cd70132026c062827f91661c4c3668b02818b1e244d58313133e01bc038805100e6013c02980eb19ae2e241a8898b04fe0e0c39880c5132e026404d877f21e226dc60d899a818b1e2413f80c5065d09fe037807100a201cc027805301d6335c3c489ab060a08d44bf83690efe26dc43883c10d9a269c13f85f8818b1e244d58313133e195406281cf0d6222e43d38ca1069a1af61e091b48d6326ac04c809b17ee1c52062c78913560c4c4cf86550132026c3ac87fb17120314459898f0e261d0c098431380de01c40288073009e014c0758cd70132026c0ed869306262d121a8c06f00e20144039804f00a603ac66b8099012a0d449524017973602246e58b37038e08bc93a90bf058e0ea43a28165002d0dd62238534865711d4441431396c64aca075c0eb0d6226ba075c0eb00a2014c037807100e6013c1ba91f30626073c195805100e6014c038804f00de47d404c809b1a061fec5c48b6311663ae44d98783135604c4341870e86570144039805300e2013c03780eb23ea0dd48f985eb0626073c04c809b0656190c4d581310d06363c38743758626073c07586b1135e18f435e89ab02620dd43acc32b1a051af658686b18626073c1b8881286eb469c6ca431380a201cc0298071009e01bc07591f50626261c1ba89af0d6226cc3ac86bd133d1d661b581db222e2dd468146bd80a201cc0298071009e01bc07591f506ea26bc189898706d6)) (q (ReplayFast.packedGroup 6 0x1c7454799800e006c55d4795800e36123c9c0071bf11e4600d80071b791e3600d8d208f07006c6e3407b803601ea3acc0071a191c3e00d8007195d1bd600d8d2881cf001c00d80e68d7b001c3cc46b1800e1e4233ac007003632fa339c0070f2917f6003878c8bf3001c00d8aa48bef001c00d87c089af006c00387bc8803001c00d879c874b001c00d87b680fb001c00d807c870f006c3cd436980361ee2030c01b00c10d7e00d87b486a3006c3c9433780361ec2183c01b199d09fe00d8a9284872efc38e42418036001c48c89f713be29447168a0c847f19fc26b922683070d1c4be834282ef32f429c416f9e66330a057d0c11459025e5448a2d14e629a450c85e910a5025637a8f5080f3066c1d440378036001c41782fb156224fc1fb8cb91c1e0ffc27b80e700fa02bc056880d108a31c41d282810ce900d60fb87e90c2d00ce2e2922880634c7409f8176800f001c4a7803712e60d4401b8973000e253c1ad803500663b644c483f112a61cfc4bd4007806e25cc04b8943000e0dc41b3894701d6252a003c097128602544ad807912f6001c4b3803712e6158c4ab8fc70062251c111837f0c9a102c1a14097812e025603c897b000e259c01b89730b8e01dc66a875880f300dc4b98079128e0dc404a895b0306250c0b7846b000e259c01b897308e22aac78785ad001e08ac84f8b66830711ac4a3800712ce2a7c788803101ee34140078bb90696252c7c984030c7607144a94095806e25cc03c894706e2001c4b385630ace255c4a18fc7006300dc4b9803500621cb44678b331b2e09044a581cf21d501e60038967012a01e44a1837f1c7501e601b897300f205be2b48956812b00dc4b9807912ae1c3c01b897301ee158c4ad4079800e259c111864d00f20254237809712860dfc74f85f6812f256c01b856712e5025600389670c9a2a7203cc00712ce088c57840778b8e2aaa03ac0510df63a4a01bc037156a001c4b3807512ae192401a80330efe1e144bd897711ee1e241a6896f00f2258c3498077128e4b6c4a5823b15ea253a03cc00712ce01d47e38956806f01e44a787f9000e259c03a8957006e00d4018877f0f0a25ec4bb80951296493c3c48b4d126625bc5d98946812b006c1f8895b1072236401988f325ea1ffc556834f06be16c40ad828f21f101e6003896700ea255c3248f750476252c03a8957128e23643c4878512de25dc96d87ff1936258a03ac03712b6001c4b3803500620c1c2b28943264a251c17080750ff22ecc11f836306ae073c4a590eb129d01d601b895b0aca250c00389670efe25ec01a8ab500f216c44af9143129626c44a783830f0a26a403a4079960e0c1c3bf897b175225a419d896a80eb258c240800712ce4c944a3830712ee4b6c99a894a806f00dc4b1800712ce1dfc3c4878512f625bc4bb869300ee251c96d8075129619241684077800e259c0198d271d3a253c617894a80eb00dc4b18035006200cc96d894b11f208ec4978075129d00de00389670c7a00dc03b816f06fa251c4a587890f0a11ac54d896f12ee3e4c682863306961b0c7d38e490d0a25aa03bc27f129e00dc1a680771296230c4118b2b16d21ffc6998c2c80ef100401b8387128e1e244b7834d006a00c4019807587e20ce44138b33176500de00389a912cd001e04b8973000e253c1ad8074800f00dc4a3809512b6025c2fe894b000e25dc03b877d0f0e25ec2fc896e806f00dc4b185fd1296001c4bb81f5219e0f3c4a9877d0f0e25ec4b786cd129a19ca03bc07712e500de04a895b0bfa252c04b8973006a00dc5af8077869a0dcc1b889430306251a03ac09712e600d4019872d119e231c4498ab51e824472003c0970bfa252c04a895b006a00cc01b86bd06d2233c4638893156a001c4a783370e4a188a003c09712e600dc01a8b5f12c60da4467889316661ac441885fd129601e403b8031000e01d43c189470486090488e82db0e4a17c40f1896b0fce1fb439d8743100a3aa44bd8af907d60ec41ce478383ea026c548875992ae1c3e2b489428d7b25cc1a6837306e20d6c4a189470306253a358c035006e2ef45aa86b116fa258a358c5fd1296025c4b9836906e60dc41ad8943128e253c0fa90ea8bfb17f44bd809712e60d9c39688cf112644742f8873b12d519ce01a80371bd117f604b8973006a00dc1b3867312de1e1c2fe896b1fc22b82339c09712e600d401b86cd1a7e1cb22fec09712e60d9c4bb8369119201943a1895286d3025c396897286a320a44699030812f0c1c3bf897b012e0d444b1409788020da404b894b128e0d8c18385f9806a00c401b86cd0c4a11b65678bb286d30da4200c77f12f50da604b8947012a256c01a8031006e1e244b786cd0c4a225c449880311da2ecc3b2836f06ae0f8c4a18cc5129d025e04b91c11295025e3bf897b0f0a25dc32b80330e6239b41a6894f11860bcc61c8823078216245b48b38812b025c4af8529006a00cc01b809512e60da42a9886d112618943bf897b0d9a0c1e3c4896e812b025c4af8529006600dc2b1856712ae250c200888f112a224c3ef88cf0aa616c44bd809512c617a4236877d12ee2cac396834d0e9e21141d583071bea252a236c46d0efa25da236c9630d261e044b74095812a3caa200c095006a00dc5be8f2b12c5025e2c9809712e600d401b856312ae) (q (ReplayFast.packedGroup 6 0x247436186cd14ae18f499b86331db627e41008a0f260a20d2044c70503c60d6419d8bbd0f2a295c4488c1d070628d41978a4508ba18941008c2b0f0a297c1ac89e105c21c143ca8a5706762ef40f18891183a28d41978a4516f64d2422e862504120804392872308c235bc083891d0eca23b44788c190f4e1c4c5d78e2b083e10940ac84cd0a2627e41d58151066e2bbc04485fd01ae02f4059479583c60d644f0878514be18f499b8edb13f2283c982923686771e141ac89e105c2297c45988eb1fde2964609833a83c70d644f0878514be24744e3836f0f12296c170896b14ae1b340f193670eca1d8c4b88b33171220fc4598dd7175e1c4c6af869906a21e524b8c9c706b22784024896b12de28d4020878914b6295c366878503c61d941f1836f1122297c2af8bb3039e08046e5834313f21cbc5fb8e4892df195422884a70bc214d20f1c78506b227844e3836f0f12296c4b5889114ae1b341708a5f123a23ac47688f117122ef460c87a71ade2ebc6af8fef1bae1a6452c83690fda078c18287432579078e3c48a5b0bf627e40f1837d0abe328451a489194ae1b344f08a0f260a082c90588910ec925ae31e878914b60d643c28a5f0ebe26a44b786131ad22f240e7838d168225ac3a1868514b125be4d4863d06b227843c48a5b05c21e1452f868112d64c141c6896f258a435a4b7ca5b14b204c47818e2692d726a41ac89e10f12296c170878514be0df44fc8aad11c2238c60c87a71ab600bc52d874314b2259e0988fee86b339b44b391f700961e1452f835913f23a748e14359938e283c1ac9305123a0bcc0088a451053358441449678f0a297c48e91c113f2259c50784a3017a2c9a4b3c3811941048e2fb87f3042503b60d780ed0245258e96e861289ab18ec26a42d785ae3cda4b0c1b31da61e2a4afcd0f1556216432286f1261d05360a68cc090cb097412d8864832b3c640ca81930689256e5e0907a92af1d0450a4953a5de36ca4a7c5071e6d0886970821d0442366c007894d9e0a156a4a5d2ff13a509be00784031a8e0f2498e817104de0ea21e4c3c919f62d0c23d494786fa07dc7534943942a42945d78937916622bc5de8b071e4924be07e8e4a924f4b9c6d9490b8f2e27da3aec389057d12761c48731089e127454c432581a216943ae832491f31b343cb43858ba63c32192c385064923d61bc9012917f41b48fd489d811e022c92b4873908e17e2430c0d1070a07d4190461988a6186214fc07d102a0b8a0b9c55b02e633ea0e5c29f03951ace10e92c28ba30cfc05d44fd80ce4aac14d8ae289f303441bd86f689df194c1bc8f4689d7102443944c58ce61742243c151084110662b48a9713a50ca6069917100d90a062f286f31dee003a0b3d131140d001611c85f10d9a059c1408ba9000a227444d8bbd1162121a140c8eb11da2ef460c8486847317c436684eb0ec623ac4748bbd1136187c277895882cf1b3427c84fd1752001444f889b11c222c43a68dcd0e1500160b38419031a17dc3f9840110c217e436689592436001446f88e1177a2d5460c896d0e5a1c3419481bf0472084a002c74f0e9a058414084c50ade0d4400284b289fb23a44768b2b113630643a689590e16131402244f98832059c43183f509ad1066366876516c223a44768b2b18321d3c20c870c82cf17c436684f911da389c59882b502ce3fba27cc6cd1832224c38682ad12d912ee2c984fd09f212ea27ec59309f91436098850c8627034c18946198d6618623bcc9c90ace291a3bbc4cf0b0518a6145858382c21bd229ec1270e9914364b08a7a89eb03dc7de88be874f1a44347833682cf3b14458414d8fe617da09fc47708ea143423b847509ea18a4918863d0c8204fc07e914f07261bda09fc47509ea18a405d83a7027e14f40b48583029904fe27a847708ea114c09f81668c533c1484844f588ee13d2286c08509eb103c0078b7105923f520b3c06d03ee11d41908323211a0c4c14b82a51a9a3ac427a863d0c5a18a44bc92270e8e1ddc3bc850d072504fe05d8167027e0c8c306923091e719cc2fb48d193ee14a44fc417d95d62ad40be48c38bfa0cda45cc4d7066d22d6366820b06ae319c75f8f2f11d62f045de817c9147246452884a313ed22464758725112122664dd856513b9225e4f2846513c506f696585b10932296a039ca7500de222c87688b52521001e00380728037006c0de489580362a9a441c01b1d0d1156003801b08a91746003801b0ba121d600d8fec81b7001c00d80da90db001c00d8e22904b001c00d88248da3001c00d86d090cb006c0038f5890bf006c003935c90a7006c00393728f67006c00387b29093006c003913a906b001c00d8e7e9063006c0038c949053001c00d91a8904f001c00d885e8107006c04147cb80361f2a409c00700364b62401c007003639621a4c01b000e0d223fdc01b000e24da01ec01b000e00f23fcc00700364c32251c0070036128a3f3c0070036359a3efc007003644023eac01b000e4b1a008c01b000e00420a8c007003605423e9c01b218d1f3600d92ae8d47006c35147c7800e006c85c44458036001c22247c18036001c8cf47bf8036001c3e347bd8036350a3d4c01b000e1ea23dcc007003632b2144c01b000e0a223dbc007003638723dac01b1aa51ec6003801b19551e760038cdc8f37) (ReplayFast.packedGroup 6 0x1ce0398a51008a01bc4e980b307020df447b80da816701cc3bf80a5016648e206dc565148102ce52887430efe469450d806f13a600bc5ca8bc111d61d042ce407394a2011403789d3014a1dfc545864b1d3a349c5028a1b234a0bcc61f882317822da44758e530b3a2b240c48b390e8625da022c06f014a01cc0e389ed0efe02945358a8b14ea062c2508a8305c202cc2f4888b00de274c49a83c916fe35bc1c18a5109324c8c12388f908c6118447884cd01b6011443184d70bfa04d40d38ece87932a2c53a84a115060b844458893177a23b44598db706122ebc38984d70d2a36721c1c77f1516029403789d3038e27b41b78a8305c229ac445893508ae155c2d6876311da23c460c87a7175e1c4c34b90430d2a13a43a190b702b201140308866838f1dfc0c580b3014a29ac53a85e911162a2c0e384811eea013c50d91a525ae0bcc23388eb14a22f045de91e116222dfa0e3c06f014a00ac802418b8efe2a2c052888b03161d0435d890312260df47e2418b814a1d040c4407393a6120401591f080df0294535806f264a29d42f4877f2332197444591c914822a2c1978a5100e61c748628bcf111d01be052877f03160e0c1e4806f038e1e244458bd50d02240a0e3c0a514d601bc8038a050792062c1c18edb23ae071a222c1a116e1071e3bf80b314ea27b40528a5120220294535877f151624d4240865b15064c8c22288ea80df0f2453a877f03160e0c0528a8b2286034487580b311fa07ac0e38bb915de372c528806f01ae0f8c294859d11d621ac2a990ed093a2f2a1e4c18b1db619243218fb5266a0e06052877f1516070c3a1897283170e040c580a50efe2a2c1e493350cb6244a1e4c9ed143629d4105877f151602945358a05125626c432d848514810e0603f818b0c8602943bf8a8b24721d0c83f41958e8628ba0c5c73107120d340c587891505062e052877f234a1c140c5926e814b1dfc54590fb014a29440ca863d0f122a0c4d4834d07024cdc76d91f7140a18d450d91a513da0bcc10082e10bb6235452f83ad0e8a28ba1c0c0a514a243ec80141958efe29d40ca91a507021d0487d8a750f122a0c3bf8195234a286c0528a511516401445a926a832b43ec052877f032a1e2473690810eba40121c0ca7d21f60294876877f1cee2a2a0caca75014a294487d877f15161d14059878915064c8c3a18c32814b1e243bf8a8b014a18f432b819517861d0c90c4195814a195c31e90fb065e0654160937d097d0b06962837d09c624bc2268f7c832b43ec19789d3014a195c4f6836f15060b8431e8a750efe2a2c0ca92c503de138c5cd806b128e0eac85b8eab207906561c0846b014a195c4f6877f21f60cbc5418a8b140a12fc229860d26160b0429c81950bce16b42e28d8718ba28ba160c0a521f60cbc25f860d0c12274c32b89ed06de290402090f10c7a1dfc2ec8f330aae115c1e483db05821d1a1e4c9ed14ea2a0c3a1903721ce080423643818e5e029687d832f15061dfc545873107920064052846b07020df44f68a0509f617642e2853904de00bc85b82f5075a32ec41e881b167113ee398837d08d60cbc2ad8557067e25ec7898add08a613ec4be8f3300da39e47c1497d83da49fc14c81cc92f748a431981731f4e422c0f68f82814b0f2487d832f0432156c2ab8101011a064c26e85e71e6647ec93f80a50a6600a210cc7310bb217142e481e3001e0b2c1138fd504320e321e4d0fb065e1cc4025897b0bb217142e485391a324c7c0078085169e4c7423d9243168e0f241c681f3044209424bdc7310ab625ec1c0837d24b603f24bdc55708ae156c06b8a830e620d343bf8a8b143646944bd8e8d1e0a42fc7cc85391f060b2c2cf85a312fa23ac5e091e1140a25fe0148bc892fb389c3b28a7d0d8637ec913497b8efe2a2c53a888b18d230243b24979a17e156a4bbc3ad005d25be6508f7712dd0b1e16392a6845f071c117497382623f124b8ca8714f62a0453985f10d8a2b5a4b5c8070bf1224664b8fc111be15e43e4483f8d7a4d7a185c83f017a1df42d0872b0f0e1cdc39a87390a6a10f44489065118a248c1858a4d14f2280452d8a6707d617ac17a846686170c2c4fd8a4714ca295417a8e6712a70eb482c430b9d061cb45258a59216a0c2a491ca6d14fe3a0c54248918ef23e347418a4b0ace273241fc77d0e6a35fc3968787118e1ce4583883f0ac6294c427ca4b149a3b2c510483fa1c2290a1b5c36b107d14761b4881488df11bc28e483f83b62e42312c3c1062a374405e8603087a213a28cc04706fe14640368cb7088e095410d80ef1d6d0956129829b04a914662278519094d0cee3bf80b3816622444e38625005e00fc19d89e1011220fc52a48918e0a189401f833b011229543c28a5f08ca4af403f8a56907f4d043c2836f14be0ec43cac69305c2391a312c7430112295452c85eb0f0a4c1c52f833b13c224743c48a5b02620b845d78ddf116622c41e1888516561d3423ed11f0b050d6636985f88677022452a8151138e4c948cc8a570cba296c3bf878508fa00fa0f1c53512a614e20a8c107011229543bf803f0f121e1452d8a5f0d26119452b8e9d1a4e27e450793050782248c6178aa901ba4d9c436411d9e621d92044c11d011202ce3c48a5a8113078c1ac89e1016602241b1875d13f102ce3c281e314be)))) (q (q (ReplayFast.packedGroup 6 0xac09241478f1201ec0928147011a0c942e482d116464b145e484dd0326435c27190410bce14cc8fd43258232037c61b407b8f1201ea092c7890249051e3c4811901be01ec092832b005600cc31e89a9001e0e349628bc921ae183c8208ea30109049603d8a0b01be49844df407b826a1dfc50e8a1701be046402489d9121a12049b688f7141a0e344548a1100f622ec19d90c5087a376c4ab411982321e240928325211e046409a8e9d13e21dfc50e80df137e38941a68789142e04945088aaf11c61e9c51d88d9160e28349b384370bf204d408c8789142e3a744f8812514222abc46c8b070efe28740a3813101be26fc3a1894511fe28341e088df10363d2c48687590a861f220a3c4a525d61d0c0a3432581be26fc505802b24c1049608c8e9d0c961e2406f8fc70096032c092832b006608840e58f331f064c7c10c8172824b046406f89bf1f8e498a08cc1350efe1e243a491f9238200444f840df81be04644f840df81be1d74092807f266a196c969934e824b1d7450880d101be1cbc32e8e25142e284c2f48e6f0a761624192843d1002286a08cc0df0e5e046471281508233037c39781191352054208cc9d914221e1450d92db26a1037e398838b13b20e244f887851436037c39e8a1d0f12285c96d8a1105ca049206fc78514360e2c4ec838913e21e2450b92db14221dfc08c8b8501be2e2c6fd4119871627641c489f10f0a286c3c48a1725b628441e08a0f02a21dfc50e82e5005e153468c81190c6a283444e822d0b0a258c474868121dd15363bf8a1d0e561624799875123f623642288b0702321d0c28688c089cf4d1429c43ed84220fb419944b58e121b440bfc41f02fe109a24cc37104161cb455b8ed888c30f1486f42d38d3237ba120c70709da1d3c26b83c3066d08ce2c6858b26461b3447588e911da2ef4595882f108630642308d6f1af20cdc3dc880507ba17f42c08303196a432c25a874b09ce1c2a030c06110ee16420a8c0110269052e7998d1c825f146494c800e81d3231c55a8b071192301c1018036802707cc68f40118efe00fc009801114c624940748a130f12128c53880bd0d26368c617854d01ae16b42ad914881d3004c0088a630efe00fc0978f75029500463c4877f007e00440e2802f0e8603a2008c77f007e004c1e083050e921e240978f75239247e48ff851b05e60fc455487650d9a24b40088829259504be3c4877f007e03a4009874900561d040de8743005e420c09788e881d3004c3a48127155a236458380e90f1202267c3877f007e43d482a83f1011206f2074c0e90efe00fc0098127155a237c44283050f12232c23291b881d31dfc01f801314c603a40a5c2d3238903a600987891f0e0cec537877f007e049c55688d9160e1d241198a711cea03a49658089a3f23dd4015401387821dfc01f8789002608d48fb8e6d116e053c119814b011229c40748a12829f195c6d580ca81131dfc0098e6d23ee1e241e0803f029e273c50b8f5b0111053e3bf803f07821e24009823523ee39b445b814b0be208cc182851b0d0a3ab40748efb11be238446c88e3121a26fc017881b113e2c1c3d38f4b14761d144ac876926ce054425884af0aee15bc2fc8ee105ee1ac20a5c8a1208a2734044caa921e9004e3c483c10efe00fc182814b04820714017874501121d0c1198627002616e449489e706c60b842ce8e090d32053c47488ed11e22cac4218c190f4e12643898deb1c5616341fa83f3070e0d7c8fa87dd0fca16d427381ab11d6206c5de8d6f0f3a16047a5813a829f0c246db8e7526ce1d8c8fa8a4b0b5a053c29c8cd519f6156a2dccead10e2237c46c8bbd160e39d479289de8027052c120877f007e1e240e2802f060a1d143a1862701120f0402a89cf125a27a453c926d00261a5c3d28bbd0b711e960d383f510811a5e1e088df11d61ffc3a785db0b1a0e9a2dcc81b0be227a449685391a3a02f451e830f173e16e422c83488c4f1dfc01f878904660714017874501120f042c48f330ffe23945f3827b11be238446c88e307ea0fcc2d685b10b6a2e245de8c19113e2c1c3d385db0bf2201c3138a4d1e4a29e2313c69713be279c2ab86850be2486c22b8de30c4d1a5e1e083630ffa0b844388baf084e292c34c8cd5066e06a44e642418efe00fc3c48a7113ca0b94017874304810b9659e92ac8483279453882331f9229ba0a5c7890efe00fc0e2802f0e8a0904538892513ca3bc450984a31a66052a120c77f007e1e240e2802f07820c143a480890d2e16243ff91dd165616c41208383142e1d0c1724697807e07140178ed10d2e285c5cc89d88d2f0f0417983f10c86008c496918f1209190e67584a28c130fc441a45db861236dc26b459d85be4d2227dca47141a277c1d883570f29029e0538334899b336c7828f99097f48c416583a8825306bc079812889333014487448593ee15944de446d838600fa1e4c9f7148e4b6c4ef438385e60fc48cd43819f121752123c0a902a604ea0e3c13117ca14f20c5c13d0fb217e20c4c4b1000d04d63c2804481b71dfc01f85570aba16b406b8c090ed502ce25884ab04b6230a052cad50f8a15dc428407386120af42fc406f816606aa022c78900de0294022807301b6192c6938e8d00561e945558859217e2e3a06dc073008a01bc024936d014a00aa059c3a50fc9) (ReplayFast.packedGroup 6 0x233c60c8b17175e304c34185b880e3193411187391446031403889f884831d7c19d878a834329843be8a5f02f705ec62c410b9f8e295430d8a0f0216191452d82410342297a09ec743024d042e19d8a5d141e0d6c7e38a55013a2aac522861b123a04f44f081a114be09843968a5b1192233c46388d30a4a2cac5998b07156a1e9c3c08a61260a31b43b2912301422d2436182bf0d021a743458721070e1ea416a87e50fa235d421281ab02161fe215fc33b14ba283c1ad8a5f0e5a2d5448e8a6108aa27e44648b2b22464c145b186a70e9e160c1d584cf1a923d5a0d0c33b14ba283c1ad81a085571cd452f413d86762974507835b027a297c0d0c78714b61df43968a61118e4c145838e2703171cd452c413d941e3f1c52a826114b60adc5079305027a0cec52e809d1556291448e85670a92271c07589f92496115209ec33b0b7a297204ec33b14ba16b40d08461148a027409e8a61023e0afc0c5854d14ae19147e382ab0ace024c4e389e101d632644fc9333018a0f049ba8a23260a1d0c0639208855716b41558461013a04f4530818b0a9a295c32285250676047c0d088c7160e2c94507916312ea141c999800f18de0d2c1a29375033617442e5c0c9010a0e522a6c13d14c216b42a688c7160e25a463e85b886eb076c312432586ea08f20c5c33b14ba11840c542bf9992027209ec781013b118452281a1067629742eb8a610b9604f42b389c7057e02744fc42bf864a29642eb8a6114b61df452f8ead165a153204ecf9101a242541bd8f5305420d0c15f809c864b175c168c73b14c105ee19282d113c104f619d8a5d08c229140bd8a5b141e04f452f82610c1e295209ec13d0baf0cec52e82d30e5a296c2d688c7160e25a45d485b994461d0c52c459d8bba1c82230c2d3067629742e38a61183e06842d6872d16ce16e4463930526822c1c3a18a590dae295c1159361069506863ba8461011e06842d6859d0bad183e2ec8d1c8b3b0cec52e8a6107c6167450785bd86b616e619d899d14b9167619d8a5d059a100c51180c512d227e44758bb916aa452c4e3446187c616b419d8a5d0b9629842308cd913c1118653085ad0b3a1182199c33313f116764638b070ecd0aae3b98a610d8616b419d8a5d0ec623ac5aa82aa8a5b14b442240d99972385406c827e8a9b0b4c2a1c33b0e5a2972288cc3114ad132e34e835088fb2aac42c85390b923cd21f7c56914690b4e19982d287172acc11e431b863614e2199c33b14ba0dc41b9838b13c10c662f487550f650b4e4fc833b06ce297215bc78114c10aae049846113c1098612084650555090619d8a5d0d2640c44678c1904c21c3415b8dad06b61e3c2658240856f0cec52e9031118e2ad44648b2b16c60d6c4c082fd0a22383420a8a6116320c62130c33b14ba24743da82610da6328a155c91d067629743da8c5a8483247419d8a5d206223245958693155a27e43a783c307560d6c3c78161119e30644638ab5055632345b1832706a21fc423e8ae9056e0854199841507de1c341208714856f0cec52e9031119e30643498baf187613b413042ab8676297481888c916562d8c1ad86930e4a0adc3a742618676297481888c7156a2c1c4678c191192226c5958b63123a1ed41ad83270d260aac1e083c5078627e413082d326ce4c1428885430e4a0ade15b86008a870d6c19983ff100638c42fb451193020bf419942618d26301475c89410bd61b2c2678337100a0f74708867b03720982169c35b0f1e0d6c81882ab07860f141e083ab118e2ad44678c1911922d8c193869305a61c9417e8601223e11f63e981cf046a3d5a169c693191a1b9c3fd88a7115a0fbc1a887f706660b4c1d2c98104290ade19d8a5d0e5a23245b1828b123a1c9423e878e8557232459586930e9d062e522817b8ac628d2062c397031623240328a5f018a4d0409ec77d14c103161d6833b14ba0d9c0c588d30f4e108417a88c916d20c3c0ab82b71976107c71b8819105e24741ce905b037205ec05482ab101604f43ed87dd0fd60e1c1d281e10a221b2406242b7875a0e5c19d8a5d06ce296c2a68a612682164460989691692061c210841f1c9e0ac41d288790316150c2de418b86763d3c52e4187875a0bd441e883b103620bc187839d20b60adc0c380a902a6062a2c8c36716a515363c08a5a8a87288c464806514be150c3bd854c8b0b2044171454d867629741b38a2305ea0eb44648b69061e234c3d388c7160e20bc53093410b76107c210905b02ae1e6c0548d2e8a87288c46488c700ca2c1c52f89690ef6298226ec5f50ce5118619d846114b90c9639e833b14ba0c9446484618e5a0d9c1b989f9071703ac4e3432587621cf45958c8706331cec52c42d187620cec52e891d05c20dc4597872d1192233c4698b2b18321e9c6bc82d308c21bd213ac3a9059609d20f4c1e90c823be2092c1c513ad0466374872081db067c7a440df819203b203dc07b0efe287203dc13501be01ec50987490f123b9206fc0df137e43ec505926100f61dfc50e8125142604644ec80df05a2193c50b86cd06321d0c49992eb194e2c141708eaa86331dfc50e807b14260b443278a170d9a049450d811912862762168c0df02321cc41c6807b01be43ec0a381e30a6625fc79941478e6202d429d83190c2904963a4813480f7051c31e807b0f12)) (q (ReplayFast.packedGroup 6 0x306415588a926de34b42208a4b13be446452642ab8f121d0c0988169027e277c5d78a4c827f1e2400b816900fe156c2ab802b258a336c31e84e3027e2f241e58b508527005c3bf803f0f121d0c098816900fe0124252876526da0cac2ad92290aae0f8c962802b19b6138c31e83cb087613320b4ce9d0f0a05a4847864b264a1d0c00b804b0f1200ac195822101961aa413ac1cb0d7d05a63c29325002e146c325874300f61dfc3c4803f02621d1425288eb178205a47e380cb0096473c27181cb0402383417989f7137a092471c4169802e1dfc01f87430f1204c43a284a511d22cac3c28045024e1d3c1d5853d0b1223ac4358bc100264c9428d864b00f614e429a80bd1a8e228c29485b105263c6413a84350c6205a474a4293811a022c1678c4908ae08042a98e0d01c2477a13ac64b04ea023c25f42758f121dfc3258743002e31240078413043a48fc13a806b005905d63bf81a2814b029444041698a1613fc2f340178e8a005a0b2c17507c1005e3bf8017026904f60b281690a71005e01f80130e56005c15b8d270f120a4c09e89e314ce0b4c1be88f70056291c155879685a7349c09e89fb155a238460c874314ce278c170896714c90a4e3a487891a4e00fc7e3863d13523b6c11d874302620b4c31a822b04520cf4206844d067614e42c482f914020a4c526433b9a8e0cec98e83330c250cee64891d907510cce46e8e9707510be619982f90d0a09dc1498a4a8667279c4ef85b119090be6724890a85a718f411d8fc71db611ac0198e8d15363e4c1378d051f060d2c4be80fc856f00fc0098011056e39b43c482d313fa344c50089d70e860b8413b89ff0e1a24dc48542d386fa0b4c799931f1f02034c27142d380d6251a15bc011002e1d2401f801314c61e248c28a67056e278c09e88f9175e4b2c49b82d18e86299215bc9fb0f1200fc7ba804f01d600ac4e485652279005e3a480130bf61d0c09382d100223fec00b87891dfe0adc044401780261e243a182d1002217ec3a4803f1dfe0b4c11d92cb0cce11ac0b78f0f0796003c201801685a317ec01f8d270f120afc16882d3826217ec09385b11cea071c47588e90b12221459585350e9e10f41d58be91d790b4609885fb024e29344ef8a4b175e0f24458837d013d0afe3c4908f00550ade583858e85571d0c28642619cea23a44768b2b18322ab48c842418042008c18a40078bd648d456f86010ae612c40dc8ef515a6001c4044213805e28b20d1c03f1511068625884ab118505760ed8ba506d60c340ae808283171e0c17c852c82f7084c0df800b0cf9039e11a8395225625b2053c0ab014d00de1f5879b08361f641a8827d1a7100265a482fb006e00240734177998a13ac07b85d31ef5042e4098bdc818f162473740c585f219ca058c157061d02760588af6807b144c367870a802700f452d8013034100f615b80138676297401e8a0f002628d404e80c5138e33540bd40c58676297400983ee80e30b8467781db182e30ea01ec33b14ba01c41f8835b123a03144fc872d118e2d54583803d1c4e062c52f40c586762974038870507e20d6c48e80c50f6a1cb451188c7160e0e1c3b240c5802628d419d8a5d14be23142b489c680e3296c664833b14ba0d6c52d810b00e2150c4648b2b07e20284467891d16aa00f44fc80c502ee1d341e18893018e1a0452d891d0bf63e0c069806d17ea13046c589e10a22220a0bbc3c31e6624742c184c102ed05ee2b18a44818b0cec52e83f106b6247406288c911a6068c59587a7051e1d3a038c33b14ba0fc41ad891d144601c417d83b10e5a23240d18b2b105e34f2085c17b0762042c511417b82f609ec19d8a5d07e20d6c48e872d034723240508b2b0cd21bd2085c33b064e042a0bdc33b064e01c4062810b87560f044fc810b018f1d0c063410b80ce043c0fb8bf51ead031619d8a5d06b62cba038c33b14ba0d6c5dd8a22802701c452b81a314b6004c52a85e9029603140858a5e8297295452b8a5b0556119416840c5867629743be8a610e72288c9a080c506662d82009c07114ae0cec52e81a314b6004c340814b0d721abc52f8a59000a05ec53040138296114419d8a5d002627841b88617067629740e781f713f235fc5938f4f14be02f446483c10edd004e32c8012834701c452b81a314aa19442288d5514b2149424f845705a60cec52e872d119e224c5cf82b683471e1c52f82d3067629740388a57123a17a439688c91656042c0d1874f165e1a7c34e86f501421e0453087432681068e3c38a5f00e2295c2f4810b0762068a085c33b14ba0b4c39688c916562d8c2fd891d14b214f475c8b19223e18a2038c09d067629745558a45021601c41208567138e0dfc92940c785a60cec52e8a550e5a23245b18b2b2246031a120c0710f0e297c16986450a4a0cec0858fc714aa29743c0872d14c223245b18b2b2246031c3748ce91dee090434084330e41090619d8a5d05a61cb44648b2b192e068e3a18a22818f0cec52e8a55123a2964063853d16321ddc4a0407182163f1c52a809d0676297452d81a10482168403889e106e21cb417088c711a62c1c3d382bf04c21ce451193411826109436181a30c7212542f343878e86257215fc33b14ba0dc47e38a550e5a233c599820104524cac19281db13f1098619d8a5d14b60dc439688c7160e) (q (ReplayFast.packedGroup 6 0x2cac41787a71632412c64b915d08421d040a584d30b12069c00d83250fbe20340da86e104c6187c1d0845f0f7102961d883eb112e1e541708a63083e46142034089800e00bc09a80a507620222052c007005e01541be807b05f61dfc5828e9b0712007409a803f24ca24b44f48a67076202d49b6925d1a1629c42108bff165602940d38c9722ba1b8426987de816b001c0178135076224b43bf803f00f62c14526845b10462f04595882f107a23ac64b915d11ce10846358e5309a6056c01b40898efe001c02a837d160a01ec1c4801d005e04d401f808900f301e427d4089800e00bc02a837d00f60bec74d801d026a1dfc01f936d24ba2b1444b407980f226ec4f1907b1aca216a03cc795158a27244ad883c80ab007409a87490efe001c00882bf08d9013e4eb89fb07d61e52008c1350e921dfc0088efe803b04d43bf803f11523f1c008896f0039005e3c4802b065e005c96284e300d64c2c01a90d7251218f40f1872f0fd100d696284e303ee11ac1be823b135244240b682c1006a09b40e685e7044a307a00bc007005e1dfc01f8135038a2b0c4eb89f50c16280402082e107d6107c41e883917122c1c5d98c1304021b0c6148d12802b072414a40078f1201e402a85fb000e00543a18131002e1dfc09a8785002202249658243009d005e3a1813100f2015400b807b014b1dfc09a921d007d01e602a8743000e29bc3c48a710d06311c2fd801700f61dfc09a8785002200fc59f8eff07e22c1c88c858f13c901563958175026a005c03d83f100aa23ac474881b165601e405280b505e61ffc1a78af30b12190a05ac7430f1209da052c01700f60fc402a88eb00f21d0c09387890262029203cc743002e01ec1f8805511d22cac55688eb177a005400380791b3e27ec5a6901a80f3005c03d83f100aa23a43a18b2b155a01e44758bbd000e00543c480a52056326c1bb40a5977a2f0400b807b07e2005400387430eba47044549269181a406203cc7430e561e242864055800e1d0c3c490f4808b29943ae89cc802b1e2402280070e8600547fd801700f61dfc09a803f23a2049c1734045802a001c3c280450efe1e2401584810022013a00ac0150032113402a875d23ee332c32a80a480ab00542268007123e14ec47d90fb028e3464799872f1ef90056003801700aa43ec00a9327266a4b8c080808d033e11ec2ab401580aa43ec0038017002a02d46d989270201005602a807903da40dc13590fb002a001c00b91f704620ea41528613014b193c07a407989c60154003801721f6019c48f8db3124e434c080405580aa42fc29c85a300aa42fc989806d21c6015485f85390b12001c3a1801700f61e1402280110efe1e248bb8249007e09dc1bb4055800e156c2ae85070c1e11ea00ac007002a02dc05c8b2726f5005609e8745104200540cd855a800f005c0b4800700aa1a0403c80a51f8e18f4437861308a6113446e811f02ca0ea409f927f0dfe4c8429c413f80f205a400380550d02029431e861311ba005c7e3886f089a047c0b283a90e8a050c09f4165a5c2103c918413f904202dc3e7411f92c618d444e822c814b01543a180a480f31d0c02a8079014b049c09a407980aa1a04003863d10de184c229855905420f440b2853880ab1d14009801700f61dfc01f87430f1204c4003816900f23f1c31e89a9071a03d402a8635094a08044758bc11362242c4eb40798e8a1d0c3c481310efe00fc09a800702d2005c03d82bf023e19243108079014a04fc1ae89d680f31d0c0b480070efe04d43c4803f0e8a004c0988078827f0d4c052c48500260bcc09f87631cea34b467e8a4b13be29340528c10827f0bcc47588e9110a206c5958fab0e9a16248338ebd0faa10f44f38bb10a6d047e3a28013002e1dfc01f87430f1204c409a800702d21cc41c68079a32a098402a40078e861e140228079000e01fe3a2801280f31a04093863d1791001e2b5801700f61dfc01f816900fe24cc3c287890e8604c402282931f8623ac47688f1178230643d380791e02162408f813f0556001c31e8d19196608043bf803f07e20ce4070926513760b8415b400780f21d0c3c287890efe00fc00b82931f8623b460c856b008a04c47808589023e0aac0038189a4ce4992003c01700f61dfc01f83970e8605a43c280450f1204c41498fc311d223b460c8f0107e223ac44280791f5615ac2c4811f11e21e9c44d807f12660adc5d790c3000e279a08fc7430f0a1e243bf803f002e3f0c4748b2b008a047c3c4877f002e05a403f87431a3218f411e924704324d5a08fc11f07561d3a08fc0170efe1e24015811f16961d0c810818903363a0429c418982d2005c1d482c70a6a18cc31c903b203d01e63a187850f121dfc01f801705263f0c4748b2b0ad605a403f804526de19243a783ab0312047c5a392471892003c163807883131e140228789002e01ec3bf803f0e8622a4149816900fe4dbc0e3858d0b163f0c4748b2b0e9e226c4758bc102620f0c1678a79125a29349328a6706be38040c48ada859f1e1402287430f121dfc01f801700f60a4c7e188e9165605a403f893311521d3c1e183f1038e162419281b511e21e9c4768c19113604c41cb82b705c2430c48289e71c3e006c4068ad2856f1c447038424852715ac3bf803f0f12005c0b4807f0e8616b42d8829311da) (ReplayFast.packedGroup 6 0x45dc3c08e7c824327fc17291450e7a04bc0b190d0804f27dc1728373137a451465482c7002623440138a070e7e27cc561818f111e2cac64b928d0ac61a040908fdf13e9063e1b989bd004e281c39f89f3046a0c9c3c089ff0be22804946827718f2187c8148c7b15ae237c47184e9055a105c20e825f0f92048c1cd85b30a96063a013c9ff1cea23ac2b18bbd13ea011c5cf8457004e058e5008277000904be1b989bd19520b1c1a6890713ee3fd438c80471932149423f81290b82140428482a30b32161c2f38163025d0b9e7ef8451123e043a172ca0506ce052a073c0f706fe0d1a003c00701cd0b4e0038d22859f001c2e542c7800e2a32160c00712e10afe0038960856f001c27a40af800e02ba155c0071129025e0038096852b001c6a84293800e3e9213ac0070bbd0436003810c80c7001c031426b800e4ae2130c0072251092600391548487001c7f9423b800e42c2119c00717a508c6003905c845b001c43d4221800e413a10cc0071a89078e00390648393001c81a41c7800e3d5a0a4c007029107160038ff08387001c7b041bd800e308a0cfc00717ad06260038392830b001c1ca4175800e27aa0b6c007126105a60038a7a82cb001c1c84159800e0e3a0a8c0071431053e0038a808297001c5434147800e28fa0a1c007149d04fe0038a02827b001c4e84135800e19aa099c00714e504c600386628257001c5344125800e19b208fc0070cc9044e29a843d1d8103d6042823d09be14ea06dc007150e28bc535929b13d9032e32f929481731cb403288c8816f001c7b792b5143102d60038bbd16aa1cb455e40a5800e2a1c53d8a6917a6254204acffb0e5a232444d867913ce29945d289fe8113001c5438a7b1eaa29a203dc007212e29ea03cc401115901be1b989d4809f001c4988a2d14f604e409981a0808b001c3c5403f800e36a201acd6d0cfd00be39e8012805719e44328676803b113430a4017907a23ac0ac842516920c240374011816a356a003c789000e00bc09a877f007e005c00e8035002239b432b91f700f62c1447f851b008a49745d582d52636012c015832b019608840e582511e660612015c017003a00d409a8007005e1dfc01f80111cda23fc582807b23ee146c0228d0b0dda2b0c5958749029e4a32008c017003a00d4003877f0022349c71293250c9601ec58288ff069a0114015847116e61b0c06d4045826a001c56187490efe00fc017891913ee271445186ed0f8e04246014035826a1d243bf8e9d169a470401592ca803b04d43a4877f007e005c00e91c11d3a2d34994856501d6487a00ec0170efe00fc09a8007005e00740088d271c4a4c9403d8b0511fe0d340898034803b005c3bf803f026a001c0178e6d23ee01ec58288ff0a36007401ac0131ca623ac4748bc10dda2b044de401d9cda01ec8fb8657026a1d243bf803f218a35f4229804b0e8204c45e2820104ea032a00bc1350efe00fc003802f009e005c0e2801d1636049488a89ff0e820b84484877f007e1504003802f026a0ec41f5801311a216c472988f10f4e107c1a689a91a2601144fe401d802e013c00e8079006a062203cc75d113100d63ae877f007e001c017813507620fac1708035047618f487880130b6214a472988f10f4e107c1b7890113961b34022c233209900d6003802f026a0ec43bf803f07d617ec03d8e05107a20e45e08b07172a339c72980550089005e027801d002e00d400990f1011208ec4ef80951499005e027801d000e00bc09a877f007e2c6c00b89df13ae01e4376838300f501e609a87490efe001c4ef89d7011205442358078802f001c01781350efe00fc027801d05ca27dc197926d0efe00fc09a8007005e445400b89fe806b15ac003802f026a0ec43bf803f07d6013c00e875d014a00d411d89df149a271431e82e106de292420f80b58d9a101a052c04f0eba15ac003877f003a04d43a48933014a293400b8746814b013c003802f0efe00fc03d82fb0eba24cc09a83b107d6007404a89df002e342c94589e6812b001c017877f007e01ec96282fb009e1d74499813507621cac70288d7107249745248b070c7a304c86b850c8113431422985931a32368c003832f0b7e1d0425d40798c7a2a6c6828747012a30a201ac32f026a1d243bf8007258a138c035930b006a1d1a027c0a5011200740158007005e04d43bf803f07d60ec4027801300f2277c3ca8a4680f30ec41f585b11ca63bb447886930f4e4932027c007005e1dfc09a803f011202941d883eb003a00ac3a48da3017a1d0409386bb15ca4354481804f04760e2403c807a814b00743814089814a007401581350e921dfc01f8007005e1cac1f583b10112277c4f1929324123bec97287410a190226003802f026a0ec43bf803f07d60d34398866700561d24395835706de0b8403d81c3025627244e286931bbe482428685b100ab1d04009401d826a1d243bf803f000e007402a8089069a23dc052889706ae0dbc03d921f21d63d4c0688f3d0542127429f40a5a4ca0dbc4f4408980aa0074003802f026a1d243bf803f011223dc39883eb014a1d9487a87670d8616b438c81bd0aae156c811846922fe14d4799859f03d609b47509226814b04d43bf803f003a022447b8007005e02944f48a6714e22a8425085e9125a49941d883eb00aa23ac47488f1177a))))) (q (q (q (ReplayFast.packedGroup 6 0x5d41b18cf91ab506b6951922f1e41066e04292c51faa099c271403b9afe051c39c821307c21df40d1850d02d216840b681330be2362468c83eb1cee00ec22b8459169e06d43ad87b9235e04fc9ad91ab02690666763864120da18420c0c49b0c821252018c5cf23d60d12009c0ad0302004c1328031032f05040a2ccd505ce14e42358d190aae3c647ae847a82831e1c20685c5183e17242e382e70a7214d468c8acd093a2d3c1128419129207bc1374031802605a413281330f02068c16980310426050c2f882e7028e05045bd4031828604cc2f88c1311d62ef45bd80308283224c4768e7500fd00ee0a381430b6200ec3b540bb828639d401dcbbf16f500c6173814680271e1c76a84ab006218ec14d8681015a12e4045801508720604009808d0c76302c21a846b08f214943c081410e41004e3c38ed5095600c40f681f30c7647340338681015a12e4046818125521bbc6058c45011a124401d8197002602ec0c782cf083209841a240138026051420c4197881e066c5a38333083100c62558681015a1e1c76a863b0972022c00a84390302082c3778c0b1b1601b40a081ad174200c20a0c08d188a18bc0a08405032e0ea20a0c419081e063c0a08ec903320d2a018c4910061082e31d84b90116023473282eb0e421494235820a89731bcc7328ef7001e147c2e6872089571e1c76a868119e1065e0cb834a894b01948ce44398f0e3b543408438879b11ac1e644399b1633c415085591f050d7600786f31a9506063c381810a3e02b43408ed5087217641ae4439811e1bc431d92a30e4213f4175435d8f02052c76a81a30302023c0468589015a05a40b6868102660b4c25284071e6610e42ab835d08ae49fc20c8e77173e1c7c1f98bbd0d2e04fa252c2e71da910e60a18e7511d22cac3ff810d09f204fa0c0c5d9030109963c38ed4830316240568681080e16842d18f331daa0b9c0c08cd50aae11ac13283cd8c760a02132c47b159a0d8429d81f711f50606173814b02860f3408684f9046609940c043cd8d86082c16981808417302c83692a8836f10e46ab410b881a156a056c681095602b408581b70c7633c424891cd03de02147c141b7821602b42558681036e02bc10581f703de3ccc68c823c84172fd40e383cb079a2b9a0dbc10b0d0212ac056813302a22fd40ba835704161e04099815102d2068c11d82d3158d042e0b484ab015a1e1c0a5813f04660b1c08581818f02068a085c15105e61a442fd816d0d020fc430484a310620a240e781b7178233c40998841157e055c0f087eb0f9902b6255815102d21a04230814f02961df42d081a30476389c4758bc11a3214d422980ad189a1ce473792c5047a084c057935b027a02dc03681ef063a0cd45ca81c70496035c0a190690ab6099c60f40ad895611840a581690efa068c0a7823b1c4e23ac40d8151178223c43d388e9108620bc5de85fb094a051c0b6813f058e0bcc4d891e11b1202f439c83e104260eb482d8d5b073a38f418a8181015a097c08587ee896f0a842ac8bca894b1294255ced50f0e11b2252c2e708c235fc0a542b7856e335224fc31f064607d40c4449d953e437466a449b8c82313c95182231d8e184437c84350a2e13ac01d834a892b088c624420d8be225b463f8463041a05ea248c44d0c21122606882ef0a7112167c58c4c88ff1cfc10944318bf2211c2f58ad10cfa10c45cf44778f3a0d7a118c13f04620d8c732817488df1e04232c7330e76410a1e9c1a50e761ccc1e984650682331403143d38e661cec0d2846f011a023c37c846507a611ce27c810c88df1cec39984650eda06943b884731a9611bc007447388de003c77b822b0b9e18fc1a5837b1e3d11be9438062868313ac37c8381068111b60b4814f0d0604aa1a0c47706821582232c781208511860b48685029d06960d2878114010cee0938c96834b1cec19d88c916561c143be8a05034a4a3219dc13f0e5a009c09f834d058e32a41b98c73137a0cec1d0c2551e0d09f62818412834b1cfc561418187d204dc1d0839f083e108413e825f0e4e0c0c0d2818103421602222c5f11c7a1b6a220c5f10db22c02013c781004d10ee3a189f2804f009c39f89f2804f28043be8a050762009c39d89fe804f281409f866f190e009c5f044338baa03fc2394357952a05441ab8174883b1914330441b84521982166cbb9059a3312001c2f700050e6e15692f2834f069c1cd40058d0a00121bed27306f910662b58746882f15ac25e44138ad612e2009d057002505060a08012881f170c009440d8b7e004a205c5970025101e2c9801287df12dc00943e18e6e004a001c0030f950cb6575832c803300644b143d19d12217a1e4d28f11550e6e2d98488872b0d9c6e94393a4fa052a1c8d16102550e3e41b81a2871b1ef430443898ca64a821c3c41902950df6951849086d7008c3e9435d983e15121adc64508dd0d4e326849a869f0d3c616433d86f24b2219dc64d081509561bf8254865f1de409542f98b522d6a13ac78104e904b60968132855b43440d141639eda05a2094c0470252058a151c6f31cc9058e111804702c5095607b8e3a825f011c326812e81cf3d3422280e6831f161c00941638c9a38ec09791ef1a1104be11187a304aa3934639402786e626f465482c7004e048666a8c1f043e039a013c121004e) (ReplayFast.packedGroup 6 0x1ce40868d191b12139c29a80c9019e183422981c309c60734133811b082206bc56541178b4201a429a843d0e720f8439a811711d60b0c1568922822f22145aa8ff70e5a158c94140f981f20b5a027c77d0f0e013c2d080690a6a347421e8735038a0e3c39c8117160a0f840cc8150822f168408b8539009e02f418d41178e6a01a408b813f02a20bcc0a1814f034608ec02782c70b4205a42868e27178a23ac5e091e101c634740b48e2711d214ac44d88eb02da04ac14a911915be1f2415981bf0aa2153c46d883e822f01a4163830b1b11013e3c38069058e045c0a8823b034604fc39a82f3029e05b40b480130a1a389c5e288eb11d223c440d889b0f4e38dc39c83e10426334c1d691af03a238fc71e804f0272256441f41178e6a168429c80bd00d20b1c39c88ff063e05cc2d08739160a01a41298535087a14e405e82c704ae114c5a9894521ea16b40198527022e156a12bc8ff058e071412b81e284a71cd412942f9a3124cfa129d04900d20b1c1f08b5304a505ce3c3817300d2168417c81510476068c09e814f027e0d640a1873500d2347429a843d058e1ce418b918b03c50d6609f82f3027a38045e088eb1c4e1cd40b442f982e6168417c8d89017a1cd418d431f85ae281a18dc0691a3a14d421e82c71246071439c88ff160a078c4a983179f86143c87a42f98e6a0f8481f88c7160e094c84341738f0e01a417c823b034604346c483170e6a04fc09e8151155205ca18bc069027e0eb439c8212833304ac0a781690026143414a922d1b0215dc0cc42f98e6a1684086853500d2362405e82c70e7223fc58282ef1f1e3c642f385ad207e231c583817302ce0b5e12b8a3082e743d47e180330b5a05ca12bc3ad101d07be4e28e5313a901a63ad873500d1077e4ca860680d31df4034419b8c0217fc0ef87ed109a33dc2bd85310a5e1af2034c8c51b12034c0cd82d705f201b42d0832503d61ce4034846b1e1e003c11280d584ce0732034c78700d207bc0cd8d7f0b4214d421e892308fa2c1406a90f484a7095c12942d783de01a4185419b8b42066a125c7270afd066e39a877d05ae1ce41258f5303de01a43c38d8901a611ac29a81b3087a1d5c17785e70b5a307c0cd83131245066e8d58d1926b6066c042822902690c4e0f18b5312d10bbe26d930a85af092c7a9810c8587213c2d88e5312d242d47338a2a8497092c1d742578b623f0a129ca4b141a29341f88e26849707bc0348e6f1b121e1c29a843d0496248c39c8fe5086a00b426d8f8f1e6e16b485e871b2061092e29a8d8901a61e1c68c84e30d6e3ac422981f7038e0c74985824b1f1e066c16b421f91922d8c6ee41ef8e6a1684737821f027a1e1c0f783d507ae024410f813d0f0e07bc0b4804b090a04ac1e78213189a053c6c483d9062e0e2c3be81a3049a0fac88c817483df07bc14a812b0efa068c286814f002605a439c821307d6304c88c88eb04a605d20f7c77d034614340a7801302d246ac6bf8175028e2ebc45988af17122c1c2af81cf06261adc7588739026a084c1f081ef1cce050a129c88517f2433a10fc735043e1df40d1421f82d2087c0a883f10f0e053c71388eb110a168400981690256089e29a843d1281087e3be81a30e6a05a43c3814f02a201a41f88e2711d62f04462813d043e089c0a18e010e7202ba113c1510e7202bc5fe855a843f23146bf83f102d2053c71388eb021a0bbc6c48c1f1a32066c0428201044e02d2043c373138501a646282c30b420c6c18f806900d60d341ac80872222024402582c30f0e3944271804b0262095c129821f1ce10b0e2d0831f010e0d641a68f53063a0b0c888431f810e0d641a68c4d1ea60c7c18e80d300da07c488842c383ce0e2a12bc04b0262095a043c359010e0b0c0ba836f027a43ac0688f53054231342d292ce85870d341ac80870872169416180d301210b0e968831e810f1df404341838436060a043c3fd02860d6404380d1027a012c1b781750872169439c82c288730f5447a42c386b2021c068813d06de05d4069834d05860c7447a81e706430e2c03642c386b2021c068813d06de05d41a68c4d07b20b0c29a424d843609344c642c388960e2c48d821b049b0d1c126819d05861042043c34d06420c7c150808687fb15041d7c8c502190d6646280b686670b4c38e813285d725945568a8a811b02344a740b38cde004c0b68677016619e2137d22f2141097678882610c0900ae1098169002619e412e867702da00ac257804f075e35cc15541cb81a635343208c1508a611340368085043a072a127c67b0cf21b742594211849a093c32f804a823b0ff43718211023909963ce8cdf0ce5082e36a835883e7307c7e740e581ca038c15540c182da135c15580c1066d066617988450f8a1f0c6cc88b111d2220444f870d17522ac43008c0f0cf2214459881d5104d06068128ff882071bec93940ad8d320d4204ec4071a39023e53c809d145100ee39f8a2e80271a040b480ad002611b4230814f02961a24343877d034616840a7873907c2084c01d81ef028616c40cc808d011e06040ba8d891a3240bc6c3813f091202140818c6e833307bc6bf819902ea1df40d185a1029e14d46c48d1920da361c09f808504522e8c0cd870083df1df40d185a1029e00cc6c4846b001e346405e822b033604fc1d682f5035a)) (q (ReplayFast.packedGroup 6 0x2c1c5b38b250d86399450d413b8c8e14948b19343040e066202ec011001601745358ee3002229ac09389e304d202ae3a18a2480bb002c02e8011151627bc39688c901532cac5b18b6906e90176005805d1dc602a2030c30900c102a6008805d00160e4c947874301b50176005805d0d3a1a7c39688c9118e234c5aa8b6316562da44218065160e1e9c647802106d20d4419b88150fc61f5c1e08289061211541f183f30bf213942da8b6709e602a44ec82af0356041c6dd8185027600c42c0852913bd02a60ed8bb5061a091c393858080bb0044005893513da401c39680db11920e5c5b18b6910860174055804e80bb017426884d3098e180c60087230bde17b470c857f0fb602a433940ab80221a34211404f80221cb44638b070612234c3d388c910862da45b18935009e07041df8e85176a0c3430180ab02a6055c39382f7049610842be842d07e616d447941c180220c2449a86a3066e01863db93651049013e0088935009e01820afc6451c15013e0af81610629002e0058011140a1cb44648b2b0416325c03f89f28017013c11a800b13f600448c489f1140e2424502861b0e5a23244638b2b160e2ad489182f9164a1d9400d85ad0fea156c06b8ed9066a0aec0e08214840f216478286f2809f004450389fb121228144eb872d1192233c5958c19040e1a4c3c7804f0e9e0584127420780221cb44648b2b140a081c10582dd0e9d082e02a8126840f004450089fb0e5a231c58388c916562d8c0058a071212281430d82f92312081c891830900662d240508f2303e627d415487a909ae17ac74883368017004450389fb140a002c349878f0e5a2324595874f02c2082c16ec07f1585082e00888c7160e233c60c88c916562424502858b22464d9c18483510415093e89188751875013e3c786930e5a2324595874f02c2231c58384a90b16013c0ddc33726ce0c2426b404f8e5a233c5998c1911922d8c14582dd0c0e1c54122848b18e9002e0088a01140e27ec4848a050e5a23244638b631656226c891804f046a3abc4ff8d15024e14f475c8b19223e058419b836b07ba002c0dd81b90f8a093c2b9867a809f004439688cf1666232459588c7140e27ec502804f17c61d3c561807f002205845028ac313ae448c5838a011212162c00d8351066e1fd419389f50ac627dc019846b001e0aa441281fc864f1eac58383270c36120424b89f71ca60fcc20a8cc10ace007a027c011140a27ec39688c7024e1a2c02a8b071402281c30d8309009e27d42b189f7006611ac00782a90e861ea41f589f2809f281c24b8743009d0d1e14a831b0f890d0e1e381dd1ba9082e2fc820b10fa36b218fc36502790c6e17a847e862f0f1c0ee8998862700440a881a3029605b411d88488547088c1518e651f6e1b0c620430b88aa2832094c37f02510b5e0088a6b059b049c55642c98dba12bc5b7910b0ced0b0e2fb879d0f7d08be166822f17710ace0098e4102d10ab666884dd108909be0ee83bd17b1095e446813284a70de47df41d98dd23c52011c5eb0d1a07643004021804a00840118c01121108e611d8764844b0bd41d689a3103107fe52391751ce903ce1a681bf195238ec07982a283cb12c4155412186ca0d8c09e812102e907460df8121195107162068556838706ac2cd41ad884a1654210412386c6076c46488cf09062ccc10b932a81071cb44648b6916c6135c0ae81231302020c71f419988e249c460f8aaa829308d409a407980f21b92058c2f5076a02c209bc6410d65031617b80c4824b04dc8c0411b88be12b43dd411787ce368207cce3d107d020e1df808281ef06941a682c706c606f45e640e78d2a2e5a034c7b10dba19da033c647043a18da008c77d0f0e0042027c9f70b62059a008c04f0b42045c6c4846b0a6a004454f8f11086a003c064822502360b24033827103da0732033c04f022e004407b85a10a6a2a7c21a846b1e22003c6c480c9044a0d1c1a6811b0806335407380bd00d2019c0a481e50331019e56681252461004608b8d89017a168429a804f08d60c9c0348f1900ce35fc68c82ef0bce1cd42d68c1f0b8a0aa439c81ad08f62d3c0da80f90266068c0a7813f027a084c009816900223dac1b283ad04721e9409140f9837e070c07c8a06838706fc78b41ad845606b40c28347068615541374067822e3624027846b1e3201a42d08535017a1ce40e18f0f088e003c12685ad038a02f40cc81bf03ca33ec07e806703fe0742126c48f0aad07fe238934303fe2e8a0f2c8590ab616b40e8c72d1612420a0e1c069009e045c6c4846b1e321ce42d08535017a0bbc2f385ad038607160d1813f027a084c1b282f5075a0fac594830e838701a421e8199037e1cd418941bf86e644fa0b9c1cf17d904be1bf812e822f1684027811700d2362429a84470e7205cc1098149034604fc0a182f5075a0fac0df80cf0192011c1bf809103ca09320dfc13f017a04f41b2830f102e2c1c72983e082e71cd408b85a10a6a36246bf80690e7202f421e819907c20b0c475888516aa3d3c0b94199940e0ab407c417393f627fc8c98940822f01a408b813f0346013c2d0873904260bd41d683eb02e6043468c8d8909ce14d406480cf0386183427181cd04b209b41ce83e119ca0b0a0b9c21307d601a409f82f502860f8423387350529045e08b804f0b42) (q (ReplayFast.packedGroup 6 0x2cac3ff8aad09a6231c4698b070f4e396c63593690bf2135c42e87e10d42016c2cd8567035501c6008801f14d64144536800314c627ec490854100e245d47fd8a65024e0b5c47088d911c6227c58387a70cee4da463e8fa909e217dc3df84b10aee03143e2407195ee004400f8a6b13f6019405540538e5a2d9c5f188c90ade43ca010c011216e395c029401f8006007c0d2802100e21cb446480950e7e01ca04ac0110006007c0d2802100e21cb44678893012a171c2ab845725762dfa04ac0110e5a17a40178a510a520172039cb6300ca221c04a8a2a80e31e0400f4021802229d43c08070803f0044001801f046a00840398eff0e5a23245b1888700e202540418a84812b17a439688c91656151c5b186930f1e07ec5a2874f223e07540b084770b0501ce0088021003e000c039872d11922d8c5958887012a281c032836d05d50256382823501071cb44638b07119e224c15c88c91c3617a45b18b2b009e234c3d380831c9e0fd4050851d0359020e2f4875505720c6403e83c5102a44cc597407380422bdc00189fd07822cac0328b19144e1d0c537404f8d3e1d3c1458600806f1cb44638b07119e224c46480370776207201bcb2b077217a43aa8e1b0f661c3c72f40218022000c53a85e91516281400f82350e5a233c4638893160e0ae4010872d118e2c1c467889311920154008866f0bd21d5415c882f16d22814184807d101a1d0c0294021802229d4545872d118e2c1c4678893119224d48358a7d05da2d9c3b284570b5a06343c688470042155c52840218eaa17dc3f9889b1cea08340c5401f803e00dc027802080e33f5c538404f8e5a232403280a90e86276a01bc021006e10ea01dc72d118e2c1c2ed8337078a207201bc01f140e000c8b289fd0e5a233c44988c7160e1d5415c89d711922d8c69d88d30f4e306448480210cde0e5c561910d07d63ea405088028043007c0018021024e3fec3968ba5119224143ea89e68043049c0018a0713fa27fc4eb8f0b0e5a3f8c5b380951192231c104820516c62cac44d8b071d8223343a78adb0eca0e64413401f8022000c53a85e91516401c4f68a05126a1cb41c988c9119e231c5b18b6911262c1c57f82b90eaa007c0108a8311162dfc5b08b7916762d9c215818d0692020a010c0110cde29d44f6900715fe13445028705032a004449a803719c61a8a00fc01114ea2d8c57f84d10bd22a2c3aa82b9126a41ac1768a7d16ce1d946b791530d0606340c5804f0f7d000e001873b003e000c0d2872d00e6232200fc003034a007c7eb801f0e5a23245b18b6900421c1400181a500e2119439d803a815b004480e407585ea2c5201dc011119220bc5b48b63005e4a3c53e8601181e073c0ea805d0e4e14a4297879d14a2171c58e80770aae2904073835f0076004423a802f0f720ed442b83a313a6096403a914f0c5a073202ec01100b901c600881a513da304497c401f803e000c0d2872d119201943c0873f1455017646391370075007e00f8002806f0ed45c6401f80221e0454140038022002c01b800315163f5c5364003803e000c02e800b0e5a23240328070803f017400f803680e72cac16b407180fe289202ec03700061cb44648b631136231c5838055002229ac3828a7d07920c444288ba91c4e0ad427884c3031a21ca029c011145e42dc1124003806e002c39684a91192231c5958b070006323c70b801700a624840dd4053806e000c00fcfd70015005e34c858b17c5000e008801f0e5a231c55a8b0700162904001856314a2005c1f88b2519c20d5200bc01114a2286c12a90fc8007004400f8a4114d600dc382872d118e2c1c4678b33183223245b48b6316aa12a4005861b13da401c4a5810705c20e549b3830900e24cac00b85f70d2a0fc43f98003042d007e01b800b003e19340298fd726b2414449080370016291c39685b11192231c5958b07191e385c3a78437015a01ca029c011003e193439688c7160e014c9ac8a5080a7004473a8e530d8616ac8d2401f806e002c39684a91192231c4698b2b160e1e9c00f8c8f1c2e3f5c861805320a205fc2c5936723e5007e00880370e5a231c58388cf166623245b484a90902002c30d893514d627b4803936705c20c242fb824509ae17e43d687f3003e2f7c3ac815d0e4e0bcc0914037802200dc545805d0016054e39688c900ca01fc51840db8302042a01bc05d006e01fc5618055024e2f843a7405f880e179c0c8818f00aa14146228534806f002c02e80db046a01fc0088935145e42dc17a83ad0b22304c4b48b49030e44d47d484210562214c40882e300b6017c71b8d2b006d036e02e800b01b6082c77140db8022002c03f80da80bb002c02e815314da299c0cc813b040e28dc16b8b2b0ad20e0c4e48255142106665338a470b621cb446488c716562c1c16b8eaf2155054e008805d0016054c542827517c20baa0a9c72d02a6017400588c9118e2d545958065033228ac1e08743209506665958199059a081e3238e8d0dd233a492c8c211f32307c4a6419996d22cac5b180210331070622a8a0a83332c1c55681271d5e06642d8830a83331d0c4a2415380ba1cb40088a83118e066452880110c8e054a0ccc01110d22c1c29485b11cea394c36183e3234a088c551834b08ae4bc20a9c13b1482054c2d680f121f9054e008872d118e) (ReplayFast.packedGroup 6 0x2cbc464858916d2051403a40a5800e008423580a513fa462439688c7160e395c0fe40a5800e11ac052892502fe3bc45ab8288814b001c235806900b617ec38280ab014a1cb446488c716aa2cac5b48b07191e0f043ff8aad26d209042c4858b0d2e115429c888313b202f40eb83148157001c23580cf00d202ac0a0810b0245055e3408be2800f016c034800702ba281c1e080cf0e5a2cbc464858916d2036c03ac539017a0b42003c021000e1cb4467889313fa1d0c8bb89ff127a2d9a003c0cf00b601a4003892502fe0f043968b2f16aa162414480db1de1001e03a80cf0042016c034816b122e01cc05288cf118e224c58381570e8608840ca876507c6001a0b5c72d118e2c1c4648b6916562d543a183c10ffe4da412085890d2e0a2406d904482af33542ec80da80eb033c02d806900ea048c055810b8ad2061a03ac10b00d201d40a0c1410ad224545ab81c082830f0448089bf238e190a03ac07501b5042e03480ab83b601d62cf85a30711008602d8705004201d40a5816d027e068c099821305ea01941db8823107623a460983eb10621b8c20f8e53050a176c0a1881105c611ac124407580ea05740a08a0680eb00840bc805b0156042c0cc818b02fe07fc17a872d1192231c5b4882f19a22c1c40c807504ea0fe46db81b9027223ca085c0ab00b601a42fd8705021624240b589fc821702e4055c02100e227cc48880cf04f21cb45aa846b160a0a22010c05b00d200840a5816d027e068c10982f500ca0edc41d88e901560fac4b4830918261f9c4188fb3083e0a1416980bd039e055c16a8853066e1a947c182a70b1609645db402180b6042c0ae818b02fe01c439688c9118e2da44178b0707f236dc010830912d5042e0858589213507562d18ae28217033c0858f0703aa02b212ec5630245075605c82788217016c03485fb0e0a042c4848a07031627f44f9816b87d61cb45dd88c9118e234c050858b16562c1c3d3816b192d042e085815d028302e4518410b80b6042c0cc817f00e207fc17a872d1192231c4178b0704d204946db83f912d215e409c82ad0bed042e0678ac300b601a429c80bd01b623fc582830f1ac6205c40f8b07105a25142b8856d205a1ca45138911071a282206dc53508a6346429c81450b8a050456684130d4a1bac33f8f63169d033e173806880b7036c02d8069019e04347e38068819f362c20381110a7233c499680cf05e1036e02d80690c76036c20683cd1d1a042c6c5840719b6063c02a92cc81971494065416b851e395c44141538126276a02dc05b034601fc0a5813f02da101c10982f507d633ac3f3405b80b605740a98a0680b701fc03482e70bf61c140b5872d1e0e02b40ea866f00b508b62b180e680b723240328a2700b628820f2c10d03b704440ee932c82d7101c0348539081a02f40a288ff160a076c0b581dd03ca27f44eb90a313e107961068ac311fe203a0eec653189d05ae087816b1e35076e2038d19081a25e429c41d59192233c0328893144e287c510910f17b628a207cc3a7066e162c3a640a789aa237467a40a585ba08b2034c781008a000c0a58233034604fc095816d0e0a076c10980a50c3601a40a8823b06260bcc30484a3051220c44428bc103aa029c3a1801302d20a542ff87d50f8220ec21780f880d3000c0b6814b025604fc0d182330e0a076c10981dd000605b40a5812b027e068c119870503b6084c052825d02863abc0098169052a2ab44cc87d511be238446c81d5107623a440d889f10663ea4151813d1e9601fc2d885291ca639d415e86dd03ca01a212ec03304ba11ac1308031001e36fc0c240a5800602940d143178e86084a052c16d029604ac09f82330e0a076c10987430149011e292865f008e032c28c8c5f17e502960018133029608cc09f812b02da004c0b482d3014a0c5c4cc87d515b202240ea883b111e23a4222834883bb05d44d087430025076e17a806507d620ec47487671c561d944188fa910a60ac40ed81dd0b090d561d48d470a710d264138c7c864f221474886010bfe0d7c0ea843f0f3a03143e4401180221062172c01105c90c460089200861b004437e40a580220292044c01101110c2e00883868583004416042bf80220afa176c01105d90bde0088f3c85d7004444542dd80224692149c01105250b5e00892fa85a300441cd42cd8022329a157c01121cd0aa6008928e851700446924275802249e2134c0112501093e008927a849700448a842478022473a121c0111e7d08b60088242844b00448894221802241aa10cc0110459085e00883c8842b0044110420d80220862105c01121b10826008900a83ff004485b41fb8022414a0ddc011210106b60088c508333004449a4045802201120cac01114f906460088a1a829700440a5418b802228120c3c01113a506060088a8282ff004453a415d80222a2a091c0111481039e0088a50815700441ed40a980220f7a04ac01114d501ce00889ec80e30044517401f98fa3dac4748de31d89001634f84ca8007004400f8a6b0e5a27ec464800300ca1cfc51240038022007c53589fb0006298c0388a670e5a23240328a2514da001416840718f020044001801f13f629ac536807100e645d409382d71df623645128b0703fe01fa039caf7002219bc00f8071148e29ac53687050006298c4fd872d00b7)))) (q (q (ReplayFast.packedGroup 6 0x5e0018007029e04fc0a5812b155e237c96d81750d2600f40d1802f02da009c39f8077056e1cec1a1826b028e04f414a80c3064d002e00180270c822ddc361800b0426006402d400b800604fc252814a8007009c003800300160b1c65481bf025e0e82005c0030e5a233c46388d318322c1c3d3800b13ae005c3a18003034a281c0038a010316059c8868ac30ec23f2a00bc007000628040d2818b04ee34445d7400b800e000c0d28a070e5a231c58380270016005c4fb804323120be43b280551a21010e00181a5140e009c95186c31cea01fc8864017804e000c00381a5001619045008a070e5a231c583936711a61e9c0c589090a82010c8c4876501423c245a487670d8649cc1be8c211f3205e400b87be8087000c0d28a07004e4a8c02e86c32219000e001804301821cfc0ae4003808602e40c882f306ce001c0c08003004e1cb446987a7118e2ad4464882f16d217ec30d8071061a06b41d68e0510321fbc1ce40c1804e010c05c819106ce001c0c080030e5a231c55a8b070ebe0fc44d887651c4e080436181951f9a1d0c0dd40b986ce010c00180271f8e048c1168027007a057405ac381068233547908185006600c2047c201265a3ebc91088bf1e6501769518ec70b4e3c82021c367007a010c57b8007165601945568ead00ba1cfc3a1907680bb28c439d8a28808700f41b3800701722a1201ec0070ebe0112013c0cd004e023c02e815105e604cc003814f02da052c163802f016a050c29480df0256033c46f88e110362f0442a8bbd0f9230645fd834f07da38a42f985f5039e038c0a3845d0aca010c01e85f701ca1fac3c9898503c2187476b4043828e073c0958133029e052c34086990d36185c07880c1087a1fb497e85130f5e010c24640e39c520bcc1f6816d0296114430a86170cb21a040ba8e490f261b3c2fb40cf80ba0334013808f0296001c0a7813302a20bcc01780b5028614a406f812b046605b41638e17155a1ffc64786810d320d7c19b87eb01de051c22e80cf0be617d433980e301e22f6440b8ab510d21e442d7855281e3073c0f081490c25033e3e48d17107a033a077c05d019a00bc0a58027000e1ffc047814f0266054417981430a52037c64d812a81bf17a46fe8aae816b0334013808f00ba05441798133000e053c0a5823302da0b1c01780df072e1d0c230816905822ab42f886c511be1f2463d8bbd016a14c416f8c7f1bc6099440440df819a009c047805d02a2052c10980651046178c5c9408f81920334017805d011e050c2948133004e001c0b4831b0e7e08542f88dfc81931cec06640bf8b16163419b87b9019102ce2f48dfd10b5023e02e80cd004e023c1b1836502ea0adc09e408f80ba04cc003814f029608cc0668027005e1cfc2e3821319aa04f439d846102d20b0410a826b0be21b1412f88e1017e030c44f80b280bb03340138367000600bc39f80df011e01c40738f4f075a0bd429488c900ba21145b486ab1ba2073c30b845104b9037e0668027000e023c0bf8f4f119e224c2e3855708ae1cec157408f81be033401383670e7e001c7a788c916563ab439d808e81bf0334013836701731cfc05c40cf90fe12d40ad8350819b001c02240cb8b8e11ac2a240c9900a432a05cc007017228aa062c3fb1cbd02f617785e6815b064c08040178952005c45c40ab8ace039a053c5690245029634d870d050e1d3a023c5bb07f61d9a003c007058e011c30d82e5014a04fc118836306ca1b0c37486ef0de605d40de813d0026068c7db84051df6084a052c007058e03cc023c781000e02ac09f831f0156068c09f814b000e0d8c1198175008e029c052840703b5029e32986a50922077499d8612808f02ac09f800706c605d40538143034605b40a582c70256011c0a380ad02d20ccc3ea888e815b02ac09980a7028604fc09581a3062e17a41f582f508ce0152055c007037e001c65480ab014e27dc1638ff5008f032c32f85190b46011a055c367000d029e00382c7014e048409f40a7800e0744163408b84364bda003c781000d017601780e7032a05fc29485f100b901a62348448809b00342bd40218de63e1200ccb771d8e0dfc2d38c72802b07fc72980e6800f006403480071f8e0054045804d02b204340108d8b0c761bcc08281b1021e01b493f84fd0bc24cb2045c069000e3f1c6c580150712168c0f2401980d2001c00a801900b73f1c08640198c763f1c088849119e2006407784b9019206bc7d840219f8e18ec026811104e2124493f80de802b01a4003805b0c7617946c58fc71d1a008404585c908d607cc2ad804b02ca06740c98f0503d2029c055801503da3ccc7c1806d002205c41aa40ab8c7633c40ea8f1a804318ec74685e50de6003c91887a11b7e029c00880210156043c35a931d1f0502ae31d82cb248636fc678872103f20a842f08354804318ec2f2800f24861bcc088859d01e1001e02d8021000e052c09f81a304661d0c052c13302da052c0b4801305a617c455688e111b2227c583921b019a19dc1848c7d1cae0ad4258856f0bee03143cf40758be223244638b2b11362c1c3a686770ade31f2003c05b000e033c0568f07209204b408681070e5a0f0446488c711a62cac5b48b070f4e323c3ff8aad04820c249b485db0b161f840e18336800f01a400385c9014a057450383c10e5a) (q (ReplayFast.packedGroup 6 0x44e2021c003076224e438285fb09de27bc0498bbb1192233c469858b0b1a2cac59988930f4e325c27c82e713aa290c020808d0086220c1a88445088217e2021c2db051a091201dc0090076010c5138a1300060b9c51c85630ad2272c43089e501d21cb2021c03b160a011c004805700b2000c2fd8b6b0e5a010c467890d120a2ccc59040578076282402b910f1615015e001803b14122444582804700121a945b58fdf02a6276c50f88c7214612640be8b070e4a1c9c17e82ff065a1b8c18488128077011c004803b144e000c27782e713ca39a45dd8a490b1211ac06d403b8006015c023800909de00ec02cc72d07d6232446388d300b62cac58387a7192e2cd46db8e57018a0fe414784d323e900ee0238911221e28a40a989db119e01d444986910d1e3f7401d4057801219bc38280470bf61cb446488c716562c1c6db830926d21004452808f0106325c02b80590d41023e00186a51fbe287c27c9102811b0fa475d40478006002404e84071cde011c086408387d6010a03dce6f0215009e00192c521ae01ec013813480f7114c03586ad012201960018eb10c2e07d409a40278006114468e8027164d011e2068019080e346429c8557011a11ea013c3290b12055a004c009004e01c40ae872d118e2c1c609801500aa0882013c02714da1cb44648b6314622eec4638ab50b120024023405d860617f2023c00314ee17a4529856713aa03ac06893030a6e05cc84a4027804e298c51289211fd6010e5b0872d1776232446388d300b62cac58387a7192e395c147803789a6220a013c009004e249451390db14921cb45dd88c9118e016c5958b070772325c729869d0de9009e39688c7160e17a44678893057223245b18b2b009e221c46987a7004e00dc02180470632016e1f580a080870ec41f58fa910d9009e001872d118e2c1c2f488cf112623245b18b2b009e221c0048a2118d60c641e28b2f0b1239bc839400b864a000a004c00b001205fc038815d012a01cc01381910412441a013c07300e2005c00c8003030e11ac0bf85e902ba0664962872d1192233c4638893160e0ae43aa80c50bee009c0d98969182616b436182210aae156c64984570c4608143ce884506060c1c21480fd014e0244290826d244d009e4638b07119e224c0ae817f05d62dfc6dc87628013002c39688c7156a010c981804300161cb44648b63110e231c55a8b07119e224c4178b2b0a822c144a2802700b60024509912d076215c46384027800615042038e6f0a6a10f402e8055004d017651389db144a28244e082b90932037443640438006002c39688c916c6221c59592c508d6005c00c804314ee28c453689ef13aa00f42f48d3b150a2eec64b833b0b1216342c586810dd614e429a835f087a2bfc0e9879d108a0c0c3cc8429010a15a45218091089e3c3c13684130cfd010e00c800b0e5a23245b1888711a61e9c4638b071656016c1d880431775016e4648b63110e231c58388cf1126289c4ed8a251c360ae469d803a8033101c29c80190a69002e005817f02ba02542f480710332150439688c9119e231c4498b07156a0fe43aa805b03220bec49f8c0707fe211410782c280b7000c04a872d119e224c2f488c7160e1d5403883f911a61e9c9628051046a433c1d581ff01523ea45b0841f04f60a7a028c00303e2079c7998320807b1e3c34985890225002606280371b6e284485982fb07ee301c0048cd101b1002e005803d000e08d439688c9118e2d8c595882f110e014453b8a6d0bd2013c1d88b350b1216342c58535087a180c1b583010ea606e42ba83a280a3234c3d388c7160e232459583b1166a010e64b83eb083e10842c6858b051e0d443cd400b846a002a01ec2350016101c29a843d0e5a232446388d316c62c1c3d3803d00aa255201ec541076225a47d48c1307d6107c27b82b10f7d009e0938ffb0c5617fc8068ab08033103423581c52066063c02a8c4507de06da00bc003045e43aa005c311144e24445188a250e0a020a003c3050007001c013861b0006052c09f8233029e005c1a682c706c60d940ba813d04aa050c00c80f718e6068c1f1800b02561a4c557920911b216c4583803d0ec900660018213000e009c001813f002e010c017836302ea0b1c1b2813d04aa052c0a78fb902562abc00c88d88087000c09f814b00ca23a400b836302ea0b1c0138365027a09540a1800703460fac6098e53007b0154286401d8e76118200bc003007a068c39f8027003a000c109813f0296019441d8007029e005c0a883e5197605d432088231f8e010c0a18137172a314c047813c808700740138fc7000600f40d181030c82005c58e803300a23a340078165009607a4782401d800600f40d1847f000600f40d1802f0296001c0a7812b0d26005c0a88fc1027204fc55788df1036238c3d3882b016208cc08b88d9105a04941f2826f178222141798e2125b6009c30d83d10fc61fc40d583a502120cc200bc003007a068c39f8003029608cc1098007029e04fc032883b022e22c400b8027007a068c017816d1f8e051c02180c908c205a410a88df11b2206c4168aed024a073c00e817500f60b8461d83b30d92109c28a85f901620d4200ecfc70c82088c00e8cb2808702d401340178006001c0a7813f029604ac55788d9007a068c01780170033050c294873b068d) (ReplayFast.packedGroup 6 0xdc4039400180020054073825d00323f1c00440158032005400080090076048c001806306162c7401981f304e211348a781f704ce3ba200cc001003200e439688c916c600540018123061610f439d821680330054000872d119201c4004801903220bec017803b01ce14a4422873b055100ee0048077002900e63c0801480330064091822d0006048c1a08cc502150066003800307a602543af861b09020d4c039872d119e234c60c87a700ee1e040c0824f05c230ec00c841f0756000c07385671ea6061a00cc4ed07d20f9c20087fb10ce2f447414015808a002400a803b00220054004863b0086362c036840b00bd0056000807102ba006439688c7160e002401c801517d6064406180108073000409180030002101c03d4019803200040ae81ff00e20024013819105f6257c07384670552015c03340198012009c02c80b480032f8400080b9018a006401c874d0b12031c0018e6f011d000600380b90012031401783d30e76429402d907907ca0bec39683b11776028446488c711a62cac4178ab50f4e34f41ce839f131232942ba80011c7a1f1419b88050505032600182531a9a3054430824709c2012c03681cb054a127a063cc9704f1031602280b980120064052cd8b0c76010c05c4079a58a000a02fc0031cde018a02dc6990d1e29e201dc63b0086135413981d8803301e409380190e5a23245958be30b12325c6c681e280331e0403c81270032016c3968be302c2232446788c716c62cac60c8b071f56082c62b91570d8e2ea412580a50e1615bc43a4019803201e4093872d17c62324463858d16c62cac5838fab0e9e315c64b8a3100c20f0c07c401980720064001810d005b101c7374019800601e4093802d0e5a2f8c46485891cde00640c480c5007500b600180390012191c74684071cde103429a805f0a4600b2062c079024e1cb44648b2b192d01e639d8079008901762c6858b066e017405f4079807201e413c8bbb0b1201d4086407980121e0438280550cde186c0628b05040e1cb446488c711a62cac4178b07156a1e9c03c8939146229b44f78a1d192e0ec434f801b05f63294406839d1c7a080c1314079a5d625145a483090b5a01e42ad82bb0562035c19c82cd083d031601c80090187000c3748033258a11ac649835d08ea03d47b1823f006900e60048fc701860314093803907221cb402d8be31192315c2c48b63044d030e00180c50072016c1d58f53018a049c39688c91656325c061800900ee41d2062c73b018700e402240c19f1a1a4c19740398f0200e2021d1cd000500e600480430072019c00880b4817303ec00140b5800614943228407258a002c7378535012207ac0c4805f089e071c750840f053a4052033c0030a4a1914033811902de0a7414d81c680cf000c9628c928073000c00485250c8a458c7e38043160a03ac09d8057024e016405a81ef01721b0c01c8f3303e20ba4390829900523e54042403980061914005821d00ce2d7429a80fb092600e205cd2eb1d8502d64748b2b192e41d202cc0030a4a1914075840700be4b14005840f00a2024410e86f3039a0ba414c859c80af000c292864522c6015c00580851e6645f4014811880af000c10e81e716ba073413680fa80870024013c03d004e0084024835b0022010a027c5250c8a002c11487a1266203b42f38b4718dd010e2928645080e017c005840f0f4100f6001822306f21072010c0030a4a19148b18db5004208a4005808526723ccc649917d0231009e0018fc70c8a04a4068837b083623f2004c027007a061c0558027007a061c0538027007a061c021817f0012000c2e38181163a155c962845708d20244035804f26362c9c22880851efa0ca40cf833f05323f52027c095229617a4467889305ae187a01ec027009e039c12e8003004e05fc02c803d0e5a43ac7a988c9039e07ec5b1828b087a12da027c0430012013c00185c701a22c7454b8e6f0aae3e0c21a859f229e00b40758029026a49fa027c009004e015c01ec00301d60832013c043001200f4027872d11922cac013810d011f000c58e92c509c601ac985873b0ce2162407682be804f000c01e886100861cb44648b2b1cde009c0474093800607d48b48099044a0b12047c5890ce1020e0018b1d01fe14d496282ef057d013e01e804308a21cb44648b2b1a3a000c2c48f33251219c201ec03d0012010c39688c9165645742c48075009e23245958082809f27042b48a1e807b002401780430e5a2324595915d0b1a162c2c48b63118e2ad446788931832120400581b5007a0e44047809310b6013a049ca2b08b61b0450b408f8006031c8ae403d80861cb44648b2b22ba162400581b509020024017858d0b162d8c4678893183201d4047804f012602c401e885b14c500f639688c916c6159c01e8a468163216c4e4409980060de40c140938b8e2c7407f85350a723c64126404f800e221c5138a251d9a17a45478b45009e360c1b5408f9456020e2378c9680eb39bc001405b8e5a2cb482540598132000a02bc1770005011e17d8ca5066a037413f40438f02002201dc003144a027c5144009807605fc0ae81ff00122d840c04009800600ec0ae80090086000c27c818705ce029a021c191041a2dac1108b0a807701140018047001200ec53b8a310086287458282fb214627bc43089d505ce))) (q (ReplayFast.packedGroup 6 0x5d4109800500b5011e00490e9192d00160008009007604f41b7812b03461284337821307d60ec42f48055008e0a4c7758b351d6a1b842d685b711be238c0d485570bf222145de87a7000a115c20f8601046e188a023c03b00120dbc2508aa107d60ec42f485890b1a162c29a833706be10f42ed88eb11d223bc4788885105e1e9c57f808d03a61f7c3ce811b00b900660008015042604ac0d1810700ae0024000813302ea12841f583b102a20d5c124808110462f04370882f107a121c63840158012000410981a300b2018c00a81430a5216c477580970b12019400c810c802b000401d800900c6084c02d8059027a19bc0d183eb076204cc09585e900f2324c00a8151015e02dc0348147023a011c44885b70b6a17e4002858d03523ad2023c001007604cc09581510346084c1f585e9128a025c61388eb0a6214bc5e0804680d3000401d8009015e05440d1821307d60ec4292865f012209ec17487210d860a4c9758bc511d2083c4178cd100b90056032801480c70004109805500b7000400481a300260b4c77d4043800200240d1816905a63bca01dc00102d900260a5800180021cfc004403980c2021c03d808b08d6010c0358f0f082e317403482ce801300ec1a680390012016c079911080b7018c01d834d007200240009111016e01c404d80d90152028c02d4063807600e400480010006444201dc0390012018c022803b01fe1cb4467889300720024000800300da01bc842872d118e2c1c00091e90b6201fa037ca4922f224ea036c03900760b9c07d403b80720024000803b00060624021806180f2138a021c06b00f602a2001c0710ca6000c30c810f0146031a01dc039000201fc173846b00f2036c08784e30b3e01ec063853301f9009607280a3004a01ec2714039807204040224039801200e40c380ab007200240c3803b12be029a01dc0ff00761e040048039030e0dcc0ae82210e5a2d9c46785ad0b62224c0738c2505d900ee01c817f01fe0aa40ca80950012061c0008397005e0574110837316161cb45b38fe31192233c4638b631136224c58382b905da1d5472b818d0f1a01f42188807108e1fd46f1915302f500e6000873f008a0024036810d00da03fc0938009008644445f180390b161cb44648b2b0e9e05841d58b631f56231c5838589007614d421e895500de03140e783c30c0e0cdc0308a6480df01e40198009000211ac1ae8281001e06cc23a8d051ebe100c07a936118dd01b601c80ff024e002402191110e5a2324595874f0756231c5838b6317c61624024803b02be257c1ad843d009e255406280a1039e077a021c0ff024e00ec004804300962c7c029c6471d1a01e407a8051043a308438b825080870024000803d016e40fc5f188c90b122cac005874f00da08741d5808b206e028c048403b820200e407f8ffb024e00ec0049111020a010a01dc1010206002407f8ffb0072010c01d80b7020900ee032803a80873fec0048a6d14ca4034021805280770024082806f02c600ec04f888f11d225b44258e56820b2f8c3968589043d040e07f812682031cfc00040ff8e860002050ca470b6242aa02fc0a100bd000e5fa800281fb0ca400140fb88e6000a07ac0f5000503e65b5800281ef08f400140f39f7e000a078c4f9000503be430800281db4a2400140eb86a6000a04dc09b000503a60b7800281cb1bdc00140e3867a000a042c0850005037e7ea800281bb43ac001406380c6000a06cd1690005035e8be8002805300a400140d38486000a04fc09f000503468978002819f404c00140cda13a000a063d08d000503160e3800281833dc400140b99f22000a05aca97000502c67cf800281533a9c00140a381a6000a050c0d10005022e1918002810f0f2c001407b83ee000a039c1eb000501c60fa800280db079c001406586f2000a004c0010012000c0688a9704e2114c87140098006019404a805900121cb44648b630002034429c8a970b3e10f484681cf0e860aa430140658006016402b8064805b00b4001406581a22a54000872d11922cac02fc5390b121d0c29e403980fe0002003c5230bcd00060018001069a019488880b7000e07d48b491ab044a05c4054829d011600961628002800f000c0008065016e44441a6806d0072017c003804b010e04342b492c508de1cec04189c1139e02c402881631e66373c18e9147044600ea003c003000e000403280b722220d3403680390086017c11a802f09020d4c033803b030601e483a80c11f1a17a419280510122162484e827b22ba200404288df11c223640128429110a45344198373138a14a47708753060613140cd406d80ca00041b9818680cf000c1c284eb131a3e44219834480cb000c02c8001152a43ac7a982f700e9017e01c804480b7114c35480648073000401c805a80b303ac001403980020d3401c925300b100e6000803900b7000c05b80eb152900e6000803900b3444402bc00301a23d4c87582a11f0500e6001800100720dcc075818680870dcc4e4403980060004075803b000600041a6801509de03ac086832f00f200e4028865f0a4a02442c4831d044a0ba41d582110e421d4410086c3014500ee1b989ca8033000c07580188073000c075810d003301e4192809100a2086c1748210802b000c075846b258a014418e80a905d2084410d81148013) (q (ReplayFast.packedGroup 6 0x237c4428eb9039e250447187a711c230640a185290d961b24109800701ba03ac09e817506de069c01182e1187617e46eb84c906a1007e00680010012004c095885b08fd007600980770009006e0178012803300540008168802f0054004800300021182005c61b000b00040058015000a05d498d80ef0392000400680030012004c099801502d2002c0028175263603bc2e3855708ae2f744478b2b0e7e023a002c00900060004006816908c2001412b81508017000400182190e7e000c0008009001a00ec10c802f02561a4c00281510266084c057885b07620f947e080b311be238446c82d9110a2ef460c882d15d22a3c1ce81b90ce90016009873f0006002400680010426002c0a380050266005423081690d8a03c400b8143012622f40ba4017801200340018001000a03c4009800b010601842c4859f00f631dc0ba877100ca03044c68024802b1cec009c0030089002e00680090002004c0028133013605d417080150e760acc4588b2b0e7e002a00ac001000600740044013801a0024000813303461b34002931b013a11440ba801311f22ebc0a188b10a6a0184595858901da353c01c821280270004001800908a2118407680e880231cfc0698074800b000c004800d000204cc0958219000a05d4349873f04263e6c362873b02d10016001800104320044002813100b2012c07180cb0219002e64b8212800b000c000800502ea004c024811f026604ac2f4821908fe0024006869310b6002c0234013800600240068001043204cc09586930e7e084c42d88df110a2ba40e780dc8017238421e8c192562129a002c003001200040068219000a016404c813d005e050c2948065026604ac2f4869300f2002c04880510b12033c06880cd0e9a3b841d58213010a237c47088e306060c0416c81a708522ef460c8a8f0555004620480b8801b000c000814e800f00040048295042602bc6fe833a8007001c0528002800f1e0401d80090002001c09e812b0006186c0d180150032054405b823b003606d400881430b6214a407084d911d623a4086803f178221ac44d86451c020ce42a982ff0402115c00686370d861ba456d816880230024000801b036a006411d8007016e054400a8011034604ac001895f002e1d0c0a3818902d2004c14a82c9013e23a46858239164a0c2439382ff0dbe16b41558557096210fc22b89410f76222200dc001007600640a880150346001c09e80030c36006c0a185b10a52038426c88eb11d2043401f8bc110d6210c0058e010aa6162417f82fd0099006e00c80070006257c19580f48033001c00c810d000200640018011000e00cc235826100f21bcc00781b30456352c77b8fad0696155407a8f5f207201cc79940198002002400a81a3000e04ac0018645007a125c29280210092050c1ad84a702d216c402785891e6614cc77980d700522eb200ac07f00230004004803b0346001c09e812b042600540ba83b107d60dbc0088151015e00640a18b9510462f04595882f11d6325c8918b3518e2394c34e81550de90066000800902a20fac1d8800312be342c595882f192e0cec59a839d0d021ba42c48259006900460038003004e0434000812b0006009c10980c300260a54023843d0a6a004420340158002002410981a3000e04f400a83eb02a2005c0a18b9510462f0459588eb0676394c02a40178006001c09d804b00a50056001806524a5001e3c080090002001c09580b500be1d0c21e88df02d2004c90a40078002002401d802d00b2068c095821307620fac02b8151015e0d5c00381430b62119c26c8eeb1dda17ac2f685ef11d21a7c41780be800f00241f580751bc2342a001c7810005001603280668007000400a8005034604cc00b816905a617c417381470176001400b80070006018403580870d6a01ec06380c501fa14cc0cb40178e86001e0008213000a068c099801707d6304c47588e917822ef4595882f00b6001c0a18001000a03e40ba8249003211ac37540178002084c00a800503460b4c35280f91fbe05d41f580170286394c475810d178203c412440178002068c169800501f21a94361801500c201ac03d83610032031414b867f244e005a00cc0050d4a018403d836119e601ac7ef801508d6036c299808b052e08fc33f801784fa155a00ac07f00c5001e000800900760ec42fd87050cde1a947ef814716f61c9459a8c971a7a0e7c0aa8036800b0004004803b000e050c0d180170b6200141cb8133025617a43a1816900260b4c63e88e91656448c00d880d003d001e00480010256068c099800702ea12845508017000a0004004803b072e04cc09585e903461d0c0b4801305a600642c6858b002a0cdc2db8805003d0066000800902d204ac0d181330a7a010c46f85ad177a42ea00ac009007616342c58351066e17e440285b5003d001e00080090076005c00a8005026604ac2f481a3000e054411d874302d2004c1698e5706ee48ac47588e90b1a15cc3e48b2b20e20bfc89181a0800f01e4028806508d6034475980a903663ccc60f8006802f01fc0024015800a016400081750256068c099801702a202043a182d2800b0004004803b026604ac2f481a304260fac00a81751542128400c813d000a050c03185b11ca63bb477588eb11e21a742c68bbd034e0d4423185f8800b000400c8133002a) (ReplayFast.packedGroup 4 0x261cfc00a8003000a000400580110426001c0648175002e00247cd800c8017000410980190006001400a8017001a0024000801b0016004400380c902ea1b2c364800f0286051c64b82e111be238c5c487a7158a0544078813d034e0dbc020814c801f005400b8005000600040068009003a004400380c902ea003c1488150801f00140098007068200cc58e8061006211ac19f800f1efe099c06f401d8026000c00880070b1201d42e38b1d0106346429a80f7015a02f2008c0051f8e001e01180150002006c00e81430a52001c009800d0012005c00280190002006c00a821300420a5400e81470286007c09580111f360ec442d8047027a05d404488e111b2238c21f80b104b6097c44f882d034e0f8c015402180261cfc01040238e7e004a010c01b002e003400480010026001400a801d028614a400f82131f3605d40758006803b0074011401f80120064009800102560084011801f11be221475c81cf0e7e0054000801b028614a400380dd0219008e00680150032006c01d8017001200040098005028e0a54095873f0b8e084c2ab885b008e11d446f843d088610fc07a88850a6a06d475c8f33039e09ec3dc8fc102a211ac7cb822901a90086009873f002a004c00280010036006400b800d001200ec095801d003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477753 : (runProg 6 (evenMask 217) (s2477753,get4 s2477753 0) p2477753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h105 h106 h112 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477753 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3514,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,Z4059,Z898,Z898⟩,Z1560,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z302 71),Z3775,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),Z4162,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1799,Z2753⟩,⟨⟨Z521,Z3903,Z521,Z521⟩,(R u57 Z1234 57),(R u71 Z1997 71),Z2856⟩,⟨⟨(R u7 Z695 7),Z3980,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1410,(R Z2302 u61 61),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3572,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z4080,Z931,Z931⟩,(R (R u32 Z1610 32) u64 64),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3811,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1100 70),(R Z1847 u108 108),Z2776⟩,⟨⟨Z567,Z3925,Z567,Z567⟩,(R (R Z1319 u89 89) u122 122),(R u112 Z2048 112),Z2908⟩,⟨⟨(R u71 Z732 71),Z4002,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1452 u61 61),(R u112 (R u106 Z2367 106) 112),Z3333⟩⟩,⟨⟨⟨Z161,Z3619,Z161,Z161⟩,⟨(R Z975 u52 52),Z4111,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1699,Z2677⟩,⟨⟨Z427,Z3839,Z427,Z427⟩,(R u71 Z1142 71),Z1905,Z2805⟩,⟨⟨Z610,Z3942,Z610,Z610⟩,Z1365,Z2170,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u1 Z806 1),Z4018,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1494 32),(R u112 Z2410 112),Z3385⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3670,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4139,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1760,Z2693⟩,⟨⟨Z484,Z3877,Z484,Z484⟩,(R u32 Z1181 32),(R u70 Z1950 70),Z2823⟩,⟨⟨(R u6 Z653 6),Z3962,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1385,(R (R Z2222 u105 105) u123 123),Z3231⟩,⟨⟨Z868,Z4039,Z868,Z868⟩,(R Z1533 u96 96),(R u128 (R u112 Z2475 112) 128),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z4063,Z905,Z905⟩,Z1578,Z2579⟩,⟨⟨(R u71 Z310 71),Z3782,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4166,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u44 Z1810 44),Z2757⟩,⟨⟨Z528,Z3907,Z528,Z528⟩,Z1274,(R u71 Z2003 71),Z2863⟩,⟨⟨(R u7 Z703 7),Z3984,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,Z2329,(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3579,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z939,Z4085,Z939,Z939⟩,Z1640,Z2626⟩,⟨⟨(R u1 Z373 1),Z3823,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,Z1857,Z2783⟩,⟨⟨(R Z578 u108 108),Z3929,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1327,(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u32 Z751 32),Z4006,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1475 u89 89),(R u106 Z2372 106),Z3341⟩⟩,⟨⟨⟨Z188,Z3632,Z188,Z188⟩,⟨Z985,Z4126,Z985,Z985⟩,Z1722,Z2681⟩,⟨⟨(R u106 Z451 106),Z3859,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u71 Z1150 71),(R u6 Z1918 6),Z2809⟩,⟨⟨(R Z627 u69 69),Z3946,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),(R u44 Z2177 44),Z3158⟩,⟨⟨(R u65 Z824 65),Z4025,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,(R u112 Z2415 112),Z3405⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3716,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z4150,Z1034,Z1034⟩,Z1774,Z2697⟩,⟨⟨Z498,Z3882,Z498,Z498⟩,Z1202,(R u7 Z1965 7),Z2833⟩,⟨⟨(R u70 Z668 70),Z3968,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,(R u44 Z2243 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z875,Z4044,Z875,Z875⟩,(R u32 Z1537 32),(R u57 Z2490 57),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z4070,Z916,Z916⟩,(R Z1584 u96 96),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3787,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1079,Z1828,Z2762⟩,⟨⟨(R u44 Z540 44),Z3911,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1293 u58 58),Z2014,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z714 71),Z3988,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1424 u96 96),(R (R Z2355 u42 42) u48 48),Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3593,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z949,Z4089,Z949,Z949⟩,(R u1 Z1653 1),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z386 1),Z3827,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1120 7),Z1869,Z2790⟩,⟨⟨Z587,Z3933,Z587,Z587⟩,Z1343,(R u57 Z2083 57),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u112 Z778 112),Z4010,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1485 32),Z2394,Z3372⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3644,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z4130,Z1000,Z1000⟩,(R u106 Z1733 106),Z2685⟩,⟨⟨(R u106 Z463 106),Z3863,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u71 Z1156 71),(R u6 Z1924 6),Z2813⟩,⟨⟨(R u6 Z635 6),Z3950,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1377,Z2185,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z847,Z4029,Z847,Z847⟩,Z1516,Z2421,Z3425⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3733,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1043,Z4154,Z1043,Z1043⟩,Z1780,Z2704⟩,⟨⟨Z504,Z3886,Z504,Z504⟩,(R Z1215 u96 96),(R u7 Z1973 7),Z2838⟩,⟨⟨(R u70 Z676 70),Z3972,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1393 32),Z2280,(R u128 (R u125 Z3241 125) 128)⟩,⟨⟨Z882,Z4048,Z882,Z882⟩,(R u32 Z1541 32),(R u57 Z2499 57),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4074,Z925,Z925⟩,(R u32 Z1598 32),(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3801,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1093 70),Z1835,Z2767⟩,⟨⟨Z555,Z3919,Z555,Z555⟩,Z1309,Z2038,(R u128 Z2896 128)⟩,⟨⟨(R u71 Z726 71),Z3996,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1430,(R u106 Z2360 106),Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3614,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z956,Z4107,Z956,Z956⟩,(R u65 Z1679 65),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3832,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),(R Z1900 u69 69),Z2797⟩,⟨⟨Z599,Z3937,Z599,Z599⟩,(R Z1347 u59 59),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u1 Z798 1),Z4014,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2399,Z3378⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3658,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1004,Z4135,Z1004,Z1004⟩,Z1749,Z2689⟩,⟨⟨Z477,Z3873,Z477,Z477⟩,(R u32 Z1172 32),(R u70 Z1941 70),Z2818⟩,⟨⟨(R u6 Z647 6),Z3956,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1381 32),(R (R Z2218 u105 105) u108 108),(R u128 (R u125 Z3187 125) 128)⟩,⟨⟨Z858,Z4033,Z858,Z858⟩,(R Z1528 u96 96),(R u128 (R u112 Z2464 112) 128),Z3443⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3754,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1055 u69 69),Z4158,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1794,(R Z2722 u61 61)⟩,⟨⟨Z512,Z3899,Z512,Z512⟩,(R u57 Z1226 57),(R u71 Z1988 71),Z2849⟩,⟨⟨Z686,Z3976,Z686,Z686⟩,Z1403,Z2289,(R u125 Z3253 125)⟩,⟨⟨Z892,Z4054,Z892,Z892⟩,Z1549,(R u57 Z2506 57),Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3515,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z900,Z4060,Z900,Z900⟩,Z1571,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z303 71),Z3776,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z4163,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1800,Z2754⟩,⟨⟨Z522,Z3904,Z522,Z522⟩,(R u57 Z1235 57),(R u71 Z1999 71),Z2857⟩,⟨⟨(R u7 Z697 7),Z3981,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1411,(R u125 Z2312 125),(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3574,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z933,Z4081,Z933,Z933⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3816,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1102 70),(R Z1849 u108 108),Z2777⟩,⟨⟨(R Z575 u108 108),Z3926,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R Z1320 u89 89) u122 122),(R u112 Z2051 112),(R u57 Z2926 57)⟩,⟨⟨Z739,Z4003,Z739,Z739⟩,(R Z1453 u61 61),(R u112 (R u106 Z2368 106) 112),Z3335⟩⟩,⟨⟨⟨Z162,Z3620,Z162,Z162⟩,⟨(R Z976 u52 52),Z4112,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1705,Z2678⟩,⟨⟨Z433,Z3841,Z433,Z433⟩,(R u71 Z1144 71),(R u6 Z1912 6),Z2806⟩,⟨⟨Z612,Z3943,Z612,Z612⟩,(R (R Z1370 u89 89) u123 123),(R u44 Z2171 44),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u1 Z809 1),Z4020,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1496 32),(R u112 Z2412 112),Z3386⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3689,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),Z4147,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1763,Z2694⟩,⟨⟨Z490,Z3879,Z490,Z490⟩,Z1186,(R u70 Z1951 70),Z2824⟩,⟨⟨(R u70 Z661 70),Z3965,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1386 32),(R u44 Z2231 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z870,Z4041,Z870,Z870⟩,Z1534,(R u128 (R u112 Z2477 112) 128),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3522,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z4065,Z907,Z907⟩,Z1579,Z2580⟩,⟨⟨(R u71 Z311 71),Z3783,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4167,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1812,Z2758⟩,⟨⟨Z532,Z3908,Z532,Z532⟩,Z1277,(R u71 Z2004 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3985,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1421,Z2337,(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3581,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z942,Z4086,Z942,Z942⟩,(R u1 Z1644 1),Z2627⟩,⟨⟨(R u1 Z376 1),Z3824,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1113 7),Z1860,Z2784⟩,⟨⟨(R Z579 u108 108),Z3930,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1330,(R u57 Z2078 57),Z3052⟩,⟨⟨(R Z761 u48 48),Z4007,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1481,(R u106 Z2374 106),Z3352⟩⟩,⟨⟨⟨Z189,Z3633,Z189,Z189⟩,⟨Z986,Z4127,Z986,Z986⟩,(R u106 Z1724 106),Z2682⟩,⟨⟨(R u106 Z454 106),Z3860,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u71 Z1152 71),(R u6 Z1920 6),Z2810⟩,⟨⟨(R Z628 u69 69),Z3947,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u44 Z2179 44),Z3178⟩,⟨⟨(R u65 Z830 65),Z4026,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,(R u112 Z2416 112),Z3415⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3719,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4151,Z1035,Z1035⟩,Z1775,Z2698⟩,⟨⟨Z500,Z3883,Z500,Z500⟩,(R Z1210 u96 96),(R u7 Z1967 7),Z2835⟩,⟨⟨(R u70 Z670 70),Z3969,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,Z2276,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z876,Z4045,Z876,Z876⟩,(R u32 Z1538 32),(R u57 Z2493 57),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z4071,Z919,Z919⟩,(R Z1585 u96 96),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z315,Z3789,Z315,Z315⟩,(R u70 Z1086 70),Z1829,Z2764⟩,⟨⟨(R u44 Z543 44),Z3912,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1294 u58 58),Z2017,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3991,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1426 u96 96),(R u112 (R u106 Z2356 106) 112),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3596,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z4103,Z950,Z950⟩,Z1661,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z391,Z3828,Z391,Z391⟩,(R u7 Z1122 7),(R Z1874 u5 5),Z2791⟩,⟨⟨Z590,Z3934,Z590,Z590⟩,(R Z1344 u59 59),(R u106 Z2161 106),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R Z786 u96 96),Z4011,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1486,Z2395,Z3373⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3651,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z4131,Z1001,Z1001⟩,(R u106 Z1736 106),Z2686⟩,⟨⟨(R u106 Z466 106),Z3864,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1158,(R u6 Z1925 6),Z2814⟩,⟨⟨(R u6 Z638 6),Z3951,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1378,(R Z2196 u59 59),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z849,Z4030,Z849,Z849⟩,Z1517,Z2425,Z3434⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3735,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4155,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1783,Z2707⟩,⟨⟨Z506,Z3895,Z506,Z506⟩,(R u57 Z1220 57),(R u7 Z1974 7),Z2839⟩,⟨⟨(R u70 Z677 70),Z3973,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1394 32),Z2281,(R u128 Z3245 128)⟩,⟨⟨Z884,Z4049,Z884,Z884⟩,(R u32 Z1543 32),(R u57 Z2502 57),Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3566,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z4075,Z926,Z926⟩,(R u32 Z1601 32),Z2594⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3803,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1095 70),Z1837,Z2768⟩,⟨⟨Z556,Z3920,Z556,Z556⟩,Z1312,(R u112 Z2042 112),(R u128 Z2899 128)⟩,⟨⟨(R u71 Z727 71),Z3997,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1445,(R u106 Z2361 106),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3615,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z972,Z4108,Z972,Z972⟩,(R (R Z1687 u105 105) u113 113),Z2674⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3833,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1129 7),(R Z1901 u69 69),Z2800⟩,⟨⟨(R Z601 u5 5),Z3938,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1348 u59 59),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u1 Z800 1),Z4015,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,Z2401,Z3380⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3661,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,Z4136,Z1013,Z1013⟩,Z1752,Z2690⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,(R u32 Z1174 32),(R u70 Z1944 70),Z2819⟩,⟨⟨(R u6 Z648 6),Z3959,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1382 32),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u128 (R u125 Z3188 125) 128)⟩,⟨⟨Z860,Z4034,Z860,Z860⟩,(R Z1529 u96 96),(R u112 Z2465 112),Z3445⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3756,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4159,Z1057,Z1057⟩,Z1795,(R Z2725 u61 61)⟩,⟨⟨Z513,Z3900,Z513,Z513⟩,(R u57 Z1229 57),(R u71 Z1991 71),Z2850⟩,⟨⟨(R u7 Z688 7),Z3977,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1404,(R Z2297 u61 61),(R u128 Z3292 128)⟩,⟨⟨Z894,Z4056,Z894,Z894⟩,Z1550,Z2541,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z902,Z4061,Z902,Z902⟩,Z1572,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z308 71),Z3778,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4164,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1803,Z2755⟩,⟨⟨Z526,Z3905,Z526,Z526⟩,Z1269,(R u71 Z2000 71),Z2859⟩,⟨⟨(R u7 Z700 7),Z3982,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,(R u125 Z2316 125),(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3575,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,Z4083,Z935,Z935⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z368,Z3817,Z368,Z368⟩,(R u70 Z1103 70),(R Z1850 u108 108),Z2780⟩,⟨⟨(R Z576 u108 108),Z3927,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1321 u122 122),(R u112 Z2054 112),(R u57 Z2927 57)⟩,⟨⟨(R u32 Z742 32),Z4004,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1454 u61 61),(R u112 Z2369 112),Z3337⟩⟩,⟨⟨⟨Z163,Z3625,Z163,Z163⟩,⟨(R Z977 u52 52),Z4123,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1715 u42 42),Z2679⟩,⟨⟨(R Z443 u42 42),Z3854,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u71 Z1146 71),(R u6 Z1914 6),Z2807⟩,⟨⟨Z618,Z3944,Z618,Z618⟩,(R (R Z1371 u89 89) u123 123),(R u44 Z2172 44),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u1 Z811 1),Z4022,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1497 32),(R u112 Z2413 112),Z3388⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3690,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1030 u5 5),Z4148,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1768,Z2695⟩,⟨⟨Z493,Z3880,Z493,Z493⟩,Z1190,Z1958,Z2829⟩,⟨⟨(R u70 Z664 70),Z3966,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1387 32),(R u44 Z2232 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z872,Z4042,Z872,Z872⟩,(R u32 Z1535 32),(R u128 (R u112 Z2481 112) 128),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,Z4067,Z911,Z911⟩,(R Z1582 u96 96),Z2583⟩,⟨⟨(R u71 Z312 71),Z3784,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1076 6),(R Z1822 u52 52),Z2760⟩,⟨⟨(R u44 Z534 44),Z3909,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1291 u58 58),Z2005,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3986,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1422 u96 96),Z2339,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3589,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z4087,Z945,Z945⟩,(R u1 Z1647 1),Z2630⟩,⟨⟨(R u1 Z379 1),Z3825,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1116 7),Z1863,Z2785⟩,⟨⟨Z580,Z3931,Z580,Z580⟩,Z1336,(R u57 Z2080 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u112 Z769 112),Z4008,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1482 32),Z2382,Z3353⟩⟩,⟨⟨⟨Z190,Z3639,Z190,Z190⟩,⟨Z998,Z4128,Z998,Z998⟩,(R u106 Z1727 106),Z2683⟩,⟨⟨(R u106 Z457 106),Z3861,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u71 Z1153 71),(R u6 Z1921 6),Z2811⟩,⟨⟨(R Z630 u69 69),Z3948,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,Z2181,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4027,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1513,(R u112 Z2418 112),Z3417⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3721,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z4152,Z1037,Z1037⟩,Z1777,Z2699⟩,⟨⟨Z501,Z3884,Z501,Z501⟩,(R Z1213 u96 96),(R u7 Z1968 7),Z2836⟩,⟨⟨(R u70 Z673 70),Z3970,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,Z2277,(R u128 (R u125 Z3239 125) 128)⟩,⟨⟨Z878,Z4046,Z878,Z878⟩,(R u32 Z1539 32),(R u57 Z2496 57),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z4072,Z921,Z921⟩,(R u32 Z1589 32),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3791,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1089 70),Z1831,Z2765⟩,⟨⟨Z548,Z3915,Z548,Z548⟩,(R Z1295 u58 58),Z2023,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3992,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1427 u96 96),(R u112 Z2358 112),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3606,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z4104,Z951,Z951⟩,(R u65 Z1670 65),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3829,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),(R Z1875 u5 5),Z2792⟩,⟨⟨Z593,Z3935,Z593,Z593⟩,(R Z1345 u59 59),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z792,Z4012,Z792,Z792⟩,Z1487,Z2396,Z3375⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3654,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1002,Z4133,Z1002,Z1002⟩,Z1742,Z2687⟩,⟨⟨Z468,Z3866,Z468,Z468⟩,Z1163,(R u70 Z1938 70),Z2815⟩,⟨⟨(R u6 Z642 6),Z3952,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1379,Z2214,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z854,Z4031,Z854,Z854⟩,Z1525,Z2427,Z3437⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3746,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1053 u69 69),Z4156,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1786,Z2713⟩,⟨⟨Z507,Z3896,Z507,Z507⟩,(R u57 Z1223 57),(R u7 Z1976 7),Z2844⟩,⟨⟨(R u70 Z679 70),Z3974,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,Z2283,(R u128 Z3247 128)⟩,⟨⟨Z886,Z4051,Z886,Z886⟩,(R u32 Z1544 32),(R u57 Z2503 57),Z3505⟩⟩⟩,⟨⟨⟨⟨Z35,Z3568,Z35,Z35⟩,⟨Z928,Z4076,Z928,Z928⟩,(R u32 Z1604 32),Z2607⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3805,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1097 70),Z1841,Z2770⟩,⟨⟨Z559,Z3921,Z559,Z559⟩,(R (R Z1317 u89 89) u122 122),Z2043,(R u128 Z2902 128)⟩,⟨⟨(R u71 Z729 71),Z3998,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1450 u61 61),(R u106 Z2362 106),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z973 u52 52),Z4109,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1693,Z2675⟩,⟨⟨Z421,Z3835,Z421,Z421⟩,(R u7 Z1130 7),(R Z1902 u69 69),Z2801⟩,⟨⟨(R Z602 u5 5),Z3940,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1353,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u1 Z802 1),Z4016,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1492 32),(R Z2404 u48 48),Z3382⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3663,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,Z4137,Z1019,Z1019⟩,Z1754,Z2691⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,Z1176,(R u70 Z1947 70),Z2820⟩,⟨⟨(R u6 Z650 6),Z3960,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1383,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u128 Z3200 128)⟩,⟨⟨Z863,Z4036,Z863,Z863⟩,(R Z1530 u96 96),(R u128 (R u112 Z2469 112) 128),Z3446⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3757,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z4160,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1796,(R Z2726 u61 61)⟩,⟨⟨Z516,Z3901,Z516,Z516⟩,(R u57 Z1231 57),(R u71 Z1993 71),Z2853⟩,⟨⟨(R u7 Z691 7),Z3978,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1405,(R Z2299 u61 61),(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨Z896,Z4057,Z896,Z896⟩,Z1552,Z2548,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3519,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z903,Z4062,Z903,Z903⟩,Z1573,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z309 71),Z3780,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4165,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u44 Z1804 44),Z2756⟩,⟨⟨Z527,Z3906,Z527,Z527⟩,Z1270,(R u71 Z2002 71),Z2862⟩,⟨⟨(R u7 Z701 7),Z3983,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R Z2324 u105 105),(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3577,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z4084,Z937,Z937⟩,(R (R u32 Z1613 32) u64 64),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z370 1),Z3820,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,(R Z1851 u108 108),Z2782⟩,⟨⟨(R Z577 u108 108),Z3928,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1322,Z2060,(R u57 Z2928 57)⟩,⟨⟨(R u32 Z745 32),Z4005,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u125 Z1470 125),(R u112 Z2371 112),Z3339⟩⟩,⟨⟨⟨Z187,Z3629,Z187,Z187⟩,⟨Z979,Z4125,Z979,Z979⟩,(R u106 Z1721 106),Z2680⟩,⟨⟨Z450,Z3858,Z450,Z450⟩,(R u71 Z1148 71),(R u6 Z1915 6),Z2808⟩,⟨⟨Z619,Z3945,Z619,Z619⟩,(R (R Z1372 u89 89) u123 123),(R u44 Z2175 44),(R u125 Z3155 125)⟩,⟨⟨(R u65 Z821 65),Z4023,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R u112 Z2414 112),Z3390⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3696,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1031,Z4149,Z1031,Z1031⟩,Z1769,Z2696⟩,⟨⟨Z496,Z3881,Z496,Z496⟩,Z1196,(R u7 Z1962 7),Z2832⟩,⟨⟨(R u70 Z667 70),Z3967,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1388 32),(R u44 Z2233 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z873,Z4043,Z873,Z873⟩,(R u32 Z1536 32),(R u112 (R Z2483 u108 108) 112),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z4068,Z913,Z913⟩,(R Z1583 u96 96),Z2586⟩,⟨⟨(R u71 Z313 71),Z3786,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1077 6),Z1826,Z2761⟩,⟨⟨(R u44 Z537 44),Z3910,(R u44 Z537 44),(R u44 Z537 44)⟩,(R Z1292 u58 58),Z2011,(R Z2882 u52 52)⟩,⟨⟨Z709,Z3987,Z709,Z709⟩,(R Z1423 u96 96),(R (R Z2351 u42 42) u48 48),Z3318⟩⟩,⟨⟨⟨Z88,Z3591,Z88,Z88⟩,⟨Z947,Z4088,Z947,Z947⟩,(R u1 Z1649 1),Z2639⟩,⟨⟨(R u1 Z383 1),Z3826,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1118 7),Z1866,Z2786⟩,⟨⟨Z583,Z3932,Z583,Z583⟩,Z1339,(R u57 Z2081 57),(R u128 Z3096 128)⟩,⟨⟨(R u112 Z772 112),Z4009,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1484 32),Z2393,Z3357⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3641,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z4129,Z999,Z999⟩,(R u106 Z1730 106),Z2684⟩,⟨⟨(R u106 Z460 106),Z3862,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u71 Z1155 71),(R u6 Z1923 6),Z2812⟩,⟨⟨Z633,Z3949,Z633,Z633⟩,(R u32 Z1376 32),Z2183,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z4028,Z845,Z845⟩,Z1514,Z2419,Z3422⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3722,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,Z4153,Z1041,Z1041⟩,Z1778,Z2700⟩,⟨⟨Z503,Z3885,Z503,Z503⟩,(R Z1214 u96 96),(R u7 Z1971 7),Z2837⟩,⟨⟨(R u70 Z674 70),Z3971,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1392 32),Z2278,(R u128 (R u125 Z3240 125) 128)⟩,⟨⟨Z880,Z4047,Z880,Z880⟩,(R u32 Z1540 32),(R u57 Z2497 57),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z4073,Z924,Z924⟩,(R u32 Z1592 32),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3792,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1091 70),Z1832,Z2766⟩,⟨⟨Z554,Z3916,Z554,Z554⟩,Z1307,(R Z2033 u48 48),(R u128 Z2894 128)⟩,⟨⟨(R u71 Z723 71),Z3995,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u112 Z2359 112),Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z4106,Z952,Z952⟩,(R u65 Z1673 65),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3830,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),Z1880,Z2796⟩,⟨⟨Z596,Z3936,Z596,Z596⟩,(R Z1346 u59 59),(R (R u106 (R Z2165 u105 105) 106) u108 108),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u1 Z795 1),Z4013,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2398,Z3376⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3656,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1003,Z4134,Z1003,Z1003⟩,Z1746,Z2688⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,(R u32 Z1168 32),(R u70 Z1940 70),Z2817⟩,⟨⟨(R u6 Z644 6),Z3955,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1380 32),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u128 (R u125 Z3186 125) 128)⟩,⟨⟨Z856,Z4032,Z856,Z856⟩,Z1526,Z2434,Z3441⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3749,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1054 u69 69),Z4157,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1789,(R Z2721 u61 61)⟩,⟨⟨Z510,Z3897,Z510,Z510⟩,(R u57 Z1225 57),(R u7 Z1978 7),Z2845⟩,⟨⟨Z682,Z3975,Z682,Z682⟩,Z1399,Z2287,(R u125 Z3252 125)⟩,⟨⟨Z889,Z4053,Z889,Z889⟩,Z1547,(R u57 Z2505 57),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3570,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z4078,Z929,Z929⟩,(R (R u32 Z1609 32) u64 64),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3806,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1099 70),(R Z1846 u108 108),Z2771⟩,⟨⟨Z561,Z3922,Z561,Z561⟩,(R (R Z1318 u89 89) u122 122),(R u112 Z2045 112),(R u128 Z2903 128)⟩,⟨⟨(R u71 Z730 71),Z4001,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1451 u61 61),(R u112 (R u106 Z2366 106) 112),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3617,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z974 u52 52),Z4110,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1696,Z2676⟩,⟨⟨Z424,Z3837,Z424,Z424⟩,(R u71 Z1139 71),(R Z1903 u69 69),Z2803⟩,⟨⟨Z607,Z3941,Z607,Z607⟩,Z1356,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u1 Z804 1),Z4017,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1493 32),(R u112 Z2409 112),Z3384⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3668,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4138,Z1022,Z1022⟩,Z1758,Z2692⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,(R u32 Z1178 32),(R u70 Z1949 70),Z2821⟩,⟨⟨(R u6 Z651 6),Z3961,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1384,(R (R Z2221 u108 108) u123 123),Z3211⟩,⟨⟨Z866,Z4038,Z866,Z866⟩,(R Z1531 u96 96),(R u128 (R u112 Z2471 112) 128),Z3467⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3763,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z4161,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1798,(R Z2749 u113 113)⟩,⟨⟨Z519,Z3902,Z519,Z519⟩,(R u57 Z1232 57),(R u71 Z1994 71),Z2854⟩,⟨⟨(R u7 Z694 7),Z3979,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1409,(R Z2301 u61 61),(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨Z897,Z4058,Z897,Z897⟩,Z1553,(R (R Z2562 u52 52) u58 58),Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477753 ok2477753)
