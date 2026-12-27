import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 495454789460115498) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 3219847) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9150418326558640242840) (lf 114912858317001)) (node (node (lf 647185) (lf 9372026984762366017710) (lf 647185) (lf 647185)) (node (lf 100617059360931) (lf 14630838362) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405487) (lf 1794139)) (node (node (lf 30238650327059) (lf 17114800353) (lf 30238650327059) (lf 30238650327059)) (node (lf 7315234853) (lf 136349643374616) (lf 7315234853) (lf 7315234853)) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 837756402579759250) (lf 3195173) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538930286613) (lf 1966272) (lf 33538930286613) (lf 33538930286613)) (lf 58829979607107) (lf 1892455))) (node (node (node (lf 873787397950718084) (lf 68726792429645) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 93469629776035) (lf 12214902838) (lf 93469629776035) (lf 93469629776035)) (lf 105016045559979) (lf 679955)) (node (node (lf 1695919) (lf 811059) (lf 1695919) (lf 1695919)) (node (lf 97318121824421) (lf 17046757502) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751548590) (lf 120960977551514)) (node (node (lf 118209782210711) (lf 1144052860462039232) (lf 118209782210711) (lf 118209782210711)) (node (lf 3154468903) (lf 138549740404776) (lf 3154468903) (lf 3154468903)) (lf 98531217821735768159698950) (lf 9371954918371161129118)) (node (node (lf 10537361557) (lf 3178809) (lf 10537361557) (lf 10537361557)) (node (lf 34638307680295) (lf 125358687682646) (lf 34638307680295) (lf 34638307680295)) (lf 1053962173398221003) (lf 130857387475110))) (node (node (node (lf 1237127) (lf 9298240007368016167116) (lf 1237127) (lf 1237127)) (node (lf 125905424130211) (lf 15436128358) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 52232641470535)) (node (node (lf 1812127763) (lf 16712016089) (lf 1812127763) (lf 1812127763)) (node (lf 8560081976655523119240) (lf 14362484822) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12953526449) (lf 8389369933)) (node (node (lf 101715094462613) (lf 3293449) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040583343) (lf 102266795671606) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 15101304993)) (node (node (lf 4228112411) (lf 3227973) (lf 4228112411) (lf 4228112411)) (node (lf 104465886920854) (lf 126458870415456) (lf 104465886920854) (lf 104465886920854)) (lf 14832771277) (lf 128108608659625))) (node (node (node (lf 368669) (lf 140203907735787) (lf 368669) (lf 368669)) (node (lf 30239724216359) (lf 10201653272) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971885) (lf 118761685827734)) (node (node (lf 3557007381) (lf 2089087) (lf 3557007381) (lf 3557007381)) (node (lf 102816082649251) (lf 16912621692) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 7969822190145161560200) (lf 3227925) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691421747) (lf 119859250413626) (lf 3691421747) (lf 3691421747)) (lf 114912455614601) (lf 55531981545509)) (node (node (lf 1318945) (lf 3318163) (lf 1318945) (lf 1318945)) (node (lf 101717107974297) (lf 139653412798566) (lf 101717107974297) (lf 101717107974297)) (lf 14027448523) (lf 9150666052579048063144)))) (node (node (node (node (lf 548883) (lf 131407411765419) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 1106053) (lf 2617548835) (lf 2617548835)) (lf 34638710399027) (lf 132506252353743)) (node (node (lf 385055) (lf 16175194349) (lf 385055) (lf 385055)) (node (lf 6715398561535624495238) (lf 15301927012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691372703) (lf 423388948615282762)) (node (node (lf 84022336846697872777953286) (lf 17114603713) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12684992683) (lf 100066832859176) (lf 12684992683) (lf 12684992683)) (lf 1026932878448541828) (lf 140202833862863)) (node (node (lf 1286173) (lf 3309863) (lf 1286173) (lf 1286173)) (node (lf 270246767524986900) (lf 117661166649416) (lf 270246767524986900) (lf 270246767524986900)) (lf 113813212455107) (lf 495453140528414758))) (node (node (node (lf 303109) (lf 132507057873125) (lf 303109) (lf 303109)) (node (lf 55528088969251) (lf 1572997) (lf 55528088969251) (lf 55528088969251)) (lf 104466222637226) (lf 6107586627)) (node (node (lf 270353) (lf 2040037) (lf 270353) (lf 270353)) (node (lf 101716705222823) (lf 11275477032) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 53332555817037)) (node (node (lf 7896026205551422750854) (lf 3162371) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449468967) (lf 12886376500) (lf 7449468967) (lf 7449468967)) (lf 118211393167559) (lf 53332690051105)) (node (node (lf 12684894365) (lf 3309881) (lf 12684894365) (lf 12684894365)) (node (lf 279253966913945638) (lf 136353804124246) (lf 279253966913945638) (lf 279253966913945638)) (lf 7315497035) (lf 57731273498665))) (node (node (node (lf 40134926082057) (lf 1957999) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413531813) (lf 1966213) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187757) (lf 51682885648454)) (node (node (lf 10134659219) (lf 68726792364093) (lf 10134659219) (lf 10134659219)) (node (lf 1400875) (lf 15033573472) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 139103322218715)) (node (node (lf 119307817394327) (lf 3244301) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318524526761) (lf 119858981978166) (lf 97318524526761) (lf 97318524526761)) (lf 44535120453641) (lf 6778806339)) (node (node (lf 6375858207) (lf 3227975) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136309) (lf 138553498501216) (lf 66524279136309) (lf 66524279136309)) (lf 15906611405) (lf 136904835915977))) (node (node (node (lf 1286289) (lf 132507192058063) (lf 1286289) (lf 1286289)) (node (lf 56628003266595) (lf 12080701492) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808193998979228) (lf 136904298930391)) (node (node (lf 99516339626131) (lf 8523595838) (lf 99516339626131) (lf 99516339626131)) (node (lf 837765199746654370) (lf 98966247473176) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 69825498701903)) (node (node (lf 50031738707987) (lf 3227927) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959873587) (lf 128655343566906) (lf 3959873587) (lf 3959873587)) (lf 128107668906181) (lf 486445941139456068)) (node (node (lf 10625756950164884652048) (lf 3178861) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 136902151184567) (lf 139653681234026) (lf 136902151184567) (lf 136902151184567)) (lf 13893198023) (lf 1925227)))) (node (node (node (node (lf 1335429) (lf 129758144315562) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 1187973) (lf 2886000675) (lf 2886000675)) (lf 33539064487963) (lf 132506252353737)) (node (node (lf 1302673) (lf 16175177961) (lf 1302673) (lf 1302673)) (node (lf 8486322024707295297670) (lf 15704580202) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309487) (lf 423388398255423514)) (node (node (lf 100615582834835) (lf 16980517057) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992677) (lf 117659019165736) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 122610245099679)) (node (node (lf 6241361947) (lf 3260715) (lf 6241361947) (lf 6241361947)) (node (lf 12685090997) (lf 126457259802696) (lf 12685090997) (lf 12685090997)) (lf 129206375243971) (lf 131407277777095))) (node (node (node (lf 1351813) (lf 139104127639781) (lf 1351813) (lf 1351813)) (node (lf 55528357437477) (lf 14362386518) (lf 55528357437477) (lf 55528357437477)) (lf 104466155389082) (lf 5570600981)) (node (node (lf 1319057) (lf 1876149) (lf 1319057) (lf 1319057)) (node (lf 128104447402121) (lf 12215001142) (lf 128104447402121) (lf 128104447402121)) (lf 12953575613) (lf 6241869853)) (node (node (lf 18143619768329) (lf 3227907) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702695) (lf 123157382692916) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 53332622835744)) (node (node (lf 14832607389) (lf 3162431) (lf 14832607389) (lf 14832607389)) (node (lf 279253416822489110) (lf 125358956118106) (lf 279253416822489110) (lf 279253416822489110)) (lf 6241755205) (lf 66527500738633))) (node (node (node (lf 110512261243017) (lf 69826438324303) (lf 110512261243017) (lf 110512261243017)) (node (lf 6641602578041397330052) (lf 16912523388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665309) (lf 423386199232135190)) (node (node (lf 1220629) (lf 68726725247036) (lf 1220629) (lf 1220629)) (node (lf 10994520702001000833058) (lf 15436226662) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644342851) (lf 1135030266232520908)) (node (node (lf 119307817394325) (lf 3162383) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030849705) (lf 128655075131446) (lf 132503030849705) (lf 132503030849705)) (lf 468414498119122952) (lf 6913024035)) (node (node (lf 14966595743) (lf 3342667) (lf 14966595743) (lf 14966595743)) (node (lf 31339638497305) (lf 16107995236) (lf 31339638497305) (lf 31339638497305)) (lf 6376005711) (lf 132506789388489))) (node (node (node (lf 1417349) (lf 140203773485287) (lf 1417349) (lf 1417349)) (node (lf 88859811084653856798556166) (lf 12483354682) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 136903762043033)) (node (node (lf 810733704834072708) (lf 17114587327) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1053944579064422562) (lf 109961363914776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5167980613) (lf 69825364451407)) (node (node (lf 120407194837147) (lf 3244315) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840787) (lf 139650460008506) (lf 3959840787) (lf 3959840787)) (lf 7969930299079227113608) (lf 15906709733)) (node (node (lf 123705863954585) (lf 3342701) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288703145) (lf 138555109113976) (lf 106115288703145) (lf 106115288703145)) (lf 16040714439) (lf 59930565173323)))) (node (node (node (node (lf 1597575) (lf 59930565189709) (lf 1597575) (lf 1597575)) (node (lf 3615787041520735256611) (lf 11275378728) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 279256166205636634) (lf 8855446076609906933904)) (node (node (lf 1433735) (lf 16175145137) (lf 1433735) (lf 1433735)) (node (lf 3837174995301750325284) (lf 16644104312) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551866527) (lf 122610245001371)) (node (node (lf 118209782161559) (lf 16711950529) (lf 118209782161559) (lf 118209782161559)) (node (lf 1433647) (lf 126455112319016) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 140202699579551)) (node (node (lf 4093878293) (lf 3211569) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 138551887888456) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314800843) (lf 130857454854342))) (node (node (node (lf 188423) (lf 139104127639725) (lf 188423) (lf 188423)) (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860085) (lf 5503483924)) (node (node (lf 1543675923) (lf 2040025) (lf 1543675923) (lf 1543675923)) (node (lf 128104447385737) (lf 1573009) (lf 128104447385737) (lf 128104447385737)) (lf 12953559225) (lf 8389402717)) (node (node (lf 252219172996694024) (lf 3350935) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 12819226795) (lf 16107601972) (lf 12819226795) (lf 12819226795)) (lf 8486430125394151096454) (lf 15101321377)) (node (node (lf 2214846487) (lf 3309887) (lf 2214846487) (lf 2214846487)) (node (lf 104465954168998) (lf 136354072559706) (lf 104465954168998) (lf 104465954168998)) (lf 13758980293) (lf 13282196222757233557544))) (node (node (node (lf 237585) (lf 13503516619794991923246) (lf 237585) (lf 237585)) (node (lf 8412526040113757855876) (lf 1187847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557138589) (lf 122609976533143)) (node (node (lf 3556941843) (lf 2072765) (lf 3556941843) (lf 3556941843)) (node (lf 129204361732267) (lf 1966225) (lf 129204361732267) (lf 129204361732267)) (lf 5570650179) (lf 1826911)) (node (node (lf 7969714099905612644488) (lf 3293455) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607917) (lf 139650191573046) (lf 132504104607917) (lf 132504104607917)) (lf 119310502125765) (lf 1876069)) (node (node (lf 12819095703) (lf 3342673) (lf 12819095703) (lf 12819095703)) (node (lf 11511025036863824265240) (lf 128658296356966) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7449731147) (lf 136905372803241))) (node (node (node (lf 1679533) (lf 140203773485231) (lf 1679533) (lf 1679533)) (node (lf 127004935774371) (lf 13422878792) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 1117015867454570696)) (node (node (lf 47830433718291) (lf 17114833137) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315234859) (lf 125354526933016) (lf 7315234859) (lf 7315234859)) (lf 97926681079912863791333380) (lf 105784551419033653416149022)) (node (node (lf 102815008776339) (lf 3277089) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834789) (lf 15033958496) (lf 33538661834789) (lf 33538661834789)) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 123708011454621) (lf 3309935) (lf 123708011454621) (lf 123708011454621)) (lf 136902151184553) (lf 53331750412361) (lf 495455339820105802))))) (node (node (node (node (node (lf 155655) (lf 131407546245323) (lf 155655) (lf 155655)) (node (lf 8265006124671624741008) (lf 57349) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9150449853405433495704) (lf 132505178595533)) (node (node (lf 253959) (lf 8855513644349823500462) (lf 253959) (lf 253959)) (node (lf 127005338427555) (lf 15033171975) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 52233044189259)) (node (node (lf 47830836371475) (lf 17114800321) (lf 47830836371475) (lf 47830836371475)) (node (lf 7315365933) (lf 138548666662936) (lf 7315365933) (lf 7315365933)) (lf 918844288368394372) (lf 123710025162959)) (node (node (lf 981871590655615122) (lf 3227941) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339638464533) (lf 16644571256) (lf 31339638464533) (lf 31339638464533)) (lf 12175256455500821782594) (lf 61029808365639))) (node (node (node (lf 1089541) (lf 68726792429613) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 12482723845) (lf 1351717) (lf 1351717)) (lf 105016045559963) (lf 6107619411)) (node (node (lf 927837191354318982) (lf 679987) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716168335525) (lf 10200743953) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751548574) (lf 122060489179290)) (node (node (lf 6715326495144419672198) (lf 1144052859925168320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243499) (lf 139649252048936) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 9371954918370892693662)) (node (node (lf 12684861595) (lf 3211577) (lf 12684861595) (lf 12684861595)) (node (lf 34638307680279) (lf 126458199326806) (lf 34638307680279) (lf 34638307680279)) (lf 1679437) (lf 1908841))) (node (node (node (lf 1368199) (lf 9298240007368016167084) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 15704342533) (lf 99517413499043) (lf 99517413499043)) (lf 11658617006051033448476) (lf 52232641470487)) (node (node (lf 3422740499) (lf 16712016057) (lf 3422740499) (lf 3422740499)) (node (lf 8560118005452542083208) (lf 14630469649) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953526433) (lf 8389369885)) (node (node (lf 119307280507029) (lf 3326217) (lf 119307280507029) (lf 119307280507029)) (node (lf 8781505959783715651750) (lf 12886392886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 8302034753247350751392)) (node (node (lf 6375596059) (lf 3342661) (lf 6375596059) (lf 6375596059)) (node (lf 1515577) (lf 128657893703776) (lf 1515577) (lf 1515577)) (lf 15906513101) (lf 136905372803303))) (node (node (node (lf 630813) (lf 132507192090831) (lf 630813) (lf 630813)) (node (lf 56628003282983) (lf 11274616839) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 999917878962077846)) (node (node (lf 83417800140907063963435012) (lf 69826438225983) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 129204361715875) (lf 17046683665) (lf 129204361715875) (lf 129204361715875)) (lf 111063963566275) (lf 53332690001999)) (node (node (lf 1269787) (lf 3277077) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 123157785346106) (lf 3959857203) (lf 3959857203)) (lf 128107668906183) (lf 59930430971973)) (node (node (lf 53328528793625) (lf 3342687) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614297269) (lf 16108044394) (lf 136901614297269) (lf 136901614297269)) (lf 14027448519) (lf 9150634525732254580904)))) (node (node (node (node (lf 548899) (lf 130857723322570) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 139269) (lf 2885984291) (lf 2885984291)) (lf 34638710399019) (lf 123709085556937)) (node (node (lf 647199) (lf 16175194345) (lf 647199) (lf 647199)) (node (lf 8486285992611741450374) (lf 15435874311) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117047) (lf 423388948615282714)) (node (node (lf 84023517438318590189256710) (lf 16980582641) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15906218155) (lf 102265856147496) (lf 15906218155) (lf 15906218155)) (lf 1026932878649892996) (lf 140202833862815)) (node (node (lf 2214830107) (lf 3162411) (lf 2214830107) (lf 2214830107)) (node (lf 252230719546621972) (lf 119860189937736) (lf 252230719546621972) (lf 252230719546621972)) (lf 120410416455883) (lf 468430992672604198))) (node (node (node (lf 565253) (lf 139104396091627) (lf 565253) (lf 565253)) (node (lf 29140078338083) (lf 13422362629) (lf 29140078338083) (lf 29140078338083)) (lf 104466222637210) (lf 6107586579)) (node (node (lf 401425) (lf 2039989) (lf 401425) (lf 401425)) (node (lf 97318121824393) (lf 12080021521) (lf 97318121824393) (lf 97318121824393)) (lf 106115691421881) (lf 68725987057755)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 7449600047) (lf 109963242962996) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 53332622934096)) (node (node (lf 14832378013) (lf 3178813) (lf 14832378013) (lf 14832378013)) (node (lf 279253966913945622) (lf 138552827412566) (lf 279253966913945622) (lf 279253966913945622)) (lf 5436448837) (lf 66527500755017))) (node (node (node (lf 79790579942186610048679940) (lf 69826438324327) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905692598437) (lf 16643981317) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187741) (lf 51682885648406)) (node (node (lf 10403094675) (lf 8389492828) (lf 10403094675) (lf 10403094675)) (node (lf 58827026554915) (lf 15301640209) (lf 58827026554915) (lf 58827026554915)) (lf 4765294659) (lf 123709890977949)) (node (node (lf 101715094462601) (lf 3260685) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783085) (lf 123157516910646) (lf 106114751783085) (lf 106114751783085)) (lf 44535120437257) (lf 6778806307)) (node (node (lf 10805829787) (lf 3342663) (lf 10805829787) (lf 10805829787)) (node (lf 31339772715033) (lf 139653010145376) (lf 31339772715033) (lf 31339772715033)) (lf 8707854109071898132676) (lf 136904835915945))) (node (node (node (lf 1417361) (lf 132507192058031) (lf 1417361) (lf 1417361)) (node (lf 56628540137507) (lf 12214255623) (lf 56628540137507) (lf 56628540137507)) (lf 1564735) (lf 123709622509721)) (node (node (lf 99516339658901) (lf 69826371108926) (lf 99516339658901) (lf 99516339658901)) (node (lf 1053937981860438178) (lf 100065759117336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5167947843) (lf 69825498701855)) (node (node (lf 10404224882845128286226) (lf 3277079) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691405347) (lf 16107651130) (lf 3691405347) (lf 3691405347)) (lf 128106595131529) (lf 486445941139456036)) (node (node (lf 88521357631641) (lf 3195245) (lf 88521357631641) (lf 88521357631641)) (node (lf 101717107875993) (lf 16644964472) (lf 101717107875993) (lf 101717107875993)) (lf 14966972619) (lf 61030211084387)))) (node (node (node (node (lf 1597573) (lf 130857655943338) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 10200743941) (lf 3422871587) (lf 3422871587)) (lf 34638576115755) (lf 8265082710607389065360)) (node (node (lf 1433745) (lf 16175177937) (lf 1433745) (lf 1433745)) (node (lf 1384489) (lf 1966087) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 122610379350219)) (node (node (lf 118207768879251) (lf 16980385985) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906218149) (lf 119858042454056) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 2214830101) (lf 3309867) (lf 2214830101) (lf 2214830101)) (node (lf 103915996881045) (lf 128656283091016) (lf 103915996881045) (lf 103915996881045)) (lf 129207314784459) (lf 131407277777063))) (node (node (node (lf 1613957) (lf 130307900350669) (lf 1613957) (lf 1613957)) (node (lf 55528894308389) (lf 14630469637) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 6241689621)) (node (node (lf 1450129) (lf 138555109966004) (lf 1450129) (lf 1450129)) (node (lf 101716705222821) (lf 12482723857) (lf 101716705222821) (lf 101716705222821)) (lf 12953575609) (lf 68725718605901)) (node (node (lf 18143619751945) (lf 3260675) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819243183) (lf 125356405981236) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 53332488618016)) (node (node (lf 8117414157133615939732) (lf 3211583) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015777091735) (lf 126458467762266) (lf 105015777091735) (lf 105015777091735)) (lf 7315497029) (lf 66527500738601))) (node (node (node (lf 6198790635083801870468) (lf 69826438324271) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 17046683653) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021037) (lf 122610110881991)) (node (node (lf 29138736029715) (lf 68726725247036) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994736874783114616866) (lf 15704342545) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033746499) (lf 1135030266232520860)) (node (node (lf 119307280490633) (lf 3211535) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607919) (lf 16107618358) (lf 132504104607919) (lf 132504104607919)) (lf 468418346611163144) (lf 7181459523)) (node (node (lf 10671579287) (lf 3178833) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119913) (lf 136354743648356) (lf 66524279119913) (lf 66524279119913)) (lf 7449747535) (lf 132506789388457))) (node (node (node (lf 1679493) (lf 131407411994831) (lf 1679493) (lf 1679493)) (node (lf 88859811120685952352403462) (lf 1572871) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 123709622395033)) (node (node (lf 810733705035423876) (lf 140203773386943) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1417261) (lf 117657945423896) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 69825364451359)) (node (node (lf 102814874558611) (lf 3277083) (lf 102814874558611) (lf 102814874558611)) (node (lf 92484965266054652776169490) (lf 13423345736) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 123708011454623) (lf 3162479) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288703129) (lf 139654620758136) (lf 106115288703129) (lf 106115288703129)) (lf 16040845519) (lf 59930565173291)))) (node (node (node (node (lf 1335443) (lf 59930565189677) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 12080021509) (lf 11208532131) (lf 11208532131)) (lf 279256166205571098) (lf 712787)) (node (node (lf 1695879) (lf 132506789224625) (lf 1695879) (lf 1695879)) (node (lf 3837174991453258285064) (lf 16912449543) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200551833775) (lf 122060556427466)) (node (node (lf 100615985488019) (lf 16175079617) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719399) (lf 128654135607336) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 9371954918371161194702)) (node (node (lf 6241361941) (lf 3309873) (lf 6241361941) (lf 6241361941)) (node (lf 1499191) (lf 139651399532616) (lf 1499191) (lf 1499191)) (lf 129207314768067) (lf 130857454854310))) (node (node (node (lf 319495) (lf 139104396091621) (lf 319495) (lf 319495)) (node (lf 88255274414894044026257412) (lf 15301640197) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723570860077) (lf 50583038361620)) (node (node (lf 1812111379) (lf 2039993) (lf 1812111379) (lf 1812111379)) (node (lf 128105521225897) (lf 13422362641) (lf 128105521225897) (lf 128105521225897)) (lf 106115557105825) (lf 6510321693)) (node (node (lf 252219172996677640) (lf 3178761) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 16040452267) (lf 136351522422836) (lf 16040452267) (lf 16040452267)) (lf 8486466154191170060422) (lf 15101305049)) (node (node (lf 4228128799) (lf 3350935) (lf 4228128799) (lf 4228128799)) (node (lf 104465954168982) (lf 138553095848026) (lf 104465954168982) (lf 104465954168982)) (lf 14832738507) (lf 132506789404901))) (node (node (node (lf 368657) (lf 13503584176538449985582) (lf 368657) (lf 368657)) (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 139101174472885) (lf 122060287959238)) (node (node (lf 29139004497941) (lf 16980484317) (lf 29139004497941) (lf 29139004497941)) (node (lf 102815948431523) (lf 16643981329) (lf 102815948431523) (lf 102815948431523)) (lf 3615931174303144902723) (lf 53332690034775)) (node (node (lf 7969822190145161576596) (lf 3326223) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132504104607913) (lf 12886425658) (lf 132504104607913) (lf 132504104607913)) (lf 128106595147973) (lf 59930430972003)) (node (node (lf 14966579351) (lf 3342685) (lf 14966579351) (lf 14966579351)) (node (lf 11511308765289750265880) (lf 16108011622) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6375989319) (lf 132506789159081))) (node (node (node (lf 918828892453732484) (lf 140203773452495) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 100617059377319) (lf 14362001415) (lf 100617059377319) (lf 100617059377319)) (lf 11732412989545260630046) (lf 1117015867454570648)) (node (node (lf 30238650343447) (lf 17114833121) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288703013) (lf 126454038577176) (lf 3288703013) (lf 3288703013)) (lf 112713432342723) (lf 123710025195735)) (node (node (lf 120407194820755) (lf 3293473) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834773) (lf 15302393956) (lf 33538661834773) (lf 33538661834773)) (lf 1663051) (lf 15906676901)) (node (node (lf 123708011454617) (lf 3342703) (lf 123708011454617) (lf 123708011454617)) (lf 136902151184537) (lf 53331750395977) (lf 495455339820105770))))) (node (node (node (node (node (lf 286727) (lf 131407546245291) (lf 286727) (lf 286727)) (node (lf 8265006124671490523280) (lf 1105925) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9150449853405299277976) (lf 123709085573321)) (node (node (lf 385031) (lf 9372026984762365821102) (lf 385031) (lf 385031)) (node (lf 127005875298467) (lf 15033491552) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117051) (lf 52233044189211)) (node (node (lf 47832446984211) (lf 17114734817) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686315) (lf 139648178307096) (lf 11879686315) (lf 11879686315)) (lf 8412634141899923931268) (lf 140202833862871)) (node (node (lf 981886983952629915) (lf 3309861) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538661720085) (lf 16913006716) (lf 33538661720085) (lf 33538661720085)) (lf 12175328513094859710530) (lf 61029808136231))) (node (node (node (lf 73733) (lf 13429720636300764741676) (lf 73733) (lf 73733)) (node (lf 24741763391523) (lf 12483338298) (lf 24741763391523) (lf 24741763391523)) (lf 103916399583387) (lf 5839151171)) (node (node (lf 1187857) (lf 6577340466) (lf 1187857) (lf 1187857)) (node (lf 92919941079177) (lf 10201735192) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751483038) (lf 1810525)) (node (node (lf 7895918115861830975622) (lf 1144050660901912768) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449468971) (lf 100067638165556) (lf 7449468971) (lf 7449468971)) (lf 118210990497987) (lf 1843297)) (node (node (lf 14832345243) (lf 3227961) (lf 14832345243) (lf 14832345243)) (node (lf 30239992635415) (lf 128657222615126) (lf 30239992635415) (lf 30239992635415)) (lf 5167996997) (lf 66527500755045))) (node (node (node (lf 1630343) (lf 9298226494919463764140) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 15704563818) (lf 125905692565667) (lf 125905692565667)) (lf 11658900734477227884572) (lf 47834326425623)) (node (node (lf 5570224147) (lf 16711884985) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034123400) (lf 14630920282) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12953460897) (lf 105181121531399715726917660)) (node (node (lf 88520954929289) (lf 3178765) (lf 88520954929289) (lf 88520954929289)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 6913040483)) (node (node (lf 4228112407) (lf 3162439) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813353) (lf 16107962464) (lf 31339772813353) (lf 31339772813353)) (lf 14832738501) (lf 132506789404873))) (node (node (node (lf 630829) (lf 132507192090799) (lf 630829) (lf 630829)) (node (lf 56628540153895) (lf 11275395112) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808194401697964) (lf 122060220711062)) (node (node (lf 86321931657363) (lf 8523726942) (lf 86321931657363) (lf 86321931657363)) (node (lf 129205167055019) (lf 17046839422) (lf 129205167055019) (lf 129205167055019)) (lf 1613893) (lf 69825498701911)) (node (node (lf 50031738724379) (lf 3162391) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187619) (lf 125356808634426) (lf 3557187619) (lf 3557187619)) (lf 128106595147913) (lf 59930430971941)) (node (node (lf 53328528777241) (lf 3309923) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288719529) (lf 136355146301546) (lf 106115288719529) (lf 106115288719529)) (lf 14966989007) (lf 9150666052579047833768)))) (node (node (node (node (lf 9518817198302440767492) (lf 130857723322538) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422855203) (lf 1187845) (lf 3422855203) (lf 3422855203)) (lf 34638710399003) (lf 132505178579145)) (node (node (lf 647215) (lf 132507192074417) (lf 647215) (lf 647215)) (node (lf 8486322021408760414342) (lf 15436144742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200686117039) (lf 423388948615217178)) (node (node (lf 84023517546408279781031942) (lf 16980582593) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686309) (lf 12886278184) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 122610245099727)) (node (node (lf 1946378261) (lf 3195179) (lf 1946378261) (lf 1946378261)) (node (lf 270245118056103956) (lf 123158724870216) (lf 270245118056103956) (lf 270245118056103956)) (lf 129206509478091) (lf 495453140528185382))) (node (node (node (lf 1122437) (lf 132507057873101) (lf 1122437) (lf 1122437)) (node (lf 55528894275619) (lf 13422862408) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844155546) (lf 6241804357)) (node (node (lf 663569) (lf 2072805) (lf 663569) (lf 663569)) (node (lf 128104984289447) (lf 12080783412) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421873) (lf 6241869901)) (node (node (lf 18143619768341) (lf 3195139) (lf 18143619768341) (lf 18143619768341)) (node (lf 4058562945784431853606) (lf 117659824472116) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 127008023060679) (lf 53332622934048)) (node (node (lf 12684861589) (lf 3277117) (lf 12684861589) (lf 12684861589)) (node (lf 252231819058266134) (lf 139652339056726) (lf 252231819058266134) (lf 252231819058266134)) (lf 6241787981) (lf 66527500754985))) (node (node (node (lf 79791760533807327459983364) (lf 61030076833871) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229469349) (lf 16644087928) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472891) (lf 47834259308566)) (node (node (lf 10403111059) (lf 8389492796) (lf 10403111059) (lf 10403111059)) (node (lf 58827831894059) (lf 15302008932) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 119309428007063) (lf 3293453) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849709) (lf 125356540198966) (lf 132503030849709) (lf 132503030849709)) (lf 57729259970569) (lf 7181492323)) (node (node (lf 10805829783) (lf 3162443) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136297) (lf 126459138850916) (lf 66524279136297) (lf 66524279136297)) (lf 1695823) (lf 128108608430249))) (node (node (node (lf 1679505) (lf 140203907735759) (lf 1679505) (lf 1679505)) (node (lf 56628540203047) (lf 12214919222) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 136903762043081)) (node (node (lf 702645114753925252) (lf 17114718431) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1053944579064430763) (lf 102264782405656) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505150531) (lf 69825364451415)) (node (node (lf 10404368998033204142098) (lf 3162395) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405331) (lf 136351925076026) (lf 3691405331) (lf 3691405331)) (lf 128107668971721) (lf 468429893160960036)) (node (node (lf 106113677910173) (lf 3244397) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614297257) (lf 16913399932) (lf 136901614297257) (lf 136901614297257)) (lf 16040714443) (lf 61030211084363)))) (node (node (node (node (lf 1204359) (lf 1941613) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 10201636888) (lf 6644097059) (lf 6644097059)) (lf 34638576115739) (lf 8855378520966094717072)) (node (node (lf 1695889) (lf 16175177905) (lf 1695889) (lf 1695889)) (node (lf 22542605918217) (lf 1966215) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866551) (lf 122610379350171)) (node (node (lf 100615985504407) (lf 16712081633) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906349229) (lf 123156577386536) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 140202699612319)) (node (node (lf 4093911069) (lf 3326251) (lf 4093911069) (lf 4093911069)) (node (lf 12685058197) (lf 16107765832) (lf 12685058197) (lf 12685058197)) (lf 120410416439491) (lf 128108608413863))) (node (node (node (lf 1105927) (lf 130307900350637) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 14630821978) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504365) (lf 6174687300)) (node (node (lf 1712273) (lf 2039929) (lf 1712273) (lf 1712273)) (node (lf 97318121808009) (lf 12483436602) (lf 97318121808009) (lf 97318121808009)) (lf 12953575601) (lf 68725718605853)) (node (node (lf 252219172996694036) (lf 3293443) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 16040468655) (lf 126455917625396) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 15101321437)) (node (node (lf 1302559) (lf 3244351) (lf 1302559) (lf 1302559)) (node (lf 101717107859607) (lf 128657491050586) (lf 101717107859607) (lf 101717107859607)) (lf 7315628109) (lf 57731139051561))) (node (node (node (lf 7379382255801213173892) (lf 69826438291535) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526037914533249156) (lf 17046741118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021021) (lf 122610110881943)) (node (node (lf 1677893651) (lf 2072813) (lf 1677893651) (lf 1677893651)) (node (lf 10994736881380318609451) (lf 15704662122) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5570617411) (lf 1135028616763637916)) (node (node (lf 119309428007061) (lf 3244303) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751766697) (lf 136351656640566) (lf 106114751766697) (lf 106114751766697)) (lf 468418346611146760) (lf 7181459491)) (node (node (lf 12819095707) (lf 3211601) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119897) (lf 138553766936676) (lf 66524279119897) (lf 66524279119897)) (lf 5302214727) (lf 128108474212521))) (node (node (node (lf 1417373) (lf 131407411994799) (lf 1417373) (lf 1417373)) (node (lf 96218610196643) (lf 1572999) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 136904298930329)) (node (node (lf 1237015) (lf 140203706269886) (lf 1237015) (lf 1237015)) (node (lf 3020251173) (lf 119856968712216) (lf 3020251173) (lf 3020251173)) (lf 6778593349) (lf 69825364418639)) (node (node (lf 120407060603027) (lf 3178785) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482805) (lf 14362869846) (lf 1482805) (lf 1482805)) (lf 8560262138234951729288) (lf 15638241477)) (node (node (lf 106113677893785) (lf 3211631) (lf 106113677893785) (lf 106113677893785)) (node (lf 101716973658265) (lf 139654889193596) (lf 101716973658265) (lf 101716973658265)) (lf 8781650092566125297862) (lf 59930564976683)))) (node (node (node (node (lf 1597587) (lf 68726792478797) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 12080685108) (lf 11476967587) (lf 11476967587)) (lf 270248416591036442) (lf 745555)) (node (node (lf 1433759) (lf 8892402629997261095088) (lf 1433759) (lf 1433759)) (node (lf 3837174995301750325256) (lf 16912539772) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200551833759) (lf 999920078253801626)) (node (node (lf 118208171532435) (lf 1144052860462170336) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228259887) (lf 16107503656) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 8265145767599913156766)) (node (node (lf 6241624093) (lf 3162419) (lf 6241624093) (lf 6241624093)) (node (lf 34638441930791) (lf 119861129461846) (lf 34638441930791) (lf 34638441930791)) (lf 981897982156300482) (lf 1071984270166769830))) (node (node (node (lf 581639) (lf 132507057823949) (lf 581639) (lf 581639)) (node (lf 95119098552483) (lf 15301910628) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860061) (lf 6174572564)) (node (node (lf 3422724115) (lf 16712016089) (lf 3422724115) (lf 3422724115)) (node (lf 6789194545579406164104) (lf 13422960712) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953559217) (lf 68725987057741)) (node (node (lf 88520954929301) (lf 3211529) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819226791) (lf 138550545711156) (lf 12819226791) (lf 12819226791)) (lf 8486466157489772093574) (lf 123709890961569)) (node (node (lf 6375612447) (lf 3178821) (lf 6375612447) (lf 6375612447)) (node (lf 101167352037526) (lf 139652607492186) (lf 101167352037526) (lf 101167352037526)) (lf 15906480331) (lf 136904835916005))) (node (node (node (lf 237573) (lf 13503584176538181550126) (lf 237573) (lf 237573)) (node (lf 30239321546787) (lf 1187975) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472877) (lf 999917878962077846)) (node (node (lf 1946361877) (lf 16980484317) (lf 1946361877) (lf 1946361877)) (node (lf 129204227498147) (lf 16644186232) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 53332690034767)) (node (node (lf 7969822186296669536392) (lf 3178773) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7084346957107568115856) (lf 109963645616186) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 110514274869385) (lf 59930162520133)) (node (node (lf 14966841503) (lf 3244383) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719541) (lf 136354877866086) (lf 106115288719541) (lf 106115288719541)) (lf 7449731143) (lf 136904835670185))) (node (node (node (lf 253969) (lf 140203773452463) (lf 253969) (lf 253969)) (node (lf 127005338443943) (lf 14362402902) (lf 127005338443943) (lf 127005338443943)) (lf 11732696719070832476190) (lf 1117012018962432152)) (node (node (lf 47830836387863) (lf 17114833089) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315267629) (lf 128653061865496) (lf 7315267629) (lf 7315267629)) (lf 125907571876035) (lf 123710025195727)) (node (node (lf 120409073901723) (lf 3326241) (lf 120409073901723) (lf 120409073901723)) (node (lf 29140480991253) (lf 15436611686) (lf 29140480991253) (lf 29140480991253)) (lf 58829979623499) (lf 15369543845)) (node (node (lf 7084274890716363292816) (lf 3252619) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 136901614182553) (lf 12396576851988690042896) (lf 495455339819909162))))) (node (node (node (node (node (lf 286739) (lf 130307900137643) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 1089543) (lf 1335331) (lf 1335331)) (lf 1531963) (lf 132505178595529)) (node (node (lf 647175) (lf 9372026984762097385646) (lf 647175) (lf 647175)) (node (lf 127005875364007) (lf 15301640199) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372719) (lf 51133398278171)) (node (node (lf 47832447049751) (lf 17114734785) (lf 47832447049751) (lf 47832447049751)) (node (lf 11611234469) (lf 98967321215016) (lf 11611234469) (lf 11611234469)) (lf 1026930679425286276) (lf 123710025162911)) (node (node (lf 981886983952621714) (lf 3227943) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 270246767524986916) (lf 17047224446) (lf 270246767524986916) (lf 270246767524986916)) (lf 12175328519692063703115) (lf 495453140528414790))) (node (node (node (lf 172037) (lf 13429788191944845393964) (lf 172037) (lf 172037)) (node (lf 29139809902627) (lf 1572869) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 5839151123)) (node (node (lf 139273) (lf 2072825) (lf 139273) (lf 139273)) (node (lf 128104447402149) (lf 11274616849) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588483047582) (lf 6510321755)) (node (node (lf 7896026205551489900678) (lf 1135043461647171776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 53332690051153)) (node (node (lf 10805813397) (lf 3277113) (lf 10805813397) (lf 10805813397)) (node (lf 34638307581975) (lf 16107880534) (lf 34638307581975) (lf 34638307581975)) (lf 6241755211) (lf 57731273498697))) (node (node (node (lf 1122313) (lf 9298240007367613317292) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 1966085) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187765) (lf 52232641372183)) (node (node (lf 5570256915) (lf 2072701) (lf 5570256915) (lf 5570256915)) (node (lf 8560118009301034107016) (lf 15033171985) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7121298999747529801888) (lf 123709890977997)) (node (node (lf 101715631349911) (lf 3195149) (lf 101715631349911) (lf 101715631349911)) (node (lf 1369121227842879504) (lf 117659958689846) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 57729796874311) (lf 7181475939)) (node (node (lf 6375596055) (lf 3211591) (lf 6375596055) (lf 6375596055)) (node (lf 31339772813337) (lf 136354475212896) (lf 31339772813337) (lf 31339772813337)) (lf 15906480325) (lf 132506789404841))) (node (node (node (lf 9887797121271134814212) (lf 140203907735783) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 30239724199971) (lf 12080021511) (lf 30239724199971) (lf 30239724199971)) (lf 9298023808194401697948) (lf 123709622509769)) (node (node (lf 99516071190675) (lf 8523726910) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167022243) (lf 92369177608216) (lf 129205167022243) (lf 129205167022243)) (lf 4899512387) (lf 53332690001951)) (node (node (lf 50031738740763) (lf 3211543) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187603) (lf 126456320278586) (lf 3557187603) (lf 3557187603)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 10625473221738958618640) (lf 3260777) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115288719513) (lf 138554169589866) (lf 106115288719513) (lf 106115288719513)) (lf 16040730831) (lf 9150666052578913616040)))) (node (node (node (node (lf 1204357) (lf 1071986469458493610) (lf 1204357) (lf 1204357)) (node (lf 6644080675) (lf 1089553) (lf 6644080675) (lf 6644080675)) (lf 33539064487979) (lf 132506252353741)) (node (node (lf 9961593105864873607174) (lf 16175194321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8486322024707362447494) (lf 15704342535) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117023) (lf 414381199000682522)) (node (node (lf 87421443301523) (lf 16980517089) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685025453) (lf 109962437656616) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 4093878299) (lf 3244331) (lf 4093878299) (lf 4093878299)) (node (lf 270246767524872212) (lf 125357748158536) (lf 270246767524872212) (lf 270246767524872212)) (lf 120410282221763) (lf 495452590436827174))) (node (node (node (lf 1220741) (lf 132507057873069) (lf 1220741) (lf 1220741)) (node (lf 29140078370853) (lf 14362001413) (lf 29140078370853) (lf 29140078370853)) (lf 103366643761306) (lf 6241804309)) (node (node (lf 1187977) (lf 2072757) (lf 1187977) (lf 1187977)) (node (lf 128105521160359) (lf 12214255633) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421857) (lf 8389369947)) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702699) (lf 119858847760436) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 436900847076114464)) (node (node (lf 14832345237) (lf 3309885) (lf 14832345237) (lf 14832345237)) (node (lf 279253966913847318) (lf 123159932829786) (lf 279253966913847318) (lf 279253966913847318)) (lf 7315529805) (lf 57731273269289))) (node (node (node (lf 79791760605864921497911300) (lf 61030076833839) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 16912449541) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665325) (lf 51682885550102)) (node (node (lf 84672462880915) (lf 8389361724) (lf 84672462880915) (lf 84672462880915)) (node (lf 58827831861283) (lf 15435874321) (lf 58827831861283) (lf 58827831861283)) (lf 5570601027) (lf 139103053766813)) (node (node (lf 88520954912905) (lf 3326221) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783081) (lf 126456051843126) (lf 106114751783081) (lf 106114751783081)) (lf 468418346611163204) (lf 6913024067)) (node (node (lf 12819112095) (lf 3195211) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136281) (lf 128658162139236) (lf 66524279136281) (lf 66524279136281)) (lf 5436465223) (lf 136905372803301))) (node (node (node (lf 1286277) (lf 140203907735727) (lf 1286277) (lf 1286277)) (node (lf 88858040197222780681601030) (lf 12482723847) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148511) (lf 119311441666201)) (node (node (lf 810731505810817156) (lf 17114718399) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1053944578930204834) (lf 12886147096) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6778560579) (lf 52232909938719)) (node (node (lf 102815008792731) (lf 3195163) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840803) (lf 138550948364346) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769540) (lf 486445941139210276)) (node (node (lf 106113677910169) (lf 3309933) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614297241) (lf 17047617662) (lf 136901614297241) (lf 136901614297241)) (lf 14966972615) (lf 61030211084331)))) (node (node (node (node (lf 1335431) (lf 68726792478821) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 11274616837) (lf 6644129827) (lf 6644129827)) (lf 279256166205636650) (lf 8855446076609906966672)) (node (node (lf 1302663) (lf 16175145169) (lf 1302663) (lf 1302663)) (node (lf 2066251531580122365960) (lf 16643981319) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 140200551866543) (lf 121510733373595)) (node (node (lf 118208171548823) (lf 16712081601) (lf 118208171548823) (lf 118208171548823)) (node (lf 8707709976289488486564) (lf 125355600674856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 140202699579599)) (node (node (lf 6241394717) (lf 3178801) (lf 6241394717) (lf 6241394717)) (node (lf 12148056213) (lf 136352864600136) (lf 12148056213) (lf 12148056213)) (lf 129206509461699) (lf 131407143297191))) (node (node (node (lf 73735) (lf 139104127639757) (lf 73735) (lf 73735)) (node (lf 88253503491431971867082756) (lf 15033171973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 33539064504349) (lf 6174687252)) (node (node (lf 1204243) (lf 2040041) (lf 1204243) (lf 1204243)) (node (lf 128104984289445) (lf 1572881) (lf 128104984289445) (lf 128104984289445)) (lf 12953575585) (lf 6510321741)) (node (node (lf 252215324504653832) (lf 3326211) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 11745452199) (lf 128654940913716) (lf 11745452199) (lf 11745452199)) (lf 7896134315035445444742) (lf 15101321425)) (node (node (lf 2214846491) (lf 3277119) (lf 2214846491) (lf 2214846491)) (node (lf 105015642742935) (lf 16107913306) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 66527500509225))) (node (node (node (lf 7379454313395251101828) (lf 69826438291503) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526040113556504708) (lf 139271) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557138605) (lf 119311441649815)) (node (node (lf 1946329107) (lf 2072797) (lf 1946329107) (lf 1946329107)) (node (lf 102816082665643) (lf 1966097) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 1135030266232406172)) (node (node (lf 6789122479188201341064) (lf 3260687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030833321) (lf 138550679928886) (lf 132503030833321) (lf 132503030833321)) (lf 114912455614661) (lf 106993846205060452603936802)) (node (node (lf 14966579355) (lf 3293521) (lf 14966579355) (lf 14966579355)) (node (lf 66524279021593) (lf 139653278580836) (lf 66524279021593) (lf 66524279021593)) (lf 6375989323) (lf 136905372803273))) (node (node (node (lf 1679517) (lf 140203773485263) (lf 1679517) (lf 1679517)) (node (lf 100616656707747) (lf 13422362631) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 136903761928345)) (node (node (lf 30238247673875) (lf 17114833145) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094009387) (lf 123155503644696) (lf 4094009387) (lf 4094009387)) (lf 6778626117) (lf 69825364418591)) (node (node (lf 120409073885339) (lf 3211553) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638579221) (lf 14631305306) (lf 31339638579221) (lf 31339638579221)) (lf 8560262142083443769480) (lf 15638241445)) (node (node (lf 123705863938201) (lf 3285391) (lf 123705863938201) (lf 123705863938201)) (lf 106115288604825) (lf 1712209) (lf 61030076801067)))) (node (node (node (node (lf 1597603) (lf 68726792478765) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 12214255621) (lf 11476983971) (lf 11476983971)) (lf 279255615845777434) (lf 680003)) (node (node (lf 1695903) (lf 811091) (lf 1695903) (lf 1695903)) (node (lf 3837174995301750308872) (lf 17046683655) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 7084410014100092207262) (lf 122060556427418)) (node (node (lf 118209782145171) (lf 1144052860462170304) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449485359) (lf 136350717116456) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 9371954918371161194654)) (node (node (lf 10805813403) (lf 3195187) (lf 10805813403) (lf 10805813403)) (node (lf 34638441930775) (lf 123159664394326) (lf 34638441930775) (lf 34638441930775)) (lf 1053955576194228418) (lf 127558852591782))) (node (node (node (lf 1122439) (lf 132507057823917) (lf 1122439) (lf 1122439)) (node (lf 99517145063587) (lf 15435874309) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 1761367)) (node (node (lf 5570207763) (lf 16712016057) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034123428) (lf 14362001425) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12953559201) (lf 68725987057693)) (node (node (lf 84122774184073) (lf 3227913) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040452263) (lf 139650057355316) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 15101305041)) (node (node (lf 2080595991) (lf 3195205) (lf 2080595991) (lf 2080595991)) (node (lf 855785096552431766) (lf 125359358771296) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432133) (lf 128108608659657))) (node (node (node (lf 368645) (lf 132507192090855) (lf 368645) (lf 368645)) (node (lf 56627600613411) (lf 10200743943) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472861) (lf 122060287959190)) (node (node (lf 3556974613) (lf 16980353213) (lf 3556974613) (lf 3556974613)) (node (lf 129205167038635) (lf 16912449553) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 69825498701915)) (node (node (lf 7969822190145161576584) (lf 3195157) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855234388183685070992) (lf 117660227125306) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311039013063) (lf 59930162520101)) (node (node (lf 8191210140627843104918) (lf 3277151) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 138553901154406) (lf 101717107974313) (lf 101717107974313)) (lf 7449862223) (lf 9150666052579048063176))) (node (node (node (lf 385041) (lf 9372026984762366017742) (lf 385041) (lf 385041)) (node (lf 127005875314855) (lf 14630469639) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405495) (lf 1117015867454455960)) (node (node (lf 47832447000599) (lf 17114800369) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009381) (lf 16107372568) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 140202833862875)) (node (node (lf 120409073868947) (lf 3178789) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538930286629) (lf 15705047146) (lf 33538930286629) (lf 33538930286629)) (lf 58829979639883) (lf 1062977070777794724)) (node (node (lf 8264866511433774596240) (lf 3187075) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9150449853405433594024) (lf 12396644407632502292496) (lf 486447590205374506))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c0af4d838232057a6c0c61b1a3135fe07f864a9afb212444e4d7b8c3618d26bcc8490f0d35de23588e89aeb1ec462a4d738c3618da698c0b3015e0f0c1e78d309ae30a143d04d6f850a1e7a6b6c59f0d3526564ca8ad89ad7167c3514d69816602bc3d187b3058e2aa26b3c59f0d41359642587869ac72b946b0c6e511c9357e48b8ad89abb0da41d54d5b8a2e1e2a6acc0b3015e09fc15e4d5790961e226aac4f30ed1354e3128c2a9aa3205c4664d4f84ca1e2a6a6c61f0c4230926a5c747103213dc3b44d4986d222926a3c91115c124b6500892c9a7b0f0c69e4c2d985a023a4cac911157124e64ca85831272274269ec3ad06c234f26a2c3610755350e40087fb0b52160a6a0cae5120e2ae269fc0db0711324e06f8c929a7b2ab41f88ab8925724ac55c4d3b8f9a1e6269cc27f078125164a28066925724ac695c91115b1345e05980b107860f24263847f156124ae6918ac91a2e2b5457086b91a5624ac55e8ab91a662b944588aad016a02cc04a809300da01ac46588cf102a10cc21c8ad9156a1f4444e884911ce239423586d90dbe10a456282eb0d36007c2cf4d378866233a69ac439119d34ce4838ad892572b2445488b1155a283405285410cfe232c4678815103a207c219844115722b64033894512562544699890715c934ce05a80b31a662124425889d0f762b42699ca59016602c405288e711ca11ac0e486e9098e023c1f38477156134c6162827f156134be30d8d2d81be18da695cae115aa2b3440b8d299a462b24693c6b9119534963d88d129a472ae448d8ad89a43239c68fc46b0851347640b8d129a3713942b94c2b925630aa68cc5170c91345e03680690e761b5a68ac0df0711344e27a87689a23023c42c895913c227e24e6c9ff1399119e26f85b90a111196233807508c9343e1f28d0d84fe0b1222ec45f08b9342e43582830f3534261f283b899cf14d46734d078b8a140a682c5331a0a1e64332886b10d204840514d05803e14cc3cc879f10d60a22681c5c50a1134061e88cff809204ea67ec6a30d36199406686cf030133ee32f855f0cc930ce3678c3299f30fdc0fd815e99ef14ac3cc4cf58f8a1e6a679c23f19e309d41614cef8a521982676c277077933ae3818ce98a52198a673c8690f3133963e3889c99c7096c3d04ce18db61cb266fc50d0f4133762388c9c99b3290c40b8a3a99af32545174cc99992292a663ca3f18e228ea659c08f08f6255c4fb89b698fb096c3c6405d992a0172639c5170f0d01766648a4b00ba0f540158029004e333c1c549658052009c663405d9992292c63e8a1f144e03d450d83dd077a01741eb8a1704fe28fc6598c7118e5017663e8a1f144e03d450d8c7f0916294c235805d1416009c0128001140623a409d81c719ae04340f4896513fe25d2656c5d1195931f650d8a2f18fa22bc5274c7d944e31f45298909191e28da63eca1b144e31f451b891b148d31f64708025004e332452583cf0276078446380290e4a247466b88e911ca11ac1d384711092288c2238cdb142e31f414d8cd9147e1e8c3cc4cdb87e20d6c2634cd98052009463e829b147e1edc2968a2a99af00ac01387290c7933564f1895b811e24e44ad4cd388721062668c17f0d45333e4518638999b137429c4ccb90aa2392664ca271232243451b8a4f191f00ac0138c8e998f0d841c54cc582fe10c241ec83d00f5330e2458c7e99831d143c34cbf8e8a1e2a65ec47f077532ee13f879a997312542154cb787860eea65ac52d0f3132ce3d28c7299630cf40514caf8dd21cc4656c5d311c932ae333865e99531bec32f4ca790961e3a4b6c9ff12d932960ee84a6994723a42ef88e69943023c0b6895312df28044b74c9f889a10aa64ec6e511d1326e25c842a993319242ee88e4992f1bb44744c958056009c649c61b0c71324638685990d45323e35c863c991b1b644724c8b8a661992644c27f0779317e015802718bd321e36c88e8990b121460b4c838dbe23a2640c6d90cbd31fe1ee83ba98fb1eb40148025053531ee388866498f30fb41de4c778b361a8a22ec45d00f531d61f8824d057d31ce4588a3a98e31d1401580290ed931be387866498db1aac4674c6b8a2a1e1a4c3c9fd130d31a61b18c678052009c1c54c658a3619242ef878698c714b43cf49c993fa2722630c50d0f0d317e30e863898bb00ac01285510b9e15524c8c9f71321316e1b18439070d31663a786251149315e1b083c50715315627a876c98a71d143b54c498be23122628c2e71025313e13c87cb0f3d313642f881298971d1c40b87f898930d040514c478e8e2002622c5bd0d41310e16b842c98832bdc06f8b30987f126438c88f4987b10ac0ee869e987705fc34f4c3981fe0eaa61bc4f50c6930d613283a89847003411a8c2298671b3403d4c31901a204c18a85bd00f530be19e8220985b254c497c067125e251a615c929001930a62cd8810984f0384612c00d1847019c49489ff128930864a889ff13a5307e3c58bc0983b20e441b807a9837166460cc7130d35305e223842a982b11c44734c138a5a196a608c4f51719303e2918c0d8b2a138a605c8d70d353026213869e980f09ac1368c05801a023c4968a0112a5300e4a9808e9803137c4054bff87d6057a5fec1190cc12fee13f879e97f32d0c1e48b2897ef2fac5e887a517b5) (ReplayFast.packedGroup 6 0x23a49ac9e1126926c64f089d692f727844bd494193c225024a5c9f7129524de4fb8936926727dc49949a593ee279a498c9fd1261267e4fe89a4930727f44c1496993fa25a24b0c9fd12c124fe4fe893e86e728041b9499d940227aa4c6ca01139d262e500898c930328044c0495f9402257a4a7c9ff129d25664ff89b092af27fc4c5475793ca1d5a1b9c99f06e5253e4ce8372811f2564047494b92ae023a033c94f00cd25264a48066926f252c033400d926e003249ac935001924ce499800c926324c40064d138f4e344a682c0191a09301e01d8c069c33011470c4ddb8032376a494c0291251383e3a28e0e994f1d346534e17808a385a72bc3fd1cad3afe1f38e0c9b2f1ea46cb496587922592085c03902150d1e055834683cf02a40f341e9815207a211dc029047508de0148236847300a411c410d80720432084c039021109c601d827084df00ec1374273807609ca28ec03d0a39148601e85208a3f00f428f44f9805613e2026c0250099012e012804a8bff02b42ff45fd815a17f2027c025009d038e01380e29cbb0c1c72e4ccd808a3332683c0331a0d340e0198d028c3302d430c453f808a14fa29bc0450a6d14ee022853a8a7b011429e4539808a14e2283c0330a0d015e01f80568c2702d43094617816a185a30ac0b50c2903be01780ee81db00bc07640f1805e03c21afc0b306bd0d76059835c83fb02c40fe42038162080a029c03f00a50816058820480ab00fc02a41ff816207fa624c0451891048e0208122824b010409241278082049a147c043051d0a2602182888253010409445038066140a079c02f01e509660188258840302c4100428d80860a32148c04305210a2e021828a8a1300cc284450580661412285c0330a15095e018825684a700c4129425580620952128c03104a138d60588e349cc300bc7304dff8b7237fa233c03308cd24a63a2874f0ea2003411c892913fe25fa75ec1b10dae3aee03c84689d7301440af4eb78b32204275ac6010ae13ace29a87a09d6316644054eaf84b60ea2756c5990d353aae2cc887310153aa602885769d4f16642fa4ea58cce196a751c47711cd3a8602881609d3f27342c14e8b82fa10aa4a9c2c90ff5251e7478851011e254c50089471d16207c40e80669d3b13f42714e9b83ae10aa74cc82d105e01ea74bc2df085125464a8808e9d2b0c2c1754d9b8a2e366a749c1e10e653a4618083869d1f1afc746c441119d3a2e46688cb088210fc35e80669d130cac19483a89d0f11e4742c6eb11d1036e06d844107113a0e1b083c91d0311044678e7f83360e224a6c06713c2253273ec6ed0c46192273dc89f0ed139e60d787429cef111c4594e758cfe197a739c0f5075939c635e88ca925b24b40064e6f8d4a1a6a71fc78d01ea38fa736c0f50a1a198a4e0c9fd138139ae13e879e86370c7418d83a89cd30b942144e478446391a733c4330851399621980d1071126fe50089be9cc70eb4451864c9cbf21244718e5e9cc3032c0d080f09cbf193c286879c9cbb087412b4e5b80a2055a72cc21f0851395e028867702bd3956352872c9ca721c447a4e51866e10c2727c8490f31393612d83ac8e731ce42634e4b8cda1982724c26b0ea21e22723c8150efd391636f8e4390962392720c5fd184330840474e3f8a1a32343324e3d8dbe239271dc2e7085138e636c865a9c6f1c3c47a4e358396067c0ff4e2d9c5a1e1a719c52f0cb538c635588ca9c5f165c2714e2d913e1932618c4310852068c6184e2b888e131a421c815101920f641f883c9083210403c8842938b27fc4e24e2984fe0ee2713c27f1a1138961b484710831388e60a8b4289470a141e044a1894602742504e218a2e193a70fc0ff0c9d379635f8de5119d387623c8e1b8dee23a270cc5370bc617c444e4e178926312270ac33b05d5384e25c84b1077138460ee84a49c1f1e943c54e0d8912382e08a83ba9a271d146894e0989ea2e2a658c0431961381e30e8c369c0b0d8c1b08b409c0707643324e018e8a1d1c5ec495193fe25426ffc4df0b3d37f647a8485124d37ee3e28dc693e727fc4f94df9811e04244ab89f712d537de1b183869beb12541e04df389ea153a6f8c361187137be40b88ca9bdb20544654deb84b61e2a6dac0b5015e143428b8db49ac721c46b14de9914618da6f3c7450f5236526f0c9951bc136ce2358db29bcb06543964de38e9a212c6c44de195722b64034806d12361b5a6b5c01d019a35aa6efc8b51239377606f863c9bb7007429981230cc9376612d8d089baf21244064dd589ea18f26e9c8b1159937461fb84c69b9f11ac4734dcd812229740918dcb819a10aa6e4c2330715371e05a80b3102a205c44e885f15a9371613c879a9b8721244734dc18e8e1daa1d3c3a70f1925564aa808e9b7f145c3264dbd81ea055a6ddc7d3155136e6047895713ee25e40f34d3187ae34c45544db7803a05fc6b54db58ae22af26d9c0f5075536c63118d7e9b5f1a944674da99b522aa26d6c8ed101536ae69b84c69b53343c5684da795a209941d64da58e8a353a6d1c88710153686467846b0866131a6cfc47f156936761f7815e9b371d343c34d798a1a35e26ccc13701ea19826cbc23318a53656119876c9b27202c6c8c84911c9363e40a87689b1b037c1c54d8b8e8a362613287889b0f02c40578d858232)) (q (ReplayFast.packedGroup 6 0x251406b892c9f7313d42a84fb78f8a32d27dacfa50c693576337865f01ea04646ae8b249f6725446018f5f1f663e9431b4fb381ba0354275c94509d624b27d8c98d18053ebe29686649f5b14b43d04fab8e961d244964fa98dca3dda7d3c84b17853e9630f862112593e8e10f82e8990303d46404f879e6a3dd41138f8b1f0e11d423988e31e053e8612f804d05353e7e30d8bac9f3b04647cc4f9b9f2e0a14332870d1ee53e66337852d0cc13e5e14285351ee53dfe27a86389e073dfc0f38f02852f0d8c1c580df01b23cd47ba8c6711ce23a437586e91f2e3e144a88c03127625d44cb894512de3d7c0f3816d0e66107c2fd8211009a0d1c14b4f97863e0c941948297083e0a640b687b712e224fc0264f95814e02ac14f4f9382c61a7a7c8c4f50f6a18d444f8c549f1f0c7c19482988eaf229431c84d10ead3e2e47486e90dd6239c7ba822700520d8c7c5822f044e08cc01483630d6e3d7c7ac894d180622944298857064a1d5c2688417070a18e27c5cf811f16187c31a8f8d89a222927c5c933126225cc4aa816d064a107a7c4c951180625147af84f70c793e1e7ba88e511ce1bac37484731f0b25444aa8c03128a3d7c2758f8112613c3e1b182330f663d6c7874f839e6a3dd45138a73156e0d8c4738e2308e625444aa8c0312ea25147af84eb1f0224c4113838b01be2bbc0f381190e66197c2fd866f16e53e0631080d90c6d13ae30f84eb0c693c4e1d58e891e26042a7bfc97512ee25447af8f7d995a1caa7bdc4f50edd3de616e880c9eef186c3254f7586c610dc07083889ee7006400a80429ee304cc14e4f6f8ff616a44004f6d809215527a5c2330e8a365c42b8f4a9ed708cc6fb4f6984661dba650c32519413d9e2f58dfe9ecb1d3c3a88c049e47187431a868b0d1223a447281670b4a17647914f6390be1e627b0c4e50c713d7e35d86b7125d3d761e98f3586c63cd27adc38b0c63227c318876c9eb3089c1178d4c9eaf1a9c30e8d2c9eab187c3108c2a9ea71adc79c4f518f6a31527a7c11902b53d3631589309e971db460185b3125d3d26413806713e13d1e5678a8b18593d163db8b8e8a87150c3954f438232197a7a0c7531e7f18a44524f3d83ce1cca79dc26304be3012354c6a91e7317ec3954f3782320eea79ac435045e0e1a139c29f053a08241394f338d4e18da798c47107553cbe3a688a49e5b17c429b4f2b9afe2d4a794c7bd0f313c9e2f186129e4b11d4791c47318593c863a388a49e3f05a46124f1d92ce042278dc0ad01521cc278ccbbf17421b6c5d84ac5958a006400a801713c13c5627c800d1385135e26b85cf0c6e18d406c85430b563c5278bc36311493c1e783816a9e2b13e44de89c518561d4428f4f1392d22552788c1e7126e25e22eac03d0baa147c00689ca9e1f0d8c452838b1bee1d243a580e101b210d461589451e1b1adc785c4f70c693c263a288a483171874353872b0e5a32b44a5897903ce062c3454f0792de300a782c6230c953c0e3968caf0d6e30b2780cb0d07a62ca277fceff079a0f4c5924eff960e0f245844efd9dfa3bfc5d786ed173d3bfe36f86e517393bf65e58bad0db62ef277dc36907513be638b871900313bde2f285ef0aed3bd61738c309de73bcc58483d715d53bce1e783cd15cd3bc626f86a09ddf2d4440b8b4c9ddb0f5c024829e9dd72f5c3d98b229dd30cec19f82209dcf0a0c3d04ee596aa2db47608bf29dc73a644054ee1814217ac4098a7905d13b7e3e287989dbb17bc2f584e29db701140208660824f076c0934ed98bde14fa6abc74d1aad3b5e5e186ab17693b4e7698b5a9dab11c45a14ed39d822d0a766cecd1da32fa440b8bd69d9f075c0c04ecd97d23b145eb4ecb9c023b2640b87689d8f28144f58ec58e8e1da2761cbe3102e2f42760c47111d139765b38b4f06d211c420b4da597ae2c8c5f08da516b11c7e04e87228e371c7c04f871a993f026c04b87229543222c448880a953b076c0944057815e015a54cc11f07752a5603b81809523011402187a0951b1d1413288a50f16191632283ac9513202c53c8846950b087c1dc4a75843a29d2540c23318b529f62cd84e294f3202c185881294eb0c1c1284a718462314a536c7a518e10086524802094d328c45384a65945229b2530ca2114d129465288a6494bb28e45304a5b949a297251aca5514b528165228a04940328b450049ff943a27fa4feca1513f927de52089f693d728f44f549e79432279a4f2ca2513c9278651a89e0942311fc64f40a39422028a4ebca1113ad273e50789ce807f00b401f4035940e00d24ddc023137528260188e5c80af00b402b4053805a014a02ac02d00a90136053804c8097029c025404f814e013a026c0370099012e01b804a809f00dc02740a39412028a00cc0190145005e00b80a2802b00540514021952a0082538ca7d004129b653a802094d329b40104a65953a0082530ca850041297654c802094b72a840104a0595220082500ca79004127fe534802093fb298401049f7951a00824f5ca890041279e532802093cb29c401049e1950200824ebca5d0041273e52d8020813302640104097812e0082022c0450041010e0218020807f00fc0104035806a00824ddca050041026e04d80208083010401040679376019a006c9bb001925f64dd897c928726ec4a1408f93c2) (ReplayFast.packedGroup 6 0x19927c3c36907563c4c31080b901823e1c31b4fff87ce3cdc2448ffea0d711ac2388fcd1649418e8318b28a0d319bc7a14d5d91d2327436c8d5d1659419e787906596522cf4831c911167141863a8825f0f11417e26f85b90a093c3e02f8f0f20bb3efc5e54f0f80be2fd4787890d170d416e49f89489e1f017c5918ae3153e294c5e58bf307a6416c7878bd6a0b7017c82cc8ad17e9415e30e8634a0ab1d4c498505392222e1a828c50f2091413e05c810aa0830c7414e405f80be41048278fd7922e2de210bc2171fad413e8208bc4a09b40f43cc50419f7e4102825c3d11a2941263128648a08f2df47218b7ea08b10e469a8e8f119a1af44118944a087188c452504180be229c81cd039170940fe07a8f76a07b143481dc61b0c9140e648b8beca06f271c28e4d9d823219c46ce50359f4a2292819cf75052d40c63368c12a05f178c30b50218bd2167a7e2d0210d35017e02f8fc51feb3efc5e34fc580be40bc5418a37158e2c547fa86811f8a11d42398fc0a05f3efc02f502d8d7603846b9502b92222de2814c68b0b4e1a42811c0490aa140860eb86a0a0331cc42d6872ca02b24445be4fd38f6e01248014f838b362992781c2870f413b9614083b89cff099477d4ca186c639fa02fc05f0317062c5e447578f7e32d214bc3630712106420b80d9038632820c5cb7912222f1202fc05f052e23a423a84730eae2a9c5318b130c3a1a9c696818a8eaf3b947ab902317721aec35b87569dcb23a423984751dca2ee454b8adb03153b9678d8f82852f1b7c5dd8b77010b24445db405f80be021480f82970d761adc80a875781be0f44474847308ea23941b18f5d18d20e2c78d8233044e40844a68087199621447ac87569cff10dc73f42978d764054474847308ea11ac76083d31eba31a478d8f0314d63f4c77240858d4a0d8c36c86eb0dd202145538a1714c62c7c34f8163052e2b9c1ea80df071210d47af900720310a5e5318a17154e1ba437582972033239c7c3c41f08320bdc1928f5f18050a5e23890191611021614b83d10e52037c04280a7027502163408084852f1a047c3829715be409e55b891115ad0a5e80a86e906c60f4c7ae8c691ebe0a5c2388a6b200d3e1e39386e50db21a948138f87014e2a8c55f81190cbe1994337850d15761edc2a9502796022ea408c869f0cbe39843378057170604641f381571f1712dc79b4f878dca1ba434083d31eba31a47af8f8708d6401c772ca7314be3f3453d405f880e017c7c58ec11dca2c2455790231f053e2e1b186eb0dd21b947c58aa7142e298c58f8b091dfe11c460a8f811e263bec74480df1a5a300c1c582091f493e2e7c59026810b405437486eb204211cc0425027a0361a0480a8363204e0a5e14b803900760ec4535429787a631a414b502788e23b545ab8fbd92222d4a02fc05f1f7a407c811c8e908e611d48119014a04b089c1c55023a0363df48104fbd9f16407a69fc363086e34fa7c5c68120363ef480a808581be0f4437486eb06c640840428f8b07153ef61e88f750dd61ba4239902114962a5c06f83d106c63e0479a838b044e3ef2810c0df07a20d8c7ae8c690716089c7d98039006e04da02fc05f203f2c8458e901d92222c3280cc6e5162211ac7e68b0c80bf017c78d90151f0723a4239847507a63d7480b8c691f063c0a02fc05f2036406202fc05f203702b40548732a0331a0480a8f8787a631a414b8f83953629cc4888a92852f0f4c7c3829680bf017c372901716023e0c5d4501787a63dd27c1c46b1e6e0f0c1f38f82a01f2444524405fa01e3d7454b805f07a640565f88beb1f9324445c1405f80ca017c7e4500f8dca403c809cbab16ea24445d3500fa01e00ac013863ca01f403c1e18f8307ce40427c1c8e30dd21bac36c8f82a01f11ac8078f3714bd403e23986e90dd61b648038951125e25d40f387330bf6403c808cb0315de244457f500f8232197c337900d9732402e5b989111729402621d88cd05f2105a803c47508e6300a802c5f90a26154a801ccad0bba154a800c82314e13cc61b48f309fff121c7fb4ffd91d211cc23a88cf11961cac7be843b0b5e30b27fdc43b119d3fe62db86129fef2ab400a8019002e27fa7b8c6b9180625440478fb3125e265c4fc8007001620742d785b3068e2164399863d0f5a3cec7b84f3d9efa25447ec89750b5e3cf2342c4190d0a23a27facbaf1fe71abc69a4ff18b0a27440338a5700193fbe3558d34837f06fc060816c9fdb07140dd81389fd707243718c029fd31d143d4876c9fcf005c4f34fe5802e296a7f1c965143d3ce635e8f389fc3193c32480c502113f7e05c86270c953f664978fd918053f764258bdc9fb717e43984fd98dd23df465686bd1e221cc27ebc7f305a50096013802500ba04da7eac11902b93f2623984751f913f4e01e80390c9d3f466fb8f351f9f089c6124fc99e6a24bc60186e91f913f361f38f369f9725cc0b64fc992ee300c65681e70e613f1e0dd872c9f8b0d8c21c88cd082e239c40a87ef059221244068bc28fef1fdc1694c998dea32627e1c6f519953f061e98363087234d44668f5d1bee3dd41c485b5044e03643178945129224c4452896d12ae1d4c0b682d308393efe35c8d349f7b13ac7bec6e91ef913ae4a884eb18053eee286854e81af25446018f5f1f4a18dc31a84f709de))) (q (q (ReplayFast.packedGroup 6 0x41ee2388369141e281c011900911ce3b0465183ab07523a240e3808f12a2264c4588a3d20f610f44a288210d82232a83dc4171aa241ea8b3ca5522ce10e42388369141e281c69a88e71d82328c342916999420a5a864c02f005a43228b3c02f005a0f0c1e383c9142a293433a90c89ee328940098011001e28e47b889ff1f7e28e27b8d15914aa2894510847106d2283c503802f00260044011800f006222ac52d86b91a6e0e641e183f107e6279c4fe88cb1ff6402474388e719463a247b85165899a160a257c2e5014512ae017802d095e12ac0ab51638dce3f1a8b0c1070c95457e49b89ad088545760be86a3101210c28adc8fd14a145660098011001e455e4838020a2ab12148a9c44d085145460098011001e00828a7c4470851453619a835ea22b03d408c91149d0b11d4742514b8b5616b46bd5149833a06646b951478cde197a8a2c22d1f49450e13e834f068545064848a54a27f10e4466513d84f6121c1df513b947244e648d8a28a26f24bc89acc03226711dc74488e6a2630b94406512f8c8e1994534512da23e232a895c89f141e281c01186c10d8618b43b4876d104608a46a651298c5a2292893c3c3141e281c00980110046003c1f883f713fe27f487280df128a0e2c1168f55224b22943b0c7610c71448e7b482330c660e2a890c85f1f6d447e452875d0c6944761c587670c79446e2fe81e50e65445e0168031222d44663d982330ed5445e1ad82c6a22b3ddc51851138d3e2782888cf5512fe08da887c7990f3e21ac144510d8e921d2c615510b8c42187c611510991fa29523ecc0130022003c3e187d91bcf27dc6f389e69fab00bc0168fd4a20f227c31c502f806600b40398575205e15e2882c7c90a6d440e27b84ef1849440630d8d7ea1ff00bc01681ef022a055a87ec1d5093d43ee0e882009b8308d46e050f9906a20cc03d50f784ca1d3c1d68105126143d603b80751089118e28c851b18091186230846300f543ce26e853ea1e310ac1848430a1df072c3a143218642084416850ed91420e1a875c495085143a65648017002a2972873c69f0d4606c42dd807a984708b461150e5887e438e41188cca1c31d2c1b288a4a1bf00f449790d4a1bb22941d583a90e9e03dc07d8c06a1b710e41c450d98e2e21ec47a50d783a6048a86ac5db0392300a869c3ab064e0eb2868c6250a1e1932867c0d306ce0e22866c7d500a215d2865c01700320102864c1fb02c1431e3788ccaa183246c5bd4fc1a15a3ffc7e090c49fe7246c5b94fc1a16a11cc23a90c11fe6289c5398ab71f81431648d8b829ed70f4c7b550c390be1e6a860d0ad217f246c7ff50bd815a029c2aa8abaa1771bc447250b9868e09ca85bc61d0d1542d68568fff121e42ce48d8b84a1630d1c14c50af92ce25dc08681e9026942b67918b1ca157082c17a82d2a153147c32650a7841e08e2791cfff202e3c8a852c0df026d428e21c8d35119a1b043618f35129a27bc8518a811049428e1b187eea0eb246455b501792322e02791d0751e4610e41b18beb1526291c56b83d31ed63d7469a88cd194216d44a689ef104a405c3f7c4170fde239a80bcd35087223342da83d3194211d42398f250de23f02791cf2320e93d3e0fd8f4e9e472fac4748ad7148e2a4c23984751eba405c7e086af1e4542863528d349e9f0f9c7a7509f8ab613742825091a122300a66accd50df1427627085e90a6d426e3aa8930a1331c1c3818f72a12f00dc01d8a8704660a6a7cacf9504662b2a84ac1b903d1424e278854ea1233eac452508f83f619ac6c2508d807a00e4326508b92760132844c06713b105a6348868902d205943568c24a10f252c60189df0df21874497908589e21ab431a50838cd63d0a840c97903d141d683a8ffea0fb0f4c5c1507b84220b4a83bc667182541d65c0891317d93ffe787823b1ffe41be48b8b28a0d7145c833c787113e19227ffcf0f16713fee35f8eed887a233a6aecde51e72251211dd067118e3c3c59f8aab14ce286c5988b071676248448e8ffb20d61b6437586e90dca2cb46ae8b2b11ce3ffc5928eff06d20eac77d8e89201203d412e8c0312a2265c83d86650a1a3e1c4c087b700923bb407b8551047613a44964fff8dca2cb437486eb0db22aac5338a1b1ffe212c42b8c0312a226744cb907b20de1ae446788cb087610f479e506f8f6e0f5c0248eed053a1e142a885530b561c9c46788cb08761d9c4124fff87362aac5338b3520de3ffc574506f8f6e0f5c024906f063e0ca414e506f92a225544cb898720f609ca6aecb3b1556299c50d8b31160e239c8378b251dfe0da477d8e891aba402412e8fb315d141be5558a6714362c1c83a8b3510ae1ae446788cb087610f479e83d71ee141ae4748ffb96762aac5338a1b16622c1c23a847108e62c9483786d90dd21b94471900712a225545968981132e261c83b906b15d20f5c7fd8b2b009241ec7768273053a418483e8745047610ec83fc301119941f602487870a1a14443328f3b01ea0dc409b80bf114941ee1a382fd20f310ec4664ffb960e41dc5558a67143641d459a90610d723fec7d95075955a1f1483a5077955a2c1c3d187b70f5a2cac59a90758a5a34146b78665023e27fa839c29d05360bec1a35071903e2332837caab14ce286c5988de50d723ff2836c2950aa13ffe08c8fff0a6a) (ReplayFast.packedGroup 6 0x428e0098011001e445c4f39167115a294445889ff0636283c011846b091611fc52a90a3144944ee89d91678026004400788a914b622c44ff83d314ca445c50c513ba2ce44ea8d4c0df2305459e0098011001e299488b89e7115a294445889ff063600cc0188fbf1d1e1ae44f288cb1f0220543bf87d1145a459c50a91a787ce469608c8cbca2cf003c0088013115a294435c88b113fe037c696863d1146187c27891670715468e08c866b1951468624a88f4a33f0f041f38124a33b0cf4145519b87ba28a28ccc3e703f6131a8cbc367114946564838a54a3271a944654dbd945a00bc0168a310cfa19e430d851703f636f432641f383e61d0a88bc31b07ca1f4c88b519186da1884452518f8b9e17fa8c6c7330ba217f28c5c4e71849441e27a91071a49462635c88cea30f1abc4675185995227828c1c61d0d5e18da18dc31b14511e163c28648918b23140ab5181892e10a28bfc861124d45f63e3879aa2f7328c789517985ca10c28bbc5db0f0d45c619b880ca2df0d04253516d85ca125c2185167941e281c0118fcf845e3f3a8acc6f50a261922897c749126140d64748ca319a9403e36d8d7e86370c6c7b8ca4d18af004c008800f122e0082510d117004112be06f823318ad0c6e7b884071442456452a802f00260044007803106362874457844714a20e6445883c307e20fcc51e89e713fa1ecc25789f70e8a099480787891042208c40a8745080e283c50380130022008c007884910aa212c42b8a05101a202c16482e5206a233c35786c313c224bc2cc8c03036a028a81ac8211046283c5038023119240d406e81950c6e18f409a88a30ece03ec10c8fa51805403e3d988cd119629c436086c3206912be7b8831b001e00440098a1d115e2944018802f088e0e644588a3d07e2279c1f989fd14921ecc80784aea06b283c011915ea01f01c40098011001e403c50087c5206a0bac43583370f3540d6172885f05121e6a807c0130022003c4f38a3d09ea01242a8850d1d8e0b9442f82890f413b1e51e80130022003c5228757902e3b1a257c31b143a00c40178f71088e0e64259842886373dc451080710066004c008800f00620c6c4f384af147a403c52890350f461edc3d6877f14922804520881510521d5c435886905d6028c2418e679cce23323abc03100661dfc4148f7122b201bc009801100e6003c3cc879b0eae14ac144859f013a120419b891b0e4610c436b869b030540d6510915914aa004c008800f0636279c2578a3d201e29441e48361141e281c0119127206a459c4fb8265075a0ea46ab8477140a44bc4248855101a300c164916d0ea21d3c49680d91f020e2c36086c3045e24ba8b6ca07004622947d28227043144be07a80130022003c472878d0db214348975167806228848ac8a5500260044007831b13ce12bc51e8033201e294481a877f0f76008281ac3610792449c5078a0700260044011800f102a232c46686a50d821abc361843f128a27845248829148a40d4744913790a2254281aca0f140e004c03988e711ca11dc36c89510d3617342cf500f8026004400789e7206a12be257900ea24f11e41d581c711d1448e4108f69153b16c446544af84661ecc2578a9ca23f02ec0b54a9d87920d84465838b0c62447a257c3c904660d843d983871192448a18dd00f226e45bc510915914aa403c89b8f7122ce449c1e4916d0d4a0a4c1b088b5141e004c0088023001e1b0435786c313c22a744fe867d22e6345406f86fb086610fc464838b0d361a7c4a289490af605f44c182390412083c10583a9114a1ffc235831b140a10a42e684ae953b3dc4017802d001e0fdc0fd866b02ae04a454e817d0d3d449e1e4916d145a0a4c1b08a0f140e00bc01680230f62439436086c309ea449c4979177127a285402581fb0cd615540ab8a31195a03d470e90d31805459e8b68a2d07920d840098011001e45c44fe80db14920d6c8b38a3d21ca45de5078a0700461b0406f838b09ea25141168f550c71459e1e4836100e200b400880310fa6459c41482c1102a096c46683a9086611ac8bac429066e0baa8b9c47901f60eaa8b6c0130022003c8b68020a2e30fdc864516d87920d8401680130022003c018835b0fb6445c16083f704b627f41d680ff14d245b48b7c6b9147145b6019802d0c22199c2bc5137a01e456452a8a2122a244dc8b5c91b147144de8a883c906c2283c5038023119e232c7478e871efa10fc40a9167147a208489b5167806600c43e9877ea01f004c008800f201e2942196c6df11d21a2c235816308550c6e5078a0700463d544a88209041611dc18d8e890659444e06f8a0f004634b431c819d0b6241ee2228937135940d64568a3c9f0f24440104f71944245645128f7120f640d452a80130022003c52d8a51115e27fc1e48f87122628e27c3c471141e281c0118c9d1d0a239c6518f86a06b004c008800f14b6294452a8011001e004c45789ff115a28f406f83cf08e20da45078a0700460e2c76088e719460eac1d48209038e3a2407b8c031f5640d283dc00f0022004c7b8890d14a13dc6512915914423dc48b38a1d20f622ac526507b944245648b38a1d14aa11c41b4802f005a004c008800f006241ec1e183cf07322854458843303f643243398a3d02ae19ac5168129153a28c427a81d30c3618d435286852225)) (q (ReplayFast.packedGroup 6 0x30ca03dc00f00f530760078c1ca14706c40d2842ca05f1bb44724fd58b7216727ddc1a303013e1e18382e89ee306ac0ff4f6d87920d841c34ec7883e08441384e938dca1caa611c4f709de308a52ac85f0f3929266328a3d8a3228b62c384da943b1d145108a1d145228b251cc6110f8a15ca518c64d0bb6192a50ecc5314e22872516cf3b18060a6417e892e9453098c7c78788944308c450ec229184928661f2847f1c512856007804300820d841b18a611bea2792507c22d06ca0e2a3dac3e5077d0c6e06f87b4804704841dd400f8636008c00791171429281e43a9130801f0c6c011800f23362872255c0491eda463c2a8401383a60492008c7c71975003e8518a3d004612ac18d80130022003c06f8a6507d20f9452d89e70f6608cc1c5838f1142228c1b1876b0c6e0c0c46491128f6b1ed450c48d38a2e1f6631186db0c9112b6388865e832f14e433240a38bee3a4a039c4f5204501c602490fe80df1ad446740338de623a2018c121078100b61318cb2804728a418d80130022003c037802314aa122c1dd83b90062240c52d819704b60c6c24590a3147a00cc0168013002201cc0078907121201c44fb828b1c1e028428680a280e340bc51c831b006600b4039828700e223d43cb887b0147185c2b9407181ea004c008800f03b6195403880a2832f28a418d802314aa122c0098011001e00c448183bb01ea0ee4851890712121f8451c82870f2623d40ed80a321b201c63898a31144a2782018c013001e0044514803100dd008e0378a29002600440078023006301c4256402380260044007802100260044007802313cd00be857828a8047065c51484ab0636004c008800f0fb2279423f83b904b6245c52d802f13fe008c8b5402f805e00c422383988047428c51e87b3141e008c119912321ca3a3c14c894d13360d1c18f831d11cd1f660cb90a3147a28a4255802f00622a0450e8399219245aa0cbc0130022003c0cb8a50895b004c008800f1441065e0098011001e3e1c51440718fb60082037ca29214628f4017802d002600440078a2d00e21e8c3ec8a5b09ea01bc5188d7b149228e433c84ad0d722854528815d01ea3ea4884406fa14628f451684f500e21e8c0098011001e1f6452d8a290636283c0178023006201bc7ea89fd1d8e29542568a39032e2874457839914a210cc46688d3119e208c35786c300ce27844ec86fb235e3eec32d4197947218fc8518a3d09ea004c008800f01be065c31c80f50c3a4612256d0a3147a13d45078a0700260044011800f095a294445789ff01be441c31e86390b6a1aec44f910b18a93b1e009800f002227f44848a3922b612b68518a3d005e004c008800f00621ae48648dd50732037c4ff406f945a01c43d180130022003c3ec8a5b14520c6c25683bb077203d4090811913fa19fc39291410c7e428c51e84f5145201bc01780130022003c0188197143a22bc1cc844714a210cc0c08ec71ee223340518815215f0cfc8b84197a14628f427a84ab06360e6c507802301be441c31e8639026a16d444f86212276065c62a90af046a24ba256d0a3147a28b427a80130022003c514831b00de11ac23f84870912122c0c080a314aa23a436c8f7114a222bc4ff912b13c21a7c36484ad0cfd44ae30e86df0c7228e406f866b14293dc685180130022003c7638c9113c218746e4c6af0c6936f626388991239290631191b28fb301c45168011001e004c45589ff214628f427a80130022003c3ec8020943308cc6e488a118a901c65148f711452004c008800f00e2288450c4071a14628f451687b1116a28a45078a07005e004c0088023001e00c48a88a41143a22bc1cc844714a210cc86488d3119e1b0c4668d5109ea28e489588151046281431c894500e227dc3a28fe91b7a229411489fd017a012487f8c2a80e30c6c038801110be1e6c406828705d1290651691510956428c51e87b109ea29028dcc84b11cd29068518a3d0466004c008800f1ed21db47f488150e8e2904502885f1ec61e6c286825b0a9e0a648dbc5f7068a2272274c4e90e921db28dac5f70ae546ce376864aa35f32b42ff494f8c5e229405e820d129d234e41086c111a544e649d804aa1ff14442a84f0f8ce615c262bc8a31a59289631186db0c9512b618d847f144a28e4008800f002627fc2568f0e949b1ae46bd44ab8022003c00984ab149a315c5324a4590c6202a255ca29149228e489c8a1509560f0c008800f002600c4017839913fe0f4c50c84ad2366228c1bb86370d723e1c52844ad863643fc03780130022003c235848b08fe121c52a8181014623a464e88e70dbe29a44f0811919220ef4522827f109627da255d139142a0f0c0098011001e46bc4ff83d314324324528844d144a0d8c8d9831b005a00c425684ab076e0af28d9d0a3147a0c6c0098011001e38a41dd89f702321d1451891b18c3622928d7c4330026004400788af2312294289cc3c3005e004c008800f00620f5450e88af07322944864c4332311292689c8a48a11f186c3264dbd863600b484790c90ce636f28d6c69b235717cc405519590ee1c4c47a516783d244ee0dd81bd11d1445e1f38a28a147004c008800f0042428c5145115911623d2851c0130022003c89d8a310c3622b452888b113fe0c6c851891b14721ae46968a1507ce0eec88a86e52329) (ReplayFast.packedGroup 6 0x2b044eb8d5f1a462b2455c88e10eb202cc05880af00d601a41f38d870232055c3378cbd01a203c455e8ab5003613d411d82570c7a356416386b91a8e1f7a6cfcd9f06c23f345584dab812a024c04889d71fee348c56486e50c363ddc64e88e5193236ac1d181c506560d8c90c4dab8c36348c56486e514b2029464e88e5114a1d143a391c49b530d8405980b1015e3db41c5843301a2131c6d981569b43275c6af8add15721d6403587a30f662aa41fb92211ad1362e21d90e295ab357c56e8ab9016602bc3d187b30f4a36a24ebcd5f15ba348c56488af15c21ae456c806d00d21b5c55c80b11b42111c6d58ab11c56336c55487b3119637bc40a8ad50852305c4eb880b1092217c6c58ad093af058c6918ac90126024404a857b2386275c5624e2b9a462b240498091012a11ac47388e910921b6436f8ac50d3e109c4658def102a203456a4dab87ba38aa6d0cd2300da01a445786d715c22b2435c8ab9016602c455a8dab15620f7491488491b42239a914cd2315922b6452c80b50166029450688cb1bde3fec40a8ad51ffa22744069229154136ae6918ac9156a3a1435c8ab911c202cc058809301220e6c60a8ec109521ba491683c31b5548b623883691a462b2435c8a59014a28344658ffb20123a244108c2c9abf357c55c522b824a4732914cd231592024c04880950db21b7c56289d70d3d489e2da85af0e653f6e3748fdaa443488412b49d78b36275a912c7450f11488e10d8252a44302cc05782c704360b1290fc2c7058a086c12b49d7812201a44eb801b05ce06024ebc09300d6275c0bf82e8a43b138429c521b8c461bb468c4e2d8a2e38b290cca59014a32ca90bc01b0301485647481c50c9538ae23f8e2aa4271b0c46752118d8213c431a520f816202bc034816102be03240784db5816202bc6da8d730c9a034407a8158a41b11ac6e1520b843e10c2904c0df071d481e07e86f70c95481642b88e6a407166c34d5201809e04ea5fdc7c117f5333e1ea8d1501be333a8ffc1e30e5947f60ce8388855f0f0415783baa3f705fc21751f9902e1daa8fbc96101c547d641088ca8d671acc46551f38326422684485fca3d31ae431a51e78d5e232a8f2c17f0d41367e1b083631b3e2ac28f0ce590511476e0948158a09b034431b50258c7e02c405780930122025430d86b90c6e03440ac80f50252192c51280cd0db247826ddc6a50c6d2ab64588aac8a1f0d94812412fa3ca2af46dd8ad123d203d48ed904d159a37843d891e701ea296405880af014a283430d84f50c9218d431c850d0a1e03440cd8fdf02b22a9407f812f156215542d6879f04b609fc5548a21053541366dd8ad123e6479c472884923ce41328f9d1e901ea1a9405880af0126024404a8d7301a205644588aa51a5e3fda8edc0b1015e476a8f8c16102be032409451ef902a22728f6c50d1c9f393c47251eb8f762b628f4cde123ce3dda8f2cdbb15a247943e28ad8a3cb479405a80af00da15dc2bc84dd0a11479e05a80b10db21b943a18ac8a3cb36ec56880b5015e1efc2bb85790a1a139430d80b50162192436c86e515921d0c3528634a3b70f0c0af8d31154936ee31f80b5015e479c8f291db1b762af430d86490a1a15dc8eec7d115b136ee52c80b50166029450685171a32193c833889f0c4e1894424884b10aa23a43c58ad915aa07144148f3b1b7622728edcacd23ba348c35288d71592476c57051e58c7e47948f3c781016a02bc04a87a30f5643cc55e51e58dca2b240488093012a1bb456280b10db202d43a1861b0d922b8435286f50dee29640528a0d0c6a13946da86371196233c0cc85b3060624bc60191e390ae1e3419388e6a3bb348c56486e51a46238431f8091012a2b2439191dca3c31a7c56251df8bfa1cc28eec0930122025430d86491b6a139423386350d4e1a6c56251db8dca29640528a0d1bca232c6b08fc3193a208c410885722c630b2879c57721e615e28ecc53f09c2202a8ebc08f131209ba715c0b3016238aa8eac83309fe474e40585f109c5474623f91d10342305a8e8c8b100ea11fc1ee8399077210a4215821f033e094c15084c688bf117c60e4645914619128e7cb4116e2378c5b451cd877a46741dd51cb803a03b28e4c2e71021471e227845100f5471619586e51f52186c0e286490bba34428e1c6ab0dbe1a32617c803062630bc61851c1892e21e447a51bf8e2205ec34f4f4d8b9206c403d46298c523d328dec19f030546ee43487030be946ce1b788a4a3371b7c71e863509ee13d485b88e91efa1cac0e0832b1c813c1e34886890382064478351858c3a22928b8c7c722d709f43cd4d55904235528adc439087e11ec4ac8944a2a33ce4395872d0bf2065461651418a4e1e7a898cab1002e005400c8a60a25700ac014876ea22f149c0225113a3220dac498510b8b66442603389f1104943fe3af90ec99c711c460a83a91092338a87ccaa5002e006400a89fca1cf0d84784504989964122007c00f21cd11860078460a133003c84c50cb801e432a857c00f21f13e5e0078f969ee7003c7b94f9b801e3e6a77ac00f1de902660078098993f003c64f4ee3801e3b8a04bc00f012d010600780408137003c04d4043801e010a76dc00f1db5011600780449523003c548483d801e20f2618c00f18613a660078e9888bb003c22e4c33801e)))) (q (q (q (ReplayFast.packedGroup 6 0x96c1c580d11ce6396a495c095012602445568ff704762b3406f8d8d0c7a088c272877e816b02540498091155a3fdc69a8ab51a6e351a052cd2315921ae404a809301222ab47fb8d35156a34dc68b406b812a024c0488aad1fee2ae41e98a59132a2b846918ac91a52205435c8293012a024c0488aad1fee01a455e823b159a02d405880af00d61dfc27280a51af618d406880df1582228c552866f0aee36140ac852d156203d46d3406b9a5220546918ac90d722ab40348abd04762b3405a80af00d60254111877d04a229d42bc8573003e24ac406884918ae2a946e38ac11ac614fa62bc095012602445568ff718ae363252cc069157a08ec8ee8acc941b22b457040a5812a024c0488aad1fee348c5648a59014a283431c863d11461adc35d8f59071536d61b483ac9a670f7424583b895cb11c477d406980d22ae256ec0d10c792b662198f6c8a073fec7924401919e1cb4181913b22a1034e36f86ab0e5501a66fd8d3300d101b6069838a80d32b64572806d1a522054034823b159a02d40598775113901b66918ac900d215040498091012a01b442488e51c7a378436c8ac50d3604be26f850280d3100411d8acd115a2b8469488150efe348c56486b911520254049809111623fdc0348ac10a8202d40598d35156a2ae456c889d120e212457288e708d6233c47284330db210a46e68a7480d3348c31f84010a8208ec56688ad11522b8456e86791a5204bc40a8ae50efe08ec56688ad15c2348c56486b90c360254049809111623fdc03680690dae01ac6968aa5241e34d481283e7156a0fac24a846914ea10a2200c23b159a1004568c8a915b9100611d8acd23d610042a0823b159a024c048809515a222c46da8ff69ba712541dc4db5916a2b0411d8acd1a462b244568ae10cf21ae430d8d2f1b6a2a92556c23b1ba5100611d8acd15b21f3c3e98add155210041e98aac880308ec56684011559366608c83e10779100656c823b159a1f3c3dd8ad11a462b243e98aa90f4629640528a0d08022ac44568ae10d723efc7c08ab5157211fc7e68aa51b32037c0248d2d0a1a04ec44f861f0f16154c0f185f91e7536666918541154a19fc06f80491b31100611d8acd15b21f3c3dd8ad10fa62aa41328361075a0ea40e28d2315922ae44888ae10d72241c6918ac915c234a455c846b07360dd452c80b1014a283457284771d1e233c21983031b7a3cf409584009b9b348c05980b11a8e131c1fb8dcd1ce938ae00e81809bf726545704dc7816a02bc33785789b67037c1e383889b571ba46654da98d72368630d8c369b0f03d45124d69843a094a630cc610ae1357e27a8d598446350631e80d1073134f6173880c9a6309dc1dc4d2b803603c211dc23b15b133d673d863495ab007c28449d786c20eb24c4c48b1c4d08ee11d8d408a97122c68444e990ce33d211dc093012202546af8add13ae3fdc11d87a30f4a2b546d08ad115622a9469883611b1a08ec6d08aa515aa2ac46af8add15b21ec455e87a515a21ecc55487a3016a02cc05782231ad20b0412d8d3d01fe2b0465a852d10be24ac2bb423b812a024c04889d71fee357c56e823b154a0f542a58aa9046626246958ad1012a024c04889d71fee152c55482331abe2b746918ac914b20294506899515c23a3c872912321c225246ac88a106ce446449884e915b237ec55e4d59941a02946af8add012a024c04889d71fee348c564823b154a0f544ca8ae121ca3a3c2a58aa922462524870823314b20e2c45280d3225d34ae55c8d591a562b826accd59012a024c04889d71fee152c5548d9704663fa42d9874504762a946918ac914b202945068e8f21ca4384452894500ce0d9c61589d9099613a43c388551e9617f40f186eb0e61356604a80930122275c7fb854b155208cc6af8add04762a941ea8989914636322a5c095012602444eb8ff71a462b2455c8a59014a28342a58e851ab226246958ae1208a367c4a849899572348c5648d5f15ba152c6ac823b154a0254049809113ae3fdc1ea8d3f1d0a0d8c1498a59014a2b444c48ab108e23b0460a83ab1df61b7c7448c0312aa25bc4c381bf1d8d262655c80b3015e26226accd23159202cc05786e919963b045688ab11313343c3e38ad88a970254049809113ae3fdc11d8aa51a462b2455c80b3016202945068ab5132a2b8474790e50a96022c04686e9194632bc7be8ccb11ca11ac35e8ad1109217744a68ad913721f1c23d8dc71c3e23345608433196a131c3cd8abd04b6400c0988d3c8a97357c56e8095012602444eb8ff71a462b2411d8aa507aa265457090e51d1e0a4c55c8a59014a28346c3882100ce253449789d91312356455883e508fe351c714843315a243fc6cf8c0303c61bac39888e90bfa3fb42a585490eda1e2c116826e9b3f215c4738327244935661ea8a59014a35626c3cd2315923a3c1ea8a59014a283446688cb08661af46a3892f156235661b091732269351e05980b107ca11fc263423b95720254049809113ae3fdc6d58ac11b3e04ac6af8add1a462b2452c80a5141a08ec55883c91d0e351c1fb8aa904660e2c07080d90c6222947d5896712ee042c0f390d3195e300a6a3cd5f15ba0254049809113ae3fdc1e48ab91b562b046cf80b3016202bc6d4822304662aa415e825b07520eb423580f5098e39940ab423b9b56) (ReplayFast.packedGroup 6 0x11ac4568b3320c62cac66f88e90dd6239c42487b109ea18d431e86310c3e18847be8727102a2aac50d8a6706320ce4601880d125a2cdc11491b9160e2cd45548b3899bf22b45998727102a148491c8b3f08d62aac50d8a670d4a1a9c597923d1fee0c641a08339222620347af8b3711ce214447486eb18051c9e290906f1676418c5959239167e11ac6938b3d115a2ccc3d884f51a4a33d43a286a50d4e239c4748b35165e2124393923d1be6024c66f4521a4722cfc235906f0a422cbc92b925b167a22cc47388cb10921a9492881d5012649348d7525b80d2495c2908b2f1662418c595906f167622b43648b33247a1ec47bd8d251fee024c11187470e8a0d0419c8221166e2cd4928880d10261e8460e84e102ea27fa92bcb31247e20548d7cb3920de48e459f846b11d21b644738849116614845978b3120c6494c0ec81d5235e1a7c33292551659494e8379239167e11ac473884911663fdc0498339101a2cdc8dc8b3524671eec3cd51af80d202740ea86a30d3e24ac27086cb1a0e1b1c3dd859f00f61dfc40682df04751486598906f20c62cac91c8b3f08d62aac50d8a67192e187465188e711d22cb43798521246619ac57491af247e2cf44599183230e484492b875901ba0c0c601806724a546be8378b3b24722cfc23588e90db2325c59685211fee0764332850d166248cc3358ae90c3a418c595925b13aa479c59e88ad166613d46f986350b5a46ba6f9c7b11be5496e8378b3b20c62cac5558a1b14ce495c59e88ad1666441c69280d51f55148691c8b3f20de2cec23588e90de6239c4248ca30c3a325c8318b2b1556286c53383190672300c4aa893f1392495c59e88ad16661ec427a86350c721ac484391131ef6349411887490e8a3eac29080d524b3012c2a85113902a206c88952578c3a1abc8c191872422232c181920d833224ba831d063165a48349258b3124722cfc2358c97165e41bc92a925103aa3fdc049833924ae48fc4595257a4722cfc235924d101a2cdc8dc8b350f7e1e6a926d24d0ee21e6c59a5251a4a21a7a92ac06920de48e459f846b192e2cbc5558a1b14ce1a9436586c90d8e35ec03d8b3d11660bcc47388cb0eb2328c47488cf0b661bdc8a4894500ce2544929c9f110a62092928d239167e11ac643520da472483459f524f82ee10ba925d239167e49262358c9ca0c7492c924866724722cfc2358ff703ba0764332852d0ab2158c59a8dc324722cfc23591b9166e41bc83188ad249a1dfc406823b09062482831d06f20c622ca924d24b1fee0774924524ba4722cfc2358341067a0ce47d68b3523722cdc406924b249b48e459f846b23722cdc4148b38a49748e459f846b23722cdc83788b310562ce2919cff7246649260ec865e99df0464677524792362cc2922c84b166d36e63ed8db8a487246c5945241879e2c9291fc90f167148f60ee81d50d3d48ee132826b046d48e659c89071651447e34786890386447a91bc25b244948d630d8d48a4671c0c3838ff6a463047404b522f83b2033a916c5e11ff148a62388369076148860878096a43b3ffc5935219860a0d72837c8ab20de2ce2907c27b1a1147ae13c82c2a3bb04740bd80cea3ab0a1c3cd51c58d7237ba8e1c1dd0f361e648b8c5ef0125456e45b8798a27b0c442145135928a255c168512f8dee23a40e28650a24701a42cd859302ee05fc03d8c2f0131444e4068b36a1c723a447286890656176468850d785060882764c7471d9143565938369164942d62dd859ea15b2d941198b0aa08b076424f50258d461a6c0d28180a00701d436b5001819a06027e0c90317013e8e034801521953e1e35c86af175d3dce08980f102c115762ae85610b953d6645389031709309e30f822d184d3d2e17084289e8f3cec351869b034a3cf62e086d69e7717842db86169e47119c351869b034a3b862e286d69d9709ec1dc4ec78402080c0d3805102b939ee03482e5186139d60d684689ce70d044414e658e2e37ee294865a9be301a400b8019002a29426f0c53f1b9b15d42bb85bf0a11371e0ec8c489b8301441634db980a20b126d3c33f01213596090865e812301a40484d6380d21c6477c8017002a44c4021804107812a363d48a8c99c70da46714d2386ea348a26bc89f09ad32c61ba8cb098af0a4c62b4d1587aa3452568c8e115a1017e1ba805e9a8f1fa47654d29878e37c2440c81b1b8121fe03481a100f51b4e43f80a111011b4636880770da505a630e81689a47238485a4d179142444a67bc44122b532c61498fc098af23847914a2180522882611c02918452b863d68d8888c700f42314ad186ea42b2566c0291eb1017e470805e959300ec79d4ac18b12475255ec0a91b712ae651f8f4694e31ea453845d589a6175255ac5f31dc12ac63a68d64955b1ea48004aa990d645c2552c03d21a9296643887a0941b0f9489e421785f2085a4cac3371f4524ae2f4921c847708747c340b5819a435a059c4e50add02c60348017002a00644fb40af80d2005c00a801914c9029667b809480270334009409580d2005400c80171521024e0348cb08123005c7b9406b97ea3ea45d5406984762b345688ab904762b340358aa9141a348c564823b159a01a455e87d5012a024c0488aad1fee02cc05880af1a521ae440a80a5016a2ac41b0892b154a0fdc16382c50446)) (q (ReplayFast.packedGroup 6 0x38a2977c5330a6a005402252ed850a005c43d8eb2a5d7006400a801714d14ba61ef8c88a5cf0a1c7cb86648b1316242fa85bf09c54b963528f92a31f15448c78554a5c710cc1cc52e190ee23d296fcb8f173235445c952dd87ae012409b52db87ae012414d52d98f360a1c05252d78f9a1e7296ac5e30a6d4b4e143849b07714b4643d887d1f453be677c866483530e640ab81a9040146ee38091baa59f2194966c35111394b2e198835ea26f214c89b5093a296424a964c3e719794b1e3398d9902323cdc75f8ceb01254b16357868ea58722644488316a583116422b807a9e67187479952bf84b609946cc8b4ca57b1a7c34d81772577164c03d52b988a63a5a95bcaef256b0f3c5a1441b883e106c1b78371087a10ec6124f2d8f363cb43cf468588720d8c3428d34a567241c5d352b180a615c2957c2e3002d4ab63d0879b0f7e14da955c44b089201ea954c7bf01494a9e22a845300f54a9623f83b8a547239c6518d10a543109c929529f90c6219400a529d9016204419d88631fcd4a6e94c8b170f5a2f3294cc7a50f662c6222fcbd50f662c82034c06908bd30be0348c2e9e9b01a47a6400f80d2003a230c06908c142660349098a19701a486550af80d242ba7cbc0691f2d3e6e0348f9a9deb01a477a4ee380d23b8a00bc069002d00560348014803301a400c4ef980d23be241ec0691079385e0348e16986301a46184e9980d23a62682c0691a091176034845c986701a4619405380d2014a02ac06900a931260348c4880f701a403d4c1d80d2307294bc30322bd4a569498bd5114e2f4a949c8ad11522fc2948d06f167622c45e9528f8c3e1884603528d80d210a421582df02ee01ea945c5b312914a263d2823518a60c0c1c352878f8a21a4942c52b0f394a0e5dd8c9717e94a060348091002a006400b80450f3949fe3a287a50ed1360e1f58d82a3f31d1c8fc527d8622095a93dc3eb1e6d3f9603480191fc949e640b8d12a4ef19640935275969609945e051c780d2471a939c31506260e62938c61b0c6e1cb47ef8193025a079c071895f12ed49be372861b0d723584747872d1a5a3df4474913b06562af2936c0690f9215cc2b7867700a549ae0348c1d101949a632d86650cde048a7f3c06900323f9a6e3c069077a1e7c6e3879aa4cf17b4932c6a318de1a6c931c1a50e4d498606481229d37077474d525f867e0a2292ec01d0036142403c8256a4b7345c4a452579022202c19d82e8a4ab01a400b801500322792929c33905d1494613287af0f1549362f484e10b39492e365869ea47f007c2cb82eaa37701a42c9807b235f1b2c8cdc1710d3d40063e5879a98c71f346314e6f823e0f0267ec2411dd1237e00e812491bb21f447a489b8d4e18748cd472783a64002290d06f16762aac50d8a6708d648e459f85210b9a1c9c4568b33113617ac2f685e911ba2cb4332865b11be2cdc2cc8b2f0c3a239c47486df0de62cc4333866b16562ba427a86350d6233f43d08b350e8a215c6928d750602421a67ec0f508d6096c1db8b25079e0eba46fc521113617ac2f488dd165a199407a85ed20de2cec91c8b3f08d646e459a87a10f322ce412d83b70f8e2c9477f83ae91bb1c9c91c8b3f08d6327491f8b3091371c9c2909239167e11ac46e91af165e226c2f885ef10161a6c59b86c923722cc459a8c9d0a6a2cb244dcb3911ba148491c8b3f08d6226c59a91b9148a2cda44dc72711362cb430d91af165e22b4599852124722cfc23588691dbe2cac27a88e90c6a1b64737489b80d246bc59788dd0e4e22b45998521013e41bc59d9239167e11ac386869b19fa1a8c46f8c33084e204459b91b911ce1d1c59a884916723b7c3cc85f51656226c6ba8223062d46be46e852124722cfc2358c9711ce23a459688490dbe202c5988b3723722cd459c85350c1246ea46ec52124722cfc23591af2496212446e8b2f11d21b6436f85f51662182459c48dd8e4e237491c8b3f08d6321c34d524ba472373c59f51af8e4e237440a88ad1666148491c8b3f08d641bc59d85ef0d362cbc64b8b2d0a6a14a459a8b2b22271d1469247278a4248e459f846b167a23a436c8727102a232c3529113166e46e459a91af0a6a17a4596869b192e2cba8d7d06f24722cfc23588e722262cdc8dc8b350e4e21243cc87711165444e59e9239167e1c9c40a88cb0d4a11ac47486d90a42444c7568b2ea2272cf43939063902a479a393d06f24722cfc2358b3d11d21b6447388490a422aac50d8727166e202c2cc85e9165e325c36f8b2d1662196c333866b165622cc574861d23ce461c8c1875901ba484418191088e4f41bc91c8b3f08d614848dc8b3516721c9c5978c97165a339c66fc7bb11651c9e83788b320de48e459f846b11ce2ce48dc8b3511d21b6442485210f761e64673852b0a6217a45968e190d36495425a89208a431c9c40a8cdf0a42494c59c4521a4722cfc290906f08d6337c47486df165e1b64473884911661c9c40a924b165a1c9483181d903aa1994351869f125613842dd86d70b3e341c0d7880d23ba27fc173821d164e1dfc3e08ffe99bf01a439388150a42492c5969063165648e459f846b115a2ccc27a8cdf0c6a18f447388e90c3a034442486d9165e444c7fb81d903aa48f48ee86650d4616ec61984e10b3e3de44ff51138a4248e459f906f1676) (ReplayFast.packedGroup 6 0x3b6c64f54039b2a4f84a01846b2809502600c9407802a0082a02c4e50f464fb49b8540388ce4f7427287a31832006400a8df10eaf28143ab89eaa7c34f7c233846b0902125c9f0869aa7f72fe45c153df88ce4f749fd940327be129434d86d9122211aca0253df88ce4f7460c8a9527bd500e23393dd08d613943d1940327da1a6aa01c46718324ff63508a958032005454a8508a7f74ef423380a1013a1a8434d93f30ad215ac9fe88f12806121c48993faa80702742338d950d424ff434d88f109424fcc2b486d901424ef423584e5280650164748beea8074ffc3d187c50fb6243c70087230cc20ecc39380750346094c1cc85211ffe2d94856876ca803088c15e53ff81964f529fec4670d3623c436c846b09ca1e8c9dd53fb896612dc391866127f3033405a93d502c14fde76188cca7e7141c285801d15294fae2b385bf0a154ef62ad84dd0a0d36566ca923d002e4f9c9de53e384860c5a9f0c6d927c14ef69de8d95247a005c24b8dff27d61a6a9decd95247a005c19c8093277a1de411053bda7ce0cf419c822104464ef49f9846b09ca4f8a9dec341277a156c77353bd9b2a37fc00f93bd0a094fd67618beca7e74f9c6ca8dff11e21a6a9f8c2e104414fbe24b8499002d4fb636c93baa7d7120436c93e988d64f829f3c341067220329f2cb2317e62cfc1e98b2317c230d45ac53bd80ee4ef29d5ce0127554ebe9d78bf2a7c738043d193ab8eda4eaa9f0c8e9170d4eae9d58bd6a7bf23c434e53bda77a4f760ee81d50d394ef600d93bca7b7127424d8016a7b324649ebcfff16d54f560d08180a7a73ffc5b753d1847e08826adcbad17c2356c5cd53cf86c6334a6cac7751b294f361b18f2ea79705740af81a701e14f263a68788a78f186c5d35275a4ea2c529e2cb3919262bfa9e1c48b124d4f0630d8b5ea77f15a42ad865a9b2b365404f84670036007c2848077277b060435053bb91d24eb29dccbcf17422f345c793b78a2e2ac29dac76d1a8e2cdc1198b1aa767205c88c53b19a8e2dfa9d7cbe523722f729d6cecd17e94eae70088e70eda4dca7eecfdd17c94dce5e7884b179936569b9801f1b2a1f5c3e785069b2b1dd46ca53a997ea47a45e54d95a6e6007c27287a308ce141c3e287db1b294e8e9d18b3ea7434e845ef539fa73e2fd26cad1c91c02028423586a10d36109c36c86fd0e263654110822311d24e9e3b68bd69b2b3804235825b051e11fc49088af0a424e8c9d28d951aae2f3a6cac8eb1096365458d53a5963236545e653a3964636545eb53a195162f0459a926f17454e7e5f98b2317ae3b4488c8b3ea73b2fd45d586e517914e2e9c58ba0a7372f043728ba2a7132fbc5d386e517894dce9c488a926e54e6628b8b72a6f32f6c28b8b94a6e74e249b9801f0f461424233850700f216fc2ad87c90fba4de49c94e019c022f3c3a68bcca6f31bf48e486a1084e4de44558258a6f30284110825b051e11fc4539379272f2fd45f38d5717bd4e569ca8baca7131dd49c45395949a2f2a9c9d1c90da617d29c8cba90dca2f1a9c7cbe3163a2f445f58b39271b1d1c88c5389a6e6007c272850908ce141c03b85690ad64e229c5c6e5177d4e268e4801b0d361c3437e9385118e22bc0788521124a12dc2598161270f40446498ba6a70b4dfc5f653838d722efa9c0c7470ed94dfe7618d2717894dce3ba9372a6fb0d841d4537b86c230d29bccec326ef232c9bac6b916f14dce389937188ce1a6a9b7c7750a114db622a807aa1bb05dc0d6842e9ecb437445284771ec94dae9839131016200546f890e91fca27ac4dd89cf006a1e9446588cf19463a1c6cf936990424d9e1818c2ca6cb1724405536380f64d862c98ee2a6bf20344168e9926bb471c927535b83b2074c218535983a6033409453578f4a4892237c46d08de300a9aac24d26a70fc41cc535183c61cb40e38138a69f098c4278788a69b097c8585307802e4c1a9a5c35b0f8e0b12613cc551f0218f46138634a693218c4328fa2a68f35ec31a861d17394d1627d8573268716dc27151eb847e47aa9a0c37111494c5e13c9316a67f1e643d087c105114cf608e8664a67721c465a533984920e6299bc7c10f353c7e0b28f1ea5af14b496b5335867a0a22999c4670ae54c7e38c871701214c6e08884048613075c2188e9b06120baa77ccef90e2e23c44768d6325db0a1c1e0931b0cb23b9a77ccef900364c0c976849b093a4bba976d30311ea1e5c7374ef99df223d498f84a32642199277cc49b093a23bc97692ef012a026c77c9331876e1e82997c96d02d54cb608c932b87ce0efa994c27b077d4c9e1a782bca63b4c0c38c931c9df300642978ef8a50b21ec942532584fe318a991c115077d45f6433917ca64314cc022531f82424b4298ed3030e2e005298dc031078239bc9689311008100c624e80309c2f14d470b849109260252984d30526114c666d3879ea62f1f043cf53158f4221a44358016a627048424483c0a5ff14d4244848725fd4c4629987a0a61f0f94644530d88fe10aa985c27f07ca1f1c6e38e26a61307742f98341260f005400c8a34a60b17cc0ee8341002d4c0e08f8664a603122404983dd090e3e8c1de52ff802e4bba97ec0d514414bee43a88731f454be6434886b1f454bde4c18948a5eb1c6409087970cc94bce2cd925692a7254c21452f187be))) (q (q (ReplayFast.packedGroup 6 0x52a2a5cc439083952de2388c34a96b4abc40654b38d423b3ca58c01b24ad52be7e28593294e52bc34f54a782e205eca53807aa6370f041dc931b008152be3808920a95b1a6ca5286a0a0bf417c3f1885f101552ae233880aa9532d94585941b1fd22d9aa53cf79012d14162828467154143565d58bdf1a322e62702ce0521a951d61dd83b900820a047d145058a0a340c9b885070f8a51d4a07d40f20a552960eb93fea81f1b644728911281d527628c86488a0b51d43d1948f293a14143e284e5282e1b6448d9496a70f351c9c388e4a82f246c5c34505a8ea523ca4e8d0307661394282807700f2505c36c87a329474eb4764d3bb1d925252a0bc6fb0dfa37fc38086d90f46528c3f186a11d9e520c00d835104f60bbc1a1884911ca505aa51c6a10e4e520ca50c2870781527e00a90cb01220f02a4ed48f28ea0ecc3d185070ad2156c3e287db293a139436c9492a93b340c28484670d4201dc767872703ae006c330872301420a2c49083bf29370f74a255493a9264eb2a4cc6390c362e845d58d471749525e4728b7f16f6212c6a38bdea927524c76488e8a92b2dbc2388b569d9352442388ec8a9272dbc5ef8be716ae212c60a4ec99d922d92a48d49116993b267648b68a9232d447778ec4a91f340c9b8548da0be1414a45c5c50d35522639382aea90b08cc59e547591f2141c2b489050ab651dc48394748eaf1c4c38a8756a90700540c054759b2a1e8c5c284e516fe351ca2fcba1270635eaa22d189178536563e28506990f2dec6f78b7e87671dd41d94ab597b6212c5f143b3956a51d46ca83b3190e1714352850b0fae229ca2353ed8dfa17d21d9c77507654f1619c8333062d4eae9e28ba687672ad4a3a83b31b2b137c40893e71802109c35181dd1b290ece64385c50a1615a49f583b328ea137426f8ab50d4a13949f693ab28be511436994092906120400c870d0be9520e3648924a88b125c00c87132889517ea04945f0cb54eae55a947527da321c2e2850b0ad24fac1d984dd09be1a9427293ab290611ac32d891f090200642fa884911ce5222a41c7a3092e51dc00c85f510f638049fa876928f735ec5d054099af62e9a9d5d409092e1c4c00c4423969a0f2459943b3a8ea137c55a8c87084630cc1d9922b85be20421d9c423156a321c61986cf0d92171428587db0f8a15ac2b493eb28ea137426f84e527da244422994830f464eaca3d84a7003e00742498201115e03c41d9840524554eae235833906664eac18b4423990e171428587c5156a51d426f84dd27d6520c23584e50f46521479186a30d96109c211807b18524b0c9d5c223275552266bd8baca90f17d400c5485956a51d426f84dd27d6520c27281dd28124f9c60088630031520e24b849900321c4c43685f4a9031f4c3ed8504a7db07749f6547f9dfe50d447388e91946232c4679245088252048dc947f0dd62f02a40cbd916364dec5a8547fa37220744298ab8a7cb2d6459f836127c951f605a8662a8f751ec25381d903ba198aa3dc4930cb61c34a09c017282551e638988771d4d51de387865aa8eb321ca39c7751a0551c69f382df101a20442cc8886a8df35ec5ba546d83b23e8aa35c2df062d2ad63ba8ab4a8d31a4c40585f3110d519e34988f3101551965b68d351675518e1e68c34993f00742cd8c9ea0972c8c59f904b16095186365807aa8bf0774386809300320d043d0545ba8b62daaa2ec61b1755516e69a8b38a8b32c949228c14a893027ca24545796be03fc57654559ffe4f0431a545384420262a22c8ef0be936562f98018956b365464394450d2650ec0ee8d03003e2ad400c4eb785ba3adc00b545183b207540678096a89f10e4594544d96de2d5c5ef8e7f1641512e7ff8b6916ca2dbca0d91f8a893028425447579be2006400b80150ead4fb604f81d51bfe1a8a6cacc8711ae321c681846708d613943d18d9527da5112a23d44117d9502636c9408a88b321c2338d03003a327e64f86a2a8834fd446553fd9af62eaa6cac01d193e23c43514c9f834a07540c04c878eea4ff464f8d9508d6119c9ee91e50d36510440588f30be6006464354438fae1f2444354418682300404c543f802a321a9fec77527f950f67568014a7fb327c6ca846727ba50ec9fe8ab50d354ff623393fca8770d044054c9f8eea327a643cc871469507661d941d0d3550e600a85eb23c950de8dc8b6706c610e43f7913ea86b2f9c5ab8bdf1bc62c82a19c6650cb619c405a51cf96ce473c5855431910a0252097c5b9025d50be393869c8ca32e9c9bc8650a85b508c5c3542b804a284aa14d3c116be35fc57654278e9a46c21d9c15907660582a12cfff16e131a66348a22a8472dfca10d1b916f9507e050849ea83b37fc26f809aa83742b45935245a48a2cd2a0ccb5907922cfaa0bcbd7175a2e6c5f094158a2e3302a09c70d0032005476d54119f46047c2978044a1b72dac86d8b38a81f2dfca06c84b16f950263d1846b2775500e5c293b116f54fa626e8536a7c3033409253df97ce4e1e4258bde993f22dc9ef846728061a6c47888af118e4f849ee8d9509ca4fa4a04847f0966244c25b85210d4205fc7308c9f00321c349ac938702b615a433c4c9f8a0e327c2b48edaa8131a6c47893dd124a1bf4a0453e988ce500c34d88f10db224449f4540b97ae2fa43a393a2a80b) (ReplayFast.packedGroup 6 0x22bc27291e50a12168c8f491c9275a1a6c36c9530aa072f0c6b08ba4a88b005c14093f083531dd41d985052aa21e8c27288af23ca14242d1894f0a0e4fb43ed91e9239238042b593bd1832540ca3b801705c210a434d8391044606a21c8c76d28bd06a6223945f0db210cc00b93f1050204a41ca839103525114ab0cd512ab72d5c5d591011605517ea2f8bd4a3d3279c4fb809913d600d44e78a510136025c52e87450d7247a43b6861f0c422884a48c63d0332233a9f6c94f0eea1414457955123ca13943d1802123923804a5f494f8eea14242d180790a0a22bc28383b32aa247941ba84e50f4654ecaaf93ed0fb6253ca488e010446094c10e8429088e1db45bd54918f46139428283752aa222bc8f287750a12168ca9d955f27da141c3ed894f12362414aaf953b23ca1e8c5bd8b870d361bf4a488a051a8e2942a48c01727e20a045ba861b1c022dd43b694b3193250d40148d470ed252448468ad317b2208c70e929d9b3e30b24a7c4070d021fa48e4929d13ee27ac01a89bb139e294453487451af6186c3b686c30c7208c44a48067128a22944e8894f1492345a9f6c5052aa2557c3ba93bd27d647943f0955b0042472411f86d327da5572aafc17d0e021a72aaed3f104ea5382aadc6ff0d3555660688638a7e34fc400b555790c24d8aaaad1c90136554e40594fb110d55463ba8466aa9f5474092554b9d8a2dfa38fc0a10e3d54de14383b88a0b1dd4aa585050a0e1f5c3ee954f27ae141448c954f0a0a1dd428387dd0fae54daaa7c8ab0a0954deaa595369b4753ec8d68da2a85f50bc32f554baa9623dc282554b8a0a13943ba8507277a15a4a3b89032a9622aca9f93fcaa972404aa5554da9e22eaaaa5d375170955265f686b9178943be8778bde8a0b1dd42825547a8ee1e4471b55458a1a2ac2aa1cb8d173e2f046cd8bc2aa83241c5c1553fa89e233aa9ec1151f4554ee37d869aaa73388c5ad5537970e2d6ca9acad1165154ce07f8f3093bf2da458d94b716a126de425874d1562355c472803d064e176c0e4894b13be26dc37c847b18e62c3c6588b2a82830ee40a083c0aa632394a97884b17be2e8c5268bc0aa5f2f9c5d28a4d17855116a228be6aa5b02447d183beaa572da46ab8b66aa532dac5688b38aa4f0334020552597c22c8c5ac82652a472fa45f0874d1ab554865b786b916c5547e7cf93a8aa3b076ca8e5391a7222fcaa8ec1d30d3946b62cc91acaa370b64a8cc34b062d52de1b483cd296d514e9579452aa2f4abc11055158082010c3da51ab8b3246aaa89cb630dca2d7aa88c09f29b61c4434f550f8b32543637e869aa8a720346d39453110d542e34f86a10e2637faa84c1c102d93f463a78fd0aa0f2e7c5988c9315ed541620e841906460b4aa81c71507664452a27d44f16b5319e6338a1aaa030ab426343ff87fe055a8f4d0e923d237c2a7fc07502ea026417454fd81be18e2a79cf1b158d53c635c8b9ea99b46245e254c1a5ee08daa59c639033618d2a47c0951dce2a42282cd030a0a119c7e25429820a118a9b8cbad16b244045824a95a8522d02282ca950a0903260648040952b340c23394b30d35159e1b48b428a0b340c28283b326e21b642b386ff0dfa1bec6ff86a1152a51e63f0949f29e12a5636c8509152a01dc39394a129e1159e2b38d0326e21b6428283b328f21f8423386a129a61c4c387949f115e3814700948da3622e9aa3cd4790ace141428387cd115e4f5aa3cc5671a064dc428287130e1e37fc35094ad09ca142428380770ad215ac47e87270402056445793aaa1df1ae45e04567a8f2340ca478701291a1a7c2b4856721dd523e282948f28f253cc1d994cd0db21bf4a6087e129c253f440694e9909253a2a7ec33729e234245c054fb90160cec40854c1a982523aa7cc3370f415336282948f28f253cc68183b309ca1e8ca46869b0d3e15a42b3891f0b32164c3a1819f098612fc262807b0e4e520c1dd82d9101a0c5c424887504465332a7bc3c907aa2baaa66cbef29ea53343b654f596ca30545a654f39a061bfc60d948d0d361a7c2b485670b261d0c0e5819f2906535c03d54798a0a51e448e54f197de53be5a994ed9d822daaa75cb671d822d3aa74c8e517dd539e174880ca967340c284846700ee01e4a5954799e461414a4794c10fbe159c2ad94790e2a340c284846700ee1a8440588792905539613a8220a9c72d4c59c83c90711538600a94df802e0082a6ec23d0441536e04e8887294d536604e8886a9af21e4a6ac2d91019533e0bd8096a99b1d145ed54c79ca63aac38a88ed14b2203419b8094a9833aac681850908ce01e44088fc5255e495aa5fd3f5297d523e28283b309ca1e8c68194c72982523c36c94cf0e021bf437d8dff0d4252f4a4fd4cd293d534e5f794d1956a2392a67d4c11239533613d83b907820fac9f054c990fa09f43d054c78a0a1f9c2ad85690fc20ecc3d194c72991532e7748ee6a99313942848467116601dc34d86a11f8a1c9c36c866117de532437e948329423b22a64cbef17da2daca0493bb0d7211c45bc8c7f1695531ea3b94c4a97723d4a5d869aa98b4fd427284670d361bfca048bed27061da4762889f23d22f0aa61c6fb0cb553069fa84e50f46340c28384670f9a1a6c70086ff297f511c5f68769270552f67648beea97717b46ff54a99ffe)) (q (ReplayFast.packedGroup 6 0x502c43e88fd29921e8487d87e7050e15a42b593aaa81723e43ef87e109f601ec229834911da500a73bc1a909be1a841c88775115e1d5c7e284dd003e0ecc272940b00f213ec73b87df283a1134a85817721f61b643f387df003a03c4a8c870d003209f43d0884911ca2e1aa8cc7e70fbe1c8c33c956b04fe0ac49d5550b8352137426f940b0eea13ec73b87df0db21f9c7e286fd003209f45f795079b221e82a0ec429281f0bac8bac33706761e8273bc1a9281601e426f83910eae137400f83b31cee236444591750f41502e0d484df0d4205dc1c88775115e1d5c7e286d909ba132400f83b309ca01ec28582f308a6150421482d7003217342f9870d0dfa502ca04892517de53443c087cd0f420a245d394f3192a3ddc30d80f50c924b2428f95071ebe271aa05c7c51cef06a426f8757281e0e4266fc91116fd1ce63ed93a528150e460d484df0eae1e8c39c870f0eea53140d484df0d4205dc3ab87390e1e1bfc7e2871300321dd436c84dd07661394483886f21f60e443e287c700ae1e8419b828726b2517c33c842911660e5421981592ac22dfa1c8c7750db213943d18e010722088c66f84fb1cee2eac30d90d49cef517c6a394ae99bf01ec16b834d062e471c459477986620c5a39cc1a909be1d5c3508fc50ef2337c5c087751cee1e8c27281770eea507400c8319076653e403d85a309f61f9c50c834f275a2d4c48e86fb2a160fc439c550b97da4fd45d388cd192a186c8a48c991c3a2ce485e908d2add53e616b8428a9a75524a044dad85ae546266fc7790352137c3ab94ba8ef306a426f87571f8a1a843bc87bb29a610cc66f84471b59534e3bc87c50f76222c26e801f076610a4285807929f20baa9c3d10115dd4dbe42c89f31ab91de644c888b02ee1b641d984e50f461de421287751166471c22384fb124255f437d8019295e0d0caa8825b1a8e4e5a3bcc3b309ca1e8c3bc94d3275a10a43bc86d909ca1e8c9b784fb0fc6542c49086fb295e4e1caa8cbcd171e36045d0550b8db2246c66d81e1298e4e1c5f38bc30d721cb29b7c6d909ca4dbc03d54d38ef222caa63d37311c952be5c98bd91b022e92a40c8c90c79500e16b9551062d4dbe16b940300311de6272877909fe55f403d801905ae4b0a6f3cb43079a2c326d6d4c717093656823950a8eaf3f148d694fb003106a645b81a88a0b245c05741a98eae14141d9936f03523654a6985b922a936566ca81a90eae4dbc8d68de71b5a554a6f3c3b30a0a55a49b741a98a0a1d5cab281a9290216e435084251116203a0d4d565076614143ab936f1ece1dd46ca81a91bcd3d9e8e486992a19379e27294d30b724a9c7b394d30d3210c416f82e5101201ec2258de7295e50e2ab2d36f0db21d5c28283b31c765594a40807700f216e48f28fc50132026caab93631b224c1aab2cd950eea4dbc3ab850503520ecc27295651ecf3d9c6f355658db255942dc928ca2ab534c34c950d08620b7c172807b035a00848aa9438aae3554cab4c699085555968f295711015534e3508425102145560ed80ce9ecf1c540bf916d2871379e4ff8de713d51d5e8aa8d950eae3d9c36c94d31222411c5c353a59c0223945bd92450eda4e94119884b1635542e5eb8be91a8e2fd2a69c775035222caa01c70d0dfa54c27b3cd950a0a3d9c3ba83b309ca1e8cabc82db0852114c2249402a2ab36543ab85051ece0ecc8aa94bb8db2534aa0ec70d0dfa4fb28aad5692af11d5e8aa85051ece1dd40d483b30f46507447c950b02ee13943ab82e10852241c23480790a1150761d994baa2ab1414a85817702fa3d9c00d87751b2a06a41d984e50f461f843ef85690ad6156ca3b941d0e261bfc00b82e1298a455410080f1293e4eae9ac815927555076abc82db085210cc229844927ee2e127b3cd950a0a507436c8f6723ca27dc50295650a0a1dd4a0e8f6723ca55fc04c84e50f4623e43ab557fa83a3d9c8f28020aafb1b6438686fd2af754c4a8f55798d361a7c2dc817700f555de16d84292aeb11245c0556785b6559c21455659c8628d282fc04100860f0c1e483bf14c1365628283b31b2a3aac503877520be559417380172ae705f4218505f8f8a1f1c82f55658eea5594282536f8d3616e49b755719b2228d2ab2c02108ce47926cac7751b2a5592ab7c43f185955b65f28bcf166e2c6c5a882331ed955ae2f785f30f4155a616d842908a6559e224891eaacb1dd428281a9076613943d185090a0e119c9de80790f9a47947e2869b04b20084ab1870d0dfa17cc9f687a11cb211345c05563a7e20a0c00b555f85b60882aa8c2a706855216a428b20a71b2f545908b3d271a2f9a9f6d3ed28bd551e04c809b012e50c2a97cd9b16e554361738430a98f23349dbcb7b23d3205c5bf41a9a8e606a42b487750a0d253e5fa8bdf17562f9c9db8b98835322ac3ba8507115e06a43e2894f23d224729f6d4bf0e8e54ba8f4c7750a0e06a43e288af277a0ecc3d19547298e53124a7c7750a0e06a43e2850900f2141445783b32aa247943d1894f23d24fb422384292a1a0264175550d888e10a4aaf8e59043a54349f853ed8f8a247a8f4d53b2989253e28295510a0e1f148f291c9004106a63ba85090b4614144578507076655448f284e50f46253c9f687db23d247240d495630d363f14386801705c210a42239402aac7) (ReplayFast.packedGroup 6 0x3459a8b4f1782110474384771571003635288cb119e0c0ca3d800d15a62a3c5218b51166e3a1c23b84411f09003623586a5119e10cc21482c910961d345588d5711ca200401e850d064e1bac2698665191e0032a3dcb151786378c5a5546f9196233c18182eb06320264271850d28de2cd45a78bc108823a1c7be8ab8a8df232c467830315622b4c5478a4317262c6c5a88bc3166e49447438f7d08823e043a884eaa8bf3584aa154558a762482006cdcb0d0210ac21486970592138c40080410b06081c4e8895b001a4644557542d8d4616ec8e3940d885610bc19c82ea8a77246c29d49b7936e46e2a01d40316694e965c98b1b281a2cda98dc66b03f61ce229dc53b0fa21f4c98d88b1285a11ac9d287a32a4a548c12d945ea74b1e8ca11945528be096c5be8d57174a52bc47193a4a8bf0ee41e08405029a051c39c5455a846411c5be88e328d254bc5bf531b916214ec34f817d0fa254ec4958c3b0fa61e8c332865b01ea19ac20281230eee4c6c12d83b9084e1244a10c2211f461654020531ba6362f745f98d5717c94c6ea108b2317362cfc98d8b04a843508459b8d5716695086a018d5717262c6ca06d31b15f9500e58c8b9115f64c6e06f92dc8eeb0c44234453b923614ea39dc3cd26f514ee5c287a303521f4c3e886c70d9601ec39d88b116ea4c6c286853b0a7a007c0508b7f05161dd4a019409878203d4847531b8d4a2dd44678b7f08661dd498d540396fe5494a06952f16f94c6e878842902fe1a5c0be830709c610a416d82d70ef228144fb809b1402279c98d874d0a2e4944898473b8fa21b1c365807b0d4a1cec4958b7f28061dd62358774a807310c84fc6a302fe0b6c16b80450a5e0eca39dc73b0cb51f3e188842c8eeb50845c3455b97ba2ac45f24461a5820c5a1d9c01902fa1a8a0d4c1a90692156c2e286a509ca1dd484f850b0ad21f1432d9408869322dc3ba81a90b8a517c2858569213e1a94272834928ee23f4a3743498eea06a42e2855b0a1615a484f86a509ca196ca04877508ce06a42e285090ab6517c351801d0d9e0d240c0809d0d92427c28585690cb630cc3528aa10a161f6c284801f09ca1e8c70082f128aa118496182230eda51ea1a4c77508ce06a42e285090ab6517c3518c3327d6427c1d98453245605f43e787e10da617d400c834928051f3e3ba846703521714284855b28be1a8c0be8c3308a64fac84f83b311161f3c214545f835217143ba855b1e46142c2b4909f0d4a139432d945f28111de63bc828aa8e73b545c343ff80ae0ffaa34cb1117462e945a382652791517e48d946ea76335ec97553a5a7921e3428b8b92988734dc21447cf85ae521a39ac0450082198a12ad2ab05be38ec12a856b86b24aac18b455b8ad606a434a85c507661cd43e786fb0e1e1c3438893a50ad2156c3ee86611f46524c9d88c4318654ec636b81b108554e960d485c50eea142a3ebd2ab08591f3e2b587cf11ee1f3c38a87130ad61cd40d486930b8a13943d187750a1614243e48019120653ec5bd8e0127ea1da23e7c56b03521a9427287cf121a51ba3e7c7350ad606a42e283b30eea1f3c38f85090a161b5c00f87dd0f9201d4a3482eb2146524a3e7c7750e6a15ac0d486930db2171427287a31a06502c28594fb0f9253449d647358ad606a42e287cf0fae142a2b5d4a3274a1c3c1d981a90d2a15ac619947328f2310c39a84dd29761b645f794ef11ca212478153a583521cd435284e528111de619b87788e6b528c39a81a90ad617143d187750a161f143ed89110db213945c388af2749310e2298c428e6b23e42b5c4e50e6a15aca69870f123915ae0d485c50e6a1b5c0d881ab29461a5436c83b309ca1e8c9d8870f0eea142c9d687c5085615aca4b53b18352171439a94a30db21a9427287a32952241c3ba850b0f8a4ff49d8945ea9531394a8f94a90a161f14a9854a989ca1eecabd47358e6a06a2a51d473003e06a434985c509ca300461491ab29f62124a05947900321c54a51925700ea1b5c55095530eea142c3e686a509ca22bca2a54a38e2a1b6416f8c3311ca547aa39d4730351526e1f7954e8ca34f1c328549391564f5aa3cc70d0e220062a0ec5f31109502e37e870100314fce35c8b4aa7571ae45e14dada55636b403d41a9916e06a2764c3e52a0234220d4c1a909be0e4434d4d9586b60f942634739912e1d0a1c8c1a909be0ecc27283911b2a1a847e287570eea22bc9f987391d923b3e47e8b809d9313947e286a127e61ce476494bb0f9a4f5a764c6d90dfa1bec5f794790f9a54a239cc6d90f4623e448887c50e7139de7cf8d189b2b06a426f87571b2a39dc38787a30eea531273bcd950352137c3ab89070eea13943d18b8516f647a4aa54d958352137c35083910eae52b47e283b30eea365448f801d1d9e067c03a8fbb0db2007c2728e7704a62fbca9494ef07ba0e6273bc7a3123a1b6437e8019069e131c1f294bc9b2b13941d981a90722137c7e287570d4200747dd8ecf033e1dd42b584dd0f4636545c389210db21bf400c886b1e063b226cac6d909ca1e8c6ca456b8db21e8c48d8dbd0ad61f143ed94a907ba524a2b5cdbd0f4615ac3e393ad29363b222b5c7a30fc60d6c26383e529450e460d484df0d4205dc1c888af003a03c43ba8fc509ba0ecc2728e770e261c3c37f801911f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f9c2cc801509062e028e9d3fd0b32474c04d53fdaaa6166c0104251801a09445f753e191622cfa128c8b104a14e860bf942d18753fae29284e284a3003455a8feb1b9e09428ccd1a315dd427e34f869b02ee163c03d4daf88922e0a128c777213e09440068ab50da61e8c690817702fa01ec6d7919908520884219825b04ea005c2c5869b0d4a17042fa850d119e1e345ef519982ee01ec0be82e1002e162c8cc4daf82ee01ec9c993a1085210cc5f680210b1e36ba9d0c17700f60bac04c858f23331a6ca30891ca13f09443ea800d035255dcaba909e9b5f36bc34d509fa1e205f40bf87a308520b5c18293a1055e432c02085950d36138c801909f27c246645c053a182fe2ad44728ab511ce07249d053e58d4a15ec34d53a195ae291c5ca8bdb17c600845a9874d1aae2ac426491910a2a301a9c9c17f187643c421586a328c206c42dd86d684a300341288feb8db253424a9c43312a53236164842884a3003464682511cef05f4690d0f1001d323655a8dce84a332340068d2114ea10a421881a30eea01ec128821b14ea1f943698e77002e12f41a14e7783521e8c73b4d2194ea2ad41888d20991b00343ac8c8d17d536b62248e592abd32363f28ab503521e8c6e78dad001e05dc03d8c8d040e39dc00b93f1288a239418c825b1cb22fb477f8b810866233c8c488e70d4a2f140e4860b1fd619cc333942b28d21bd45ed878d1aae1e2401e8ad316362d4445090f712a93fae25f87429cef2ad4300858b0b964e4ca30850d0a524e845589502991b2ad46e7800f1cee3232007c00f085539de18c8541156a05fc0bb809900f613242d1858f0d36138ca30850d0a4a534c9d084f9137e2ac4a6888e715a62a3c5e18feb1749323664682eb198936b63f281a900f201d473b8dad123d39de55a8dcf21e205fcab38c8d8516303c05880191f463f9c50283c10e9a2b848984c0f981e026a006c7d30fa20034522945f191a4c1c5f08b9b27ca1b643888e76a7cb22c4522945f260e05f49f2915d0d3e10ac87881b126c54f96235849327c91f3e53a87cf04a132369fe800d0db2532416f8c8d0e023a6c472884926c6112c4904c8d948a517ca6482e705be00646468849287e202c9b1846b0d3210ac22580aea9932034a62c8491919525e0ec9496a97b06c421754bb802a3f929fec8b127f9525e0d780cea8f7186c6df53fd801a517c52287d10fa61e8ca3d9497036a05f434f86a30d4a164c2cd94bb149e2b7c5ef8b2117322cf45d593fd0a2e35cc30d908f1f02139c06890d522b203d456480cf273a1e3452891bb10923de2a5dc6a502fa233c219928d085e11ac24182df11d22dd4a3086e516f1525e0588091002e00647d1801525d6279c50085170c36346437290e9292e2124a54c80d05be528ea3092bca92f239c3c6846b04ca0f045305493a7ce39a2a30c6c728c151ee3e8947b290f2914a2f819702fa1a8c495865b0cca045c33f545fa7ce517a89ed13d04a151ee522947b08d64f9c473819710920764405947f92561992a3dd45f032e05f48ae924b21e24d8aa2fc8651cf5065e00c8fa3032d29162cc8a449f8f246c577400d9f8e1f445cd87d317d2517c006532b88fe4caaa2fcbe10db2517c73bce771759517e5f087a316461d349a78bf5153e294c57186d9080e1bec386871117964c1c6f28f390d72233c465872d0866207c0f091510376078c5c39297160a12041ba8dbd07ce4f927e3c8b11f8e003436c87d128be239447494af17be2e4459a8ba30656214430d8f7724220714a3d86c3157241c621f9070a8f735cc46780e1087e2ae2a2fc8e5109652ba7e3c7d1001a1b6437d88b11f8d515694b88cea7532f747218be49f8f239447494f306564914200884b151628fc5ef8bc1128e43bc7e3440191d2239419594f3151e290c5f38b9317861ae42008d269367215c4a8455b92a2265c1a3453b92362df2006c7d10fa61e8c29d9455001a22c44a7855b17c254945e5952317362eb459f8f9f0d7211fc12d85170c9a34b407a932b1609156e9d0855b174a2f0c37294ae8ab7212c5588d572a86517c47285db2a9a2afc5178b1117122cb43758f810a222b22006c8b128aa14ec3e887d3080e1e8c0068ae314a62a7c5f08be917962c8c5cd8bf5167e1d3435c8f811d1e233c465934f08660c0c40e892f129225144d9855b08fe10a4164946f12623d5427393a8a8df089ca10c36504be08622adcbf3167e2c8c1e98be127ca2d6423e836104ca07141d6400da8aa14ec3e887d30f4600345ee8b1f17ca378c5aa847f17ca2f742ad8d570a1a096c32d932d0cfd0036a2a853b0fa21f4c0d487a3001a1a6c49594210cb6199408c867ea8431e8c29d87d10fa650d40d49455001a1a7c34d892b1876196c332867f02921ddc0a694211b7a10cc46790ef0d7251eaa10c17d0902109c1479420a807165404d53a58b2a0062006c6a520060034a0188cf08664e92a01ca4f15be2f245ef8be716422e6459e8f7d10962ac46ab8f8111ca14443758ac8a74b11fc215842902fe1a5ca018e591f9a0f0433f80f5274a196aa01c2eb066e02641e0932d09c603d49d2c50d274a2ac4a01500380f2400a006c6a5286a232c467830328fe11ac219842b034a1b5c03c85a308d61a944678433085229d4215817d0d2e05fc465830328de081c72c93f10b9a) (ReplayFast.packedGroup 6 0x375c0068e2d1c0a38fc764c47116a5397637a8c729c7f2ce45f68c67887244fc40a8c669c5b00340168b6a874f145c1d38e2c9baf003401695291bae2dac55a88e50db2239c23582af16722fb45c08d350d4a1a7c39380cd03a63eec0cf8ec89baf2dac55a8d5b982a2d4a62dcb2b07922d12016c00d005a22c45fa8b710fa22e6c3e98b2317e62f8454f8a5315c61e8c59f8fff06c610e41e98c5b07123dd482580d923463e7c45292111fa1316e5918b3f07a62dc421c836317362f8454f8a5315c6015c5ac82651eba316c1c48f752096275c11380d101ea2e1c0fd81590cd62eb47cf8d5b21ee48444a4402d916200b2691c09714ca02641ee952c817f05d434f402d801a02fc41487d3005a348c5f845ff92b627642ff4d2396762db41b18439163e32c4633c41711ce277e1648dd6805b003405f8829148a1f443e987a3005906f60e381bc805b1a04691802d13be319c5678a8b17be2c6459a84391a6a32c41e988e711d2328c8b44c6787361a046338a63154e2c845878b07162210e469a83631f8631cc424880d05923f3420e88e3200e0644710896f037d31ce28b88e718e61e3423984750ea2475a633ce3f1092215442b880d05923974474903321420d8c1e98f351f9a319c20b841f15362b7c5cc8bab086e070c28b9093185942865958521165a145ca045033843e00ba7e6c43906c6105a72ec8e319622cac6c08b2c9c7f239c235847519622aac50d8b2b16522cb428b8c731f8638b43c6874f01ea096c56483bf01f20f9c57449df8d0250dc424880d0592277c5ef8b35087239724efd4371dfe21544ef8a63154e2c845838b09087211c48198ec093bf3bfc70289df186a105c59284392899277e23893ae805b29bc5598b6f16ba2d9c5858b2716be145c7e18e3f073600b442488571016166c9e0908f225e256c4a589d912d62d6c7e6926f13bd3f361cd810915da02dc75f94b513c900b67e185171c5a239c472878d038e00b271fcfc30a2e2c9c1e98ab314de288c7028b41186a449c928847712aa1d4487b4d239a4638fc7e68b3516ce10e41b18fff2346345457d4fcd9c7e18fc3408fcd1ffe1c9437d91a32a324284424880b0b3624ac9818665024252d40205519960e2b9c21c83631a2942864738cb121422caaa85c3d307ae2ba2850c47308ea32c45558a6715d2012485088e49f9b0e6c5118ab316ba2c9c7e6884910ae2034405859b1256542c36c86fb11d22d8ca90872d1e72233c0dd8cf6aa174c0c33289e502424aba7e6cb2716160f4c5ae8ab314de0e6c47288e708d6542c5b1951915da54847e6953eaa331ba40e483d300924104659550b83922acc537863f0d021c948d18aed00924104850ccd5195a14542a9504184c6410271fd0a11c7e2d9a850ceff1ffe1beca1b8849101624ac32d86650cd603d405a8f310d3e4284592543791ce305458493af99622c9271fce051dfe18fc5378ab316162d041328c35224e0eb423b80f51c7e212442a880b1296166c495896b0cc231ec33294b50df6279433f80b70256042a0dec1bd0271277e02485ff8aa2154c2d585fe817f22c405f440b887610f42058f6f1e4926de58583cd16811dce3b98348817f1e8c00687d30fa202fc5f08bf316e22fd45f48b23167e0d8c21c83d307123cbc3178d34817f1a0405f8adf17be2f9c9e994350e4a0e6c4db40bf817e2c7c59d8b6d19624eba05fc68113be0e6c05f8aab164e2cdca858b34817f277c1cd8681017e3ffc69a87252a3250dc55389b7163550de21c8cb107a646e447388e9194632845698a8f052d02fe5118ab316ba2d9c5858b692a56212ca1b8ab111ca366c28685db0a221b640e48b5f15920d9c3328f2f01ea046405f92dd15d9277e8e789df166e2cd45928de3160d277e4ef9519963254645ec49df93be212ca1b8c1519622c22691cb6f1a462cf2a8cccb1286d542e7ff8725136d532669a8b3ea87f4aac986400d8ee200329bdcab511cd474e224830b08513f96a348b989813167c8f2473b8fa21f4c006937b0eee22c48e9846b092e12542428499051e50e439d8fe50e26302411051d383521e8c88a87130e2a50fc8e9801727e20b8472c8907086205dc23451d38e261c3c29e94c9120e10cc37f870f0db211a40bb843105d60cdc8e983c12a0303d49fecf7716e9474e36c94af16fa4ff48e9903b2a995326214842b05d605fc34c949789c60262a1fc6ff0e1e1c4c29e86d921e205fc34c84e3287e0b6c1108dad0852096c21994af16fa1d343c593fda7fa2dd4467851728d31ae45c6543f94d227fc50289f7142a509aa1cd43918753f967f280aea80721bc1a983429fcb500c60c473ba26202c47f28fe70e763fda9bdc7d3001a22c4a1f9461120e3af4a34846b092a14849fd8b7d161a4dec5a1546988561a5488a543f920a400a9fecb990a2e2eaa8e9c8cf17be2c845cc8b570e9a4942006c8ad001945562498491002d094600a8a64801b094400691d32356554c2cd915508d64f9c0ee8017287d45568d595530b361a4c2c991552ae1474e0d4800d04a24ff4a2294692aaa474c2c9859905ce091440692bd00f6221c9f390a2a8d305fc9c98c3b0d4651c49f385930b3201eca4b8014a3a706a48e954458b36138c40585f12aa54ff6a1693fd23a550b68e482e704421664406833f110d4ff60bf93930d46)) (q (ReplayFast.packedGroup 6 0x4ebe36385ca953b208454e927ea57f00f401d878aa32f1d144a98aad18e208cc7e8876d125e25144a484ef138e26b47aa9197126148363a289531b3e31c447181c9244a1e1c01d85db1f6b46ac66a4373801a052c3f18bcd162e10241b94fb398664af21b9cbd506e62a1c5658a3b1f66227c7da90c1177e4e0c37486eb1a4e233c31a863718060c0c2d9920c9f6b0c6442b88e708d611cc23b8b6516f62d342238c1723a20f740be8e99148a54b27d9ca87159628ec3f485410f4643045df938327161b9437486eb1a4e233c1818fb310ae023c4aa8c0313de272441289ad0b663ed27d9ca87159628ec830878904c64afc7d98af8a517164c2e552138d8235ec2d988ca86e72f545438acb14761e8c5998373113e1d3c3a88fd121822efc9c18d271f02233c31a8931087e4a2a7e8c44124250dce5438acb147615048608bbf27063a3c37286e90dd63e04467843f06e6215c4aa84eb0c8327244d64373a0c21e2413184ea829700343d1814b06e619047e851f58d7a47d26c7c067125e276460185fd22761cc21a4c7a309ca363c1a44fd1979e380466f8fd0a3bf0c1c6b44fd197ce290c5478ad306ea254c5bf90b11fa1475e7bb91b10c36071406186490746023c23189b906de11ea858cd270d7237947fe94548c830dcc5ec800d179e38043f18cdf17ce2c6c3d18d9f155a1b645218a8f15a6254c32083c3079a0f5c5a88afd2162328c8d59069174942c65218a8f15a611ac4718f370f0e2e942ed91aa8c83367c5568a43151e2b4c3408b7f0c82328c48d8bc30dd63234047822904be266c85851ab8dee300c625892e991b1bac06b4647986a09941b586468c832ab45218a8f15a6238c3208c8d18971b0c8a488ce935b002c12f851d0f15254e27b88210ed1191e3c583af0c8e071c4a9464194862a3c56988e30f0e323486f84f70d8235ea1b9c14b001a1e8c1b98b19179a19046258a3f15162b3c1ba91f91a8e37bc6a882310b62067449b89ad11ca23a44288f25088519065e687a30d021904625d01517bd190651f8a8b159e47e46a38def1aa20bfc2d8819d00ce25144e88641189644dc375853b178119062eb916486e700343f187a310960dcc32088e5203a2a9c50b8b211edf47e46a38def1aa22ac46cf91b905fe16c40ce90de8c83212c70085411ede24444728ab70c813dbe4258e430db23dbc1688ade9edf38042a0864092733dbc269851d0b0626344e3464198e2355c55891b9109607242ed826504c600ec04789551372272423d84d51272229226ac5db0c82135428e516987ba0ee249cc37108262b242698c4686e700341b9840992222dea1b9c00d162e052c3f187a30d020dd42a08bd5150e2b2c51d884b1c022394558934f1bc641848dc85db154a07244df8fa512aa22944e4893906e6118c204918919a924e65ea8009017a147431f8d7329321b0427c414b829624e466f512f87a625444f4882700c24a241b38a1c9273052c49c9014a233243c9cd41fd8396067c0fe49398296244449c4f959562176c6ab88811a9646e40e4832721be023c6018f7501c226e4507847b1f4a3b561b088a4927300343d18d572372212c4728ab11e0238043408b7b16522c3444083270bb63e546589119046624e2207c3211001052e00687a302962a6c56f8bdf17aa2f9c59093df167a23949ab826304ca3b54558414b829600343f187a3081d42864ec91de9dab46e42ed81c9196232ca207ce01081e2b4c5478a43179e2f6459b8b1b07a64464119882310424ed45408a2909de3f4416ac6b91d1e3e044a68949132624c416a9420991b23943c3906111ce176c0e4895381ae3352207ce01081e2c6459a93b31799103e42589531c02323476a8817276a47e46f78d5108661fec31682c9114a0de42078b27212711fc2144ed5909628ec5658b1716662e848d8861b11ca0d9c64c86f71aae2ac428c8ac8991b212c1cd90931ffe3b548fc8d51102e506c21987fb08fe323276ac84b14762c5c5df938311ca1bac9a78ed52371424e33386fb2a8a196a4a9c95316322cd45e68f0f846647e24a9ce011096239436c82d1162e36245a6414b82962e1249ccaa50eda20644c5898d09960c842c18c4685a337bc9f28c4a82971e8c0068b7f16fa355c12d884b11ca1a04168942308d638040a583b90782101408c944b2716354440b8952829700343d18b7f16fa1a04168942308d61f8c30889391aae2ac412d850d07720f04202814b1e1d3b5646588cf1bde20745658cf7166524e6448834885a3508c7008b7b208e3b545bf8b7d286a4ed46cf91f911c6205c6ab8ab11bde354426585b105fe082462587fb0bb624e4168504b8a4a0112819cbdb1aae2f8a7e8c91b17853e4e98083ba9cbb2d9c4258b68801b22b400647e587861f94779402d9f264f3a006c02d001a2fba32ec6fb0cce197271fca9928e938b635181a5215d375e08880408fcb03ac1cc47778e9e1e1a328cb53079a2c72006c8b1001a00b432887d52a511dce33285630cbd19466eb802d001a1dcc7168b6b0ee21ddca2287e50f4638fc23582af01ea3f4472e88e30ca13976149839b17da38fc23588e51cba1b6469a86a50d3646b434f859329b6527a7e8c11f02420104a2985992356409271fce3f06c62ce272ecaab14ce2cd45958e5d16593eee0d286a29e6b1a946f64e2d805a) (ReplayFast.packedGroup 6 0x528c6cbc2df0e5f092418b404d912201344888e68809b013439793a9001a2f4c5f886d917ba2f9442582d08e5f01346cb8b3b17e200345e98bdd0e8a2c7c56d8a9714961f8c2a087a31b7a3f9c5e386b912a62ab4397501d82fe4e4c64884310e220b9400a472f9d1e332c4728067125e215c4ec8c030bfa44ec3974fe7923639a60268b829b7b06a436c90c51ffe4e445b684551b7a2e0c734939314b63dc68e48e3b1ddb164c9554ea790aa146c3c34d97809a2fc40068bd317ba2c7c3d18b831236365c5b68ea719962ab43a28bc712a62b6c54b8a4b0a0623a2753c04d17ba00345e98b1f17e21d145c1891b178e2ab46cb8b6d0f46254c56d8a9714961ba4375943518063fec4974d97888e3a9c14a8c170852164c6cb817d05ca291400c4ea7948a39a62408483297536f643186070a523a9a6cbd1c902fe296a646c2dd27c511562cd8fea87434aac946414b89aa01861d088a4809b00343f1804d00c22f3480a8bdf147e2a2c567854116fa246c5e090ef1bca349c47288e91efa2084411832b1b1d0186026800d02961f8c03084550811287635286350e5616ac6de8d9688ab20ac0d48c8d0a821e8c4878a1d08a9395600a8fe688ab2c545538a63142e1d144728ccb11d2215c23589ad0d6e1aec4578d8f1ffe0bcc585807b08aa4a3250ec90f0f4628726dec8550b9e1e1a6cbc6a5186618dc396872b05e647ca50ec54129e61d144728857257e2872646c82b0b26183436685ca943b332c6388745205626b435b86bb115e363c538823106063fa431989111e020e3c59449ad8e5a1cac89d895113a617f427b85af0ed11e162c9860d0b950bf694692b926d90186026800d0fc615040308a3b15962a1c5ea90c1177e4e0c6f28d27119e2394665872b0606215c2d78d8e80c3013400687e30a821e8c0308a1714c62a9c5908c8d162a379454e8d271b3e332c4118d8e80c3013417e94f300c10dce6658f2511d109564e985fc80c30bf43a2804d001a052c3f185410f462394424885510ae31c495f88e923ae0dcc12a89ad11d211ac3a283490a821e8c3c28bab0e1a1c446f8806127a64aac73440618e2211ac030949507ba38fc79b8c7f00a6195444b857084ab01344728849029609544d6c07726c109563d1800d0fc6150402682fd06e61d1463892bf11ca215c42a88e923ae11ac0a587e90f0a2f245d589ad167a4f4ca428d971fd220542d984ef04aa44bc95e81bb1ca926b623592c100c252541ee8dbd1e6e31fc0e68e351ee21a7a3c2c8e908d61d1495f8c71153a2ab48cb90b116620184323cb630c833c9429dc6c31dd90dce3a28c71257e239442b885511d2475c5c28b79153a465c85842fd809a0bf41e683d728121d143d192bf286a332c474891b23322dd47bb861b038a22944aa80c312d2042217ec04d0f460bf437d83730a7501869608061182d14eea1a8745257e31c466588e923ae246c5ba4373814e02ac55f829d0c361e1447242fd801a052c3f1804d28121e8ca1a8745257e31c466588e912362e1417e91d716e90bf6474846b19961e8c3a292bf0c224d242a0863f0c8e465c7698b29052b471c9464061885205dc9da404d801a1f8c1b98295202a4074487804d079a0f5c48889ac809b01344888ab6809b1e8ca1a8745257e31c448785410a7601840328a7104620bf47f4829f09de40ac37486eb143a2544310893b009a035431b8729114a030c09a453b8f46243c2a0864120550a561b986d9001a1f8c2a087a3052a2b3c5458a3f16322f7c29d8bc121de4e6c69386e90dd6233c4108823289a51547c783cd07ae2d3c8348afa9f1f3e3c473831d064e0a62a2ac2290ece18f431a81991a9951365458acf12a2515455c5349905a06a49d9429586e600343f185410f460a5450b8a63154e2c846468b150dd21bac35c8a9d1a4e367c4118c0312a25264497911b93a6446a646c91b1619191e3338ca902424d244488c8c852b0a541b987450db200340a587e30f460d2432383cd07ae51349ce8b5720d22c0aa26d435155a02a454e8745257e31c436c85410d025264906944d194646ac5cf54998dd21bac35c89511fb2233ca2ac9d3032a514e2fe8732a89b2d2c8348af6935b1b645bc8b4315de1b948348b748c8f1e8ca1a8745257e31c43f485410c8e2b7c9ce8b85179218fc37486eb0c82300c4a8895500c20194538823105fa24ec4e4876d053e0a644d684ef009a096c1328fa5225e28745ab8b3d01aa0f7431b83bd0e52512e07a81348c8f02a43235437919e42ce0ca87328c8f2ab454e87a3286a1d1495f8c710db21504340864116f248344738ca30c8e21248d58fb516962e7c8cb81b5166238fc32d856d216538fe1ee85290a4a4c0471f50b387ba3a9c981930114fa51d2646c65b0cbe14a4292811f296a1cd2320d4350e8a4afc63886e50dd21bac646864112a902a605680a9158e1ae43994295801a1f8c1b9814b28120a54859543584c6215c91254218b6a1da2a04c91b156d0a5654e87a31b3e2ab43a292bf18e21c94340920d11ce328c42491ab1f6a246c14a83cd07ae2dd48ccd19916850a5648d8aad0f461d1495f8c710d02191c14a8b74a7cb4b0423f91d108524ed616f807a852b06d43a286d90cce246c5a191a30cb632a4577850d0a52149408f878b14ca06f4a5a8295102a1daa9d9c82d0b26))) (q (q (ReplayFast.packedGroup 6 0x164c03d817102ea54644f54a69809a00343ed8bd525e629749c18b7b07e2233c2198a692962164c495869700f606bca6e80ce94d34bcc4f5823f073206bca6d4a5d83523f9ca30807b13fa02fc4f549fda35e546215dc4610352035c3f4804d0fb60a4c3d182bb149e2a6c5ef8b9916de1d146ba856b060227f41ba89ff86c608b44f688a51eaa16d44f4882693fb2e645ef87451aea15ac18084f516de2b7c54d8a4f0fd21a044fe8bc90dd21bac4ff8f0d29663d224ffc8a30c424444104820b244a238c42b841f082e252c0c78fca93fb2e645ef87451aea0c0456f8a4f0fd21a043928fe726d601ec2da81891e910aee06b846125e61b6402687db05261e8c6ac89fd05761a94a9092bb0d721a045e08ac714ba0d8c872920d18cd0aee46788cb06060aea4fed2f303521b647f3946100f602fc0c487250db21e8c925919b0db21e8c4ff8a0114d2299427a84392636333c4fe524b8d022c9c5118a6f15662d9c4f290e5153a367ca8c8945241a06d465189509ab3118406b86d9009a492c6ac94bd25771a7c34d8175257552f63d187db06ea527c97986d90526297437486eb0d721e8c14987db25e60dd452e8ffb119e232c1818821297a536c8cdd19b2a332914711ce23002d29765e08b8d146e2b1c5418a5d0e8a2a7427a82071a4a3154411823722222614a54d4b31299527e5ae952116ce344ca4f88ce9ab301343ed80d708c2492c1ba92f30db21e8c35294a9119e232c21983031042527c21e8d590dca1ba437594b10b2624ac34b807b035e033ca6e939b157e28bc53d929ca9bb044c33f865a9ab32f045c68b790e8a13d41f88d5918a94bce00f92f2a953035c35288cf0f4601343ed837508c2492c465949f087a2084181843329521ba437594bd047e536c0d7839907e22482a6dc07b0b262a82a5ec9f7006a273c4dd929ca9532e3451b8ac71506297427a8945040e3d5431a549f90422d745118ab3293313d431e948383324a5a925c1a90db23f9ca30807b017e1b64a30920303523f9c03d87db0f46520c534888b148a480c0d48fe7296a529c9254a6993ee00d450089cf137629a427a8745153a367c37a876d24fe0c048d55483a8c2480ca9d950f2376246c53280af1c472194a5a446181ae1b640068e23218200345b28bd52706118469a8b329f6b166c2718d791dc50aee46788cb10423ed437486eb057634d421e8b351556286c533929c8577288c15d4fb596c634d459842bb964e29bc55982bb16cd388e03a80d70db201343ed8fb52006388c9ce91978d3e1a6c393947e9c470134801920300ea388ca41869f02f64a7ca6a943c9c470d5c16e8f79047a212421988cf2a4230549f9827729b911868019203009a0d5c03c82491c461a7c0bd943d05b211844904e23a32e54849ae82dd1ef208f4a6e884904ee115c7115197849234dc11e809922253ed67da9196a907025c0c0869e847b08f416e8316a32f1b64901891b232e29944458f78a32f1a7ca87817b002a4a7ca6a4fb585e6035c3f4804d0fb60a4c3d186a51f6a520c4f6ca4f15362f7c5cc8b3d0e8a13d46ba8635045a188430f89311eaa33d44f6893b0c7a209c06f9196a90b012c2aa54838d4a246ca9f544d8b3629e27dac6810f46013414987db01ae0bcc392837526d63ed42cd8aa0a6d7293c54d8adf17be2e645b7874509ea35d46bd863511464444104820b244a238c2ef8857083e070c66a4fb584921c941ab807505e61b643408d37062e0b7416c911323e61a8c2cc8015036a246c5be8b730e8a4afc6cf8c711196208427a90bd1f6a483465151f382f62914a415113812e026c01f8043057a0fc405740d79122035a734c81511961a9495e456b97be444c5cc40d7801a035c5ea804d0fb62a1c36c888d035239a48f99383119e10cc2b592bd26d60b9c17289eb289a05fc36b85930d454dae9b591fb0dae27ac9f1c593239115ae03c82df0ad547ce5ea8fe72946223416f856b0d4a30ec34f950f13d605f49b0456b919e2dec219856b23f608f44f54e6997aa1b644468d971b7a4e0c9c588cf08664af49f182e705ca27ac0bf86a3192248bc2c981af00f536f60d48fe7113236f215dce8f2539035e36c804d0fb639a406b94872735035e3d1804d0fb61b6473491f30576035c95e535d8d72297206bc745257e31c436c888d26ba0b9c172944d0dae164c351817f13fe297450089cf14a21ba43758d751b3e439411680d6a89b06bc0bb86a30b3224ac91789ff14ba294404b804124de1994975522fa72648bc00a535da6d64d7436b536b82ee52f215dc7a3009a1f6c36c8e6923e6223415d92bc911b166c522945f07650aee3d1804d0fb639a436c91f326d6223415b82bb2766502603b9362a76701ec8e381af07314dae3a287a3009a1f6c00686d91cd247cc9d983f1088e4f8c17382e526d6164c6688a01007e010ca00d4011ae94dae352807b052a4f940c4846b090629149b553e3a46e10a42c9846b1b86203a9d9ce6912414ea60bb86a2a6db48dc9aec593102148de9ae807aa3e7400c1ab8d97240630ec8f98b9117be43bc59a84f50c6a233c31e83850c6147ce16f80790e8a47cc5328f7929ba212491b5361a8be005a8f9d2ab225d465e02585af0aa944be18b91fb044608f46ba8a009fcf183c9d94d97889e0d5c6cb4e698db2222ca544dbda38e) (ReplayFast.packedGroup 6 0x31544a990e51fa208b44a28949139a3d542c388a506ce24c428884da8ad72fc43a287a30fb62e5c27a8c55044643145e386b9119e18f45c1843301a24d4a1b9c91b178d035e3f480bf001a01343ed82930f46191c44b80d706e62e3c5ea8b65166610e41b18d1515f234d47608d8127062d348d18ba086e71fa444b874506e6293c54d8b990ad62dbc59e8d75060227fa1b9c3730e8a332c27a8d7500522a7469290bd257e23a4411894f0c822c9a1b9ca2b14ee2aec5ae8b2b153a362c7e88372912f2b3c51f8b91179a2f7c59a90e51fa22394474832b0c1e25144f988590ba717742e98df28c1f355444f921081af1f6c06b8b8f17aa2394474884908d63bd46c08ba1203a27ac2cd8a791016204c17294791cd1035e3f487db05261e8c3a280d7149e2a6c56f8b990ad62cf427a8d75046a08b44f685b5104e27a44f78f552951035e3a287db0f46183c6388d9f257e332ca7980d7153a1d1427a8d751a4a0c044a790b11661183e3a287db0f46183c4748897257e31c454e874509ea35d469290bd0602490c4a7cfd1045a25147aa88a506fa18e244bc46b07422dca323c7e9017e003402687db112e191c54d8adf17be2f545cc856b16de1d146658d75060223a45c29007123626745e48f53104d191e44b80bf001a01343ed894f0c8e2b3c5458a3f17222d9c6c588e511d20cac5be8475123643bc5e09151119d253e1ba87db14762b2c5438b8f16f6246c5df8f532161191e44b8375017e1e8c3a2894f199626b463892bf29e6191a281cd8b0a05191e4748a9d0e8a349441190b10c8d26b64a78897017e01343ed87a30c1e26b403d8189199623a448d874509ea35d40148a9d1a4a42f495f88231e4a2d6a4d6c2f3199623a448d8b5b14e62adc5138a9d0c81253e3a28375017e01343ed87a31fe6253a307c60f2691253e55d8a7714562e344a990b0912f02fc02689b311ca23a4424846b28120a5206bcfe5135a2e3205fc00d009a1f6c3d180d7172e02fc5f28bd317e213d46a340bf9122035c3d1804d001a292c54b8adb17ba2f4c3ed8b9717e2225c5b6894f178e1b644fe92f3017d253e3a289531a26208c4a740bf8352518405f49fd81ae225c36c804d0fb601d486293912006465a44bc0d717e201343ed8b97001a2f4c5ee8adb152e292c36c87a313fa2cec5348bc71122225ca514a698e8a254c35c874521ca297627a8c26912f223402683571b5e225a52dc63d0c6a03846a649fd912201343ed80d70db236f4a439390936720bc6cb494f8dd21bac7fd8503128a26cc473489785be47ec11e8a5a817f3f9c03d89fd017e296a17acd57156246e419385db154a14440e48955131626344c38d43042209bc238832110360bd43b54461912e172a207c91b16fd035e06b800d1c0201343ed87a30d02118451d8acb150e2f349b98b8f179e2f546ab8ab11b3646e419385db0a2207245528cd51316263435c8d27119e207c40e840b0b06103a230c891001a035c700804d0fb61e8c340894f08c229745278a9b15be2f7c5f38b9916de15ac6ab8ab1237235d427a8d4b103629a252ece0105262aac700895306ea319ca4f8a5d0dd21bac7fd91c51a4e323c5698a8f17b2208c94e4c6786ea3804149872518ce47e46a88def05fe3502633c7251c022e4c6ba8d2504460c048cd446181ae0034700804d0fb60a4c3d18461149e2a6c56f8bdf17ce2e642b58d57156246e46ba84f51a96206c894446188c22aae6338aab0d722e4c59b8d2521ca3f2a230c953080e0dd42308a5d238a1ae46938c8f15a62e4c46784f52906520252ecbc1178628dc5638f6e88c30dd420384610d862974555c8172256349455d8f6f172129764a986d928c230ec5698a43172635d469283011292260c11b8207213e28124a7ce0105e60d5c4a78a5d149e2a6c56f8bdf17ce2e645b78d7509ea352c6ab8ab1237229a619382090bb6437c888900694bb0bcc7008681155629745348bc117862b1c6394a5d85e609248cd86b914b92aae1798e0105261a0439291af1556319c7e5876b225644fc466837f16d229bc5598f9516cd46be39282f30d0209248cdc3751c020a4c52e8d419a8244ac6928abb17223dbc5c94d418d86254c40b88c915a6290c5ec8b9316d225144a4920d1b3e31544ab8983215608dc1b7841694bb37bc69b8c8717260fc427a8d40929f0bcc70086d9129e1c948018a5d14d2293c54d8adf17be2f9c5cc8d57156246e46a58c5509ea44a6193820921be2a94888cfa5296529a635c8c6694bb30ec03c844f04920c5c16d82d714b9253e3408a6915362b7c5ef8be7129e18fc6ab8ab123720c9c2ed81c919a929a61798e0105261a045348c6715563f2c466876b0ed20de48944fcb902e20844648ad314862e4c27a86c3199e24bc6acc93d13aa012c8c74aab966a2cdc5558c73a41a46e2633cdef119e2e4c59b8c5509ea0e1431e4a69880e01e436c844f04920c5c16d82d708c21a9461d8a5d8d3e1a6c0be93a50e73026c2cf446186ea37bc46588cf15a6290c5c988212931035e44880d68577232c89f952081af035c00682bb16ca2f5402687db171e2f345438acb08c206a436c82930f4629745998363087234d468a86a527062be47f3807b03ee1ce43358ba10dea319c471847118e5297615d80d708c24bcc36c800d14ba4e2c534869f0d36)) (q (ReplayFast.packedGroup 6 0x2ce45498a4715ae1d141fb80510a821e8c41c8aab102a30740c481f502c203443b582351f1249fc37584f71b1d2aae3d181a9288a368c40691ad1e76164c50485710a1a47643c5951104b64abc15e8021069e005241cca9315ae15043528c3310723de40d48aab01ea3ea45d3845502260082555c15d02be03440f0863d0e5a1ccc27b86eb1c810a5e4748ca3052d29a60268b80945722bc16a46c985aa1b245154a5d8b16163c29f4a498ce60fd407581f71d4128ae026892493ff034497142d5809a2fbc026891d009a00345e8804d05aa2f6a4edc5a32519267613a932685ab013416a8bec8d8b276c3624647a322301a230ca0905790b5616a804d001a1f7c3f084610e8a1e8c1a48d9f11ca53444748ccb109211ac4ff899d08aa0f9432394ee93ff2a4c5238ad70e8a475c5d3499d90921bec33384550c8e53bc32d8a991a620112323cef5203a0082230c04d148e2b5c3a2872505aa00345f587df0fc21e8c3408f6f153a2f8c1a48d9f0c8e1184459482787923512323c74511ce103c90644619526291c56b8745109221544718461174e103c8d544618db22a4c56b87250d0218fc333845519aa06d40e3913b0c8e209c57f83cf08c22d4a413c66707e207ec02892c719f205845a98113019208fc4138b6b27aa48a4648825b2a2d209e62885992ab9191e0e38a4715ae1504149864715fe06f409a840f009e037482d46478cce0fc40fd8051258e33e40b08b5301923cc41d7823f16d6096c279c2e704410b5648f804d809a2444413404d801a01345eb8be10e8a2fcc5fa82d50fb62e6c3238bcb133a13ca4fec3e508fe0efa4cec6b909ea35d4467863d044610cc068838526a62cfa279c64712410b560268bf5001a0b54413891b17962dc435c89fd119d0b560268b2317ea209c3238bcb080e13cc36c800d009a2f5c5f0874517e61e8c35c83491bde1cb45f4899d167e0f4c16a499d888e3a6c4ce817702fe3a647da9519146926762238e9b06ea1b64986842b16b211ac24083cd04ca4c1c1d7870d037249c45d644f3904e244402684f316e22fd4413800d17ae2f843a28bf30c8e2f2c35c8d35119e267459f494f8e8a22941b7837112a61b0c4a289cd129e30ac6a38a48933b10cc4fe87db07e226724fecbcb0f463fec5eb8be10e8a254c5298ae3087625144e288cb153e1f8c591854128aa4e9c27789ad04be0dbc8308cbf225a177430d851c935b3d549a08c2a8c8f246c41346418a1a32fa279c04d104e00345eb8be10e8a1e8c3238b3f135a19049cf87db0d3615ec48d8b9b17ae2fd45f488811da2101c3a28a5315c62f2c9d684f30ed608b41688e8f0ffe213c89a46419876190490192ab146a27b641693e2935b1a940268bf51a6e1a940268647167e101c5fa8827001a2f5c5f0874517e61e8c48d8bcb069237bc5f482d5283211fc9868e3b034a05fc7da905e85ab2f5c3d18def0e8a254c59f8a9f14a62b8c8728a5d17361f6c59193a3046613bc51482d48c8f209c2238375080e01345fa800d17ae2f843a28a5315c61e8c32386411da22fa44a9876b1bde354417f86c322bd191e026882717ea246c5e590030c8d26765cd8d5f1ae9191e02686a5001a2f5c3d18def17d22f843a2895306ea26743ed8b9b1a26208c3239188933b003402687a317c22f5c5918aad0d4a37bc5f4874512a60dd432388ce92bf094c10e936c8c8f101c5298ae322be062474c888d031201ec2dd93e30c8d253e277862d114a0dc41b78c2a912f0b6c12192c2904f01345c3464799a228d2320cc3b240628d41738e3b085e07540bb8e992a31161e927817709b70ce421544619c7e196a204c01921d10bd67ad88a4817f006c07640a787e2092415e404d817e003420480bf202a029c3d1800d009a02fc70082930d02118426d884b12224afc7218ab705e9136e0538cdf017d118602687db201602fa229c98b131a0c846a140d7927a5212053c4db014e02fc026800d01ae102480a87db08c21e8c487845288c3118441581a911d211ac05682fc88c330cc34988e5109229e206bc0a7017e01340068409202a1e8c3ed890f01ae114e3f488af11d2332ca798745257e31c4463856b200e257c4ce845308c2402a229cb8d166204cc27a84528ad724445ad40d78e8a035a053c0a709b73f2405f4453914a45143b640a7801a02fc02680a7081110061f28d3115325452053c7a30fb6100488c890f0f461f6c053413396c60d8c59840a798e21d143f488c70266402c4738787244a029ca0a88af064e2cb45cf8d75154a08d44af899d08a5100680a8745257e31c431f8681121e402c09988e70f0e48940e483270bb6100427a8d751a4a42f4104830118063e947af86348267402c3a292bf18e21fa446385df10ae40ac37584f51aea349485e83011296256c6018f5f12c627c4099446198e21d146ba8d250602114e7af813288032b1c66a41338e8a4afc63884f51aea349431a863d104e18847d280630bf6489c11685550266038a06bc82b111a3ecc229835705be44ba05fc0d7017e01343ed800d0f461002207c8230ed60bfc4664401a98e103c7008401172234745ec440fa7be2392200c8e51096103c20040ad8b261182053c0ad014e2afc28b855281af1fa405f800d009a1f6c3d1868101ae292c54b8adb17ba2f4c5cb8bf1199615ac59d84f50e8a) (ReplayFast.packedGroup 6 0x553421d80ac98c323d42f686a318320694a444c279c024fd49e189e714d3552446549e796de2eac91a8b56935f003c37f93f50fbe00343b9852924ca196c2f6866f11ea4f0c05a869f0d4a22364658bec8dff003c00688770b321bfc544873b8b921a6a37fc599001a21dc405402d975634bc59e400f801a5504007800d005a23e437f86d90e261c54387873b0fa220a4534936100324bac00a80b11b02280239dc00d11f21cea37fc7a3001a003c3e987d1005a26bc37f873b91221cea37fc86110524704446880d148a0b9c37f8c2325d600540589131139e00d450089e71376145c13283cd0c36423c68c81c724a21e34450875121ee3a242ef8954984712649c980968dff30fc0cb42b9890a0ae2016c00d11f2003401686ff001e1f4438786d9120e2e144588b7316ea54fc6c090ee805b003447c800d005a4452595c5bb0d452aee7fb843924a900b60068907170a0034007890508d622c491c8abb0d4a00b4a904abb801a241ca9f4a699122517a515c599143a3eec60d4897889e225a007c00d120e003a50ece991489003e5c1800d120e003a4fbc017003227aa4d7c49522290e963c583a51149257e9d58be6801f003c00688f9120a253e5c28943990e4e0c9d591c516f11e1624b8ef501311d5e21c8f6a8d931a9414a445d8b361d5a15cc497093202ba007c00d11f2003c4594295aa7e2e12007c891001d01362469402801f0034483800f001a2184026829500ee01d4979880d08ba299407482b888bb546438a94a70d3d0ae603a82e929fe026434f86d90e1e54040674295809a003c00682b92aae21847bc824906ae291440594d70b360a5488942b9801a21840d4800f0fc61e1403d8f79009a291440594d70b36299414ad1f3002a1c5434f40ad8c3642349c190ef0d725484563894e809b003c0068861009a01dc03a8177052a48dc8b6849910160b9ca1c8f82809b003c05689b3009902b60d480ad00f5013600781a90fc61e1403d800d10c23de416f844f14d230a4532400f801a23e4483804d20061a94006800f0fc60ae433f845d25e6291429c947716ea35ec5b984f516f51176801845d00ee06940d8928d246e45b465c849905ce2914a338197003243e4058801522624bac07f947b14010ae680183f50d924bcc22e81af036206ac1cc823f057205840ab8679106f044c02046c987ea400c22e8077034a06bc0d881ab251a4ecc8b68499057205840ab8a4528ce19e432b94dd2195003e0269003001a21843ed800f106e1b240d781b1148a20344058d690d260e64201911527b6494a41bc7db200600344af86c900ee06940d893b31972100a364d0032aae0032007c7db009a400c0068861001e203440595571ad21a4c0d781b1073244541e183e108d62df45a18b5b1cfe2c32007c00d009a003c22e8077034a06bc0d888370b0e4a34a338a45111a48bc4f5445da006555a007c7db009a400c4af86a5001a2184a2f8a45101a202caab82e70d26166c34b8189035e06c400791a108ba48bc23584990fca44c452893b113ee00d44dd89cf13ce30d455684f709de496a362c8f125421a8a22ec70f0cde1cd40898772809b2414006c00d009a2fba034c2df14d230a451a400d801a01345e8804d00d22faa222c74518a6308c3b4434997520b5630d8f1680d301345ed804d145601a416a8348886f250c4e143498f462ce43a2845c85ab1b1402682d5145601a41a4881516721d143d1927f102a2bfc3b5823507aa2a4c5238ad7183a0624463843709ee308c203894d219e26bc22246c5809a0b545158349102a30740c48b390e4a231c3d1868115ae291c5498c5324fe08d427b8c2300ce1b147c045698df63a9222ecab508b90d260268349001a38040348a2b0f462f6c55a8b3908bb2b5c5238a9315fe2f8c1ea8f9511c90d260268bdb0352003402687df0d9211742c98349251511763d1800d009a1f8416a8a2b00d206a43648b810e8a51144898437235a117494684830ad110de56b8a4715262ce457f8bc516d60f5406f8363114a0bd41c4861f0c4208b411a84371262308c4a486b70c7915a622e928d292612cc0499471002e50e401f85688d930b5461986cd0d4a1d140348a2b001a01343f087a30d9211741aa8b391f022872555cb2707aa2bb2534c2df23f5287656b8a9316722bfc1ea80df1a5a228c17a863d0446308c18b8d3f05be2daa034c04d00d22faa41cc337043e0a42034c04d00d22f6a41bc2e7249d15a612b82bd069e12d444382fd29cd040e0bf809a80d3003402687e10fbe0b545348913145601a4081866f27125342081c04d001a1f843ef82d5145629a40348be31672244c3d18a93148e2b5c3a28e430db24e247ca8f4307922d4a034c10308ba01a436685930352172c1a4c6012aa5040e4898103069219bc9c488e48693040c4898bc50e8a0fdc02887a30ad220dc60e81f502c2057c0d080f506921e1c7d4850d174e15c464886168ad31d143d181a90ad2368c79d8c608ad31d143668c3306aa48943c3825b0a1a0af42b88a091e76185c2f3880e8207244c5e28b391526291c56b87450a821e8c424885510ae20e42b685690cde4e245d393c7143a3c347d48f1716d62aac40a8c1d0ed649fc0c48235184624bc0818c0295574a2ca22880d235a28249469493285a120ca03483990ae21544248913178a)))) (q (q (q (ReplayFast.packedGroup 6 0x42d434f46558e1a1c4432a809118f1504e386871128253b2e2488ecaa82b092c3bf5409a85a524ca03c31104b1448e9d1869f0d3605f42cc9123032d500e1898258a7f3196c495869aa7c70c5423453d5862a3112676c11919d94f462e3850aa763024c1de5365a76248aa9a9d365122e4d4c5d353cd89aa329a9a9d365122e22ac9b2890326ca243445488b506922fb45f78bc526a60fa465e93c381ea3ea29a9c6b90c364d4c59a8bcd169e0d84896535396a62f449a98b38a7671ae46b9535f8b321a828f4d1e9170927b617393b326be218c00b817d085e27b48e353bf81ce043c06753b390ca0b949af4c45908e4444622536591564d928f2d1c700f605dca064a35a3ca28d29d8c697085937d60488fa31bea44c2362c6c510254eb687882eaa6cb22a49b247778a321dda21bc04f086e13e28b6c6bb03ca1cb2611c49918451e163c2817f22d9308e0be950d013a1c5461193a98b360eca3c2c87905ca1e142cd8812a74f1c4c8ca859910ee306435190032222109c4075365a6ca2e029d1d00322214d964858b29170a2dd447f8b8726ca2dea9cfc50d0add4d9645a8349080e2de45be86b926ca458c64e536b9d3643c473a80cea6cb3f0c5398ab7193a3584195935319654d8647488e508d6212477a53538c36439a9a7c599275228729a4cbcb17ea3b446935341a8be20bc74c92bd1d7a161a993cd13102a517a98dc09d02fa1a7c35185bb1d7a400c36b842f035e416c976859f003e0baa976c59b05ce025a971c1072851292e33a91f086934b8c9768bf316da0d2459d939111622f745e98a4b115e2fc2525cba90c363f0c5e38a9715b6292c4748f0d0a054bb697692e32613241c5f552eda5c62e0a972c2c705860cc414852e3869241ba96dc3eb26514b1e48a8b80a58b229c4914a01802a006400b8a00a49720a49f343499b7a0d24925891b17d54b0e1aa824b1b813aa633986111d510d266de8b6d17ba0d243a28bd3115a2f1c7df8bf0869336f41a48b6ca577038435d8636928f214c4a343a78f560e9a93cc49b24f14ac63db92daa53b1c9402f430983ba0c22917c7a72829474630e92c488a311448e84ffd9e363ff282dc17f245d135e01e84d6996323846584d6987ba416a2adca231ad102ae055855aa517074c9fc527990fa4bb2184c09d0611448e40391229ac71c5c6b14c2f85ce30ba938c7a51b3d01c63d7807098af0dd462b4e2d8e0238b2515c7131455499e3d494348fcb1f9477f4d238136348a932c74d269d498e1f092c6a4b71c3c9324f9b850e3e6a3c2c8790f09029e1aa80a6a4a31d44a37523f86c652e264fcc9f24053d3e3358f4e99df19bc677450f87a6143a7cbc2871f2d46f61ba93faa2cb028491f45a58b4a4592479c8f326113f560e591bc89bf137c7ea4f4d862a3d326e0c3f71b81493e4a28f8518561b9ca4e524b9b7a2e0a3c1c8e50f0646c2922c6e51c85490e4148a449b7b229c6de52379c0222928dac50d23693cae9e38ba715fe4e247955145a28a2f02906c2cf1a85354e3138d52a3e7146465351d984460e628ebd4fb047620428e0cf6f11e906ae0d581de9b7b36f448c8b81122a36f218dc3d10635466e5bc86b92a7d36f68cd8dbd17d946be60a8b5685ab0b545d54dbd9156466c6de51ab8cee01447918f470af1466e48b8b79122e2e1445589170d720a528cbcb7324f22dfa076c0cb034203b28a8c7a923f145165df8bcb162a2f0c5a591358f52378a897cfff16cd44a634f869b125650ca88cd52917dd445619e82908e831d040ad5113813e5362016c02d160544462e48846a1d353d45eb40ada1d202b287bc919170d43a64609014a19f13d45cd49f7802a27da865c90316b5431610d8042a17b22ac7ff50b18c362c4282fccdd1621416e9809474a02b405432f502b916e02b280ac65b12563f92805cbad10962e927f9d245167d3f9e9b98bd6878b0f1459d4fe58d36498c3514fcb81fe0f2c1d64fbb84960c5a7dacf1716513e565ed93c717c64f3459c411d9652363457740ad801a02b447e811c9f0746c45ba4f6f813e507a7b5c49b11e9060604f801d0b2a06043514f5b8b6250824d7c3ab168502b6056800f135d3d4e1f081249e1324245ad4cd386c6516c9728cd29cff17c42f684e3013539a604f809d11053906352945a9c5b42bc40186cb02e21a726ecc5f124cd36f6aa4945a9ad703346b586a30b761a7a6d7c67b2561365e801859b240638b497940ad815a003c5f64d8f88725332056c00f015a5524458945a9ad32acc8af4d5f8b3229e26a2d3c311e935061b4861b1e11337e2cc8a88815b00340568909023931860e781d902bd04760078b80815b003c5f6800f015a4fd453440ad801e2fb400787df015a0034630887911de212449387e117b6047490194e116d635043d18cde9a831a7c0e98772823b21243d1811d16d6337e5e88745244a3764668411d8d4a233c219887910921e8c3b993bf08aa3e8c08e81d3012e1a8c2c988090dae06bc5b58d3519be2ccc68ec3f1047e0e6266fd22528b6096c9e84cd1a78e35245a94c738b264d92630c00f015a003463088f498e3075447a4c6786aa131a630c927091a123c613c01929c126be37f800c815b003400780ad0dff24245c040ad801e1bfc9fa8e010fc200343d18681135e52fc0158c2718c2279c46588cd2a42) (ReplayFast.packedGroup 6 0x200c77a8f669e9744d445f890d27263d2c85188a929ba435ca0788b72931503e48691ab1cb1435e89a95471e4630362988c0ca147435c45f890d1e9622a435293f521462fb46f78bd0a22f0fe413e834f057d435e7a59135117e24349c9919721ae4e8ca6b8a070f92531a86bc90d0f7a535c41983a09e9722fc89a8c3b1e96445ca6c954721ae1a6a8d5cbed086650a286bc0a10bda52742c585e91ae21f2c95591e10f41427e9ce955a9e9722fc4868c3b226a1a6c34f817d1e9650c484f95470b3e22acab1828300f222a412c8d090f9652248d58f2aa1472f0c6938be6a13f502484f844908513d2e34f817d117e243461d913524064af42248e3b0086011454880990f3e510c3de8da8917f44d445488bf21ae229c9c993a31e463d2c04f85351d56196c33290a30ce2048c45e8d6e9e9744d445f88a7272622a479190d72746515485188ab26363af47a59430a147400caa3932109c616ec36b940f214551569c99197140e49b600c80171ecd435e61d869b0d3e435c29a94d90bda50cc6b88f66a1af30ec34f88ab114e05dc0be90d72862502421487752ac6476e990865b117a52fa86bc69f02ee05f434d8c3b2406164c7b3928d0eea558a45fd0d70142027c4549135117e1f2429580a50bce476c453939328aa007c6278d0324d951567918c0ea3b7435c89a88bf0f92527434d48bfa1ae028404f88a9226a229c4558d2102ee398410091db29ba400c75e842905d6087ca4c87cb117a22fc02b94cca3b7435c04f8d2102ee08044558e61114e4e4c454913529b21a6c04d85e9293a313ca4d88bd28aa015c8ed54dd9d564d949d154db9ef62e4aa6cc0a1013e4e9434d54cd82c20ee4a2a54bd96660d845a6549b850a35c425183b90bda526a88bcc3b10e6480c77a809aa1af22a489a88a711564e4c98d94cd0f92435c9d18ebd29ae10a4a1894bf05c2445a86bd135299a1f246908177114e22ac98d9393297a50c4a5f94090a4e0114214877521ad533645388ab263634840bb8201115244d4a6d93a31d7a53342149431066e0cec80094d90f35536e45388ab263634840bb8201272622a489a94bd0d3650c4a0484290eea558caa384e1297e39aca6cc8bd117e015ca9b91f128a9535e9c99197140e006400b8045263153369c988a9226a465c50394c7803236a2a5fc79f0f320cfc4424e6b8f9639aaa5ed393115244d48cb92031b521f2498c804529733bd443a8016a6334c64a474da98a6e523c43a8a0108124bac6f88da913ed52c63cd8283043e55cc94054a98f42523c10f9572a6cb1b349538c330d9e307416f9364a9472e845eb938b2075527e3cf8da70f3152263e58537189e5222a4ec5ed0bd21e62a4cc79b0be21e7aa44c53700861e7aa43c17d03b2348289ad13512324b1c89a54858e9a1fea9c3cb75270e2d0aa41d0f91caa27dc500831b1fed52061ae8305061e10a2a3cc31304ad51d6a7c807aa88b20a4a2f540998760b8416b909f0131292e1fd81fb1495501616f90af10214ea630d8b469b670d846d95399a7322dd28cbd14502fa4e4ca868096a28b027404f93a8a26b065c6dec8ff1f81065e0cb8dbca24708cc17a488781be0e3232ac07700ea211a0cbd197116a19544439123032e22a448b914527ea349c5ef8bf5252a2c845f3913516ad4d4e5218a8f15a630b2894ca3b150e2b2c6164f67808a01043324197a32e245c9a981970cda448c443919722521c343888f67115622a4613848105ca39ec1d08da700f2164c12c881127e2171c22a9404a25319b432d865f0a52149489482e726b622ac4548c270902502473d91d304b23ba2894c73501924074240905a832f465c48b81969ecf1c44386901d090200520cbd123232e4d4c7b38197224724348cb4887a32e2434454947526a6221c8cb890d122e3d9e388870d178a309ca22848122523d9a443c8a9232e2434891888728e9448e4549353232e243432a866d0fba37ec48b865f235602d469084830902309a443d197121a245c0cbc8a9232e4d4c0cb912305ce47247b8880d0b3212044435477967a2d5c1b08b3d16ae2c0ca38c3c71b1951165e28c2709020b9480e8021185244a640a8d2717d9065e9a98f230caa465c89493a3288a008480e817f0906120464881968cab465c23f890d26a60fa465e8121077222a432a870d2a5a369c73d94748cab19548cb847f121a22a41f483b928e251d648b9384a8e30e8403c8593257a17248e4802e8cab4d4c8cb83e9197a048423f8a99077219547658d31012254542ca852f0d461a6c0bb890d0dae17042e285f514fa245c36953b182320fbc9d88f36a32f465c6de435186a251be13d82c48f4f2f7c5ea87450f4d519e7698b8689b7136c217545596862bbc5868b7b095e2ca2a1acb03167a2f54590831b1731465e45491972843229c4a75341902e2cda8cbd353258a465c33688ab114e4d043868711170a02bca10945ea6834d046fd865f26363e8aa16c1211f45465e4559196a853233c466895f102e4e0aa09d4330d451e9e3d38c54a64f0d44162519791524b144859327232e2df2993c90b26a6504c3868711264e2df2a10c81526ed4c9e5b98b7b264e02baa09d341284119561f68ecb0caa504aa10d34f2636065a32ac3ed1d9619528cbcb85232e2deaa0fc337067a10a285ac5770aea16fc30b4c798d46)) (q (ReplayFast.packedGroup 6 0x2f4c40b8bf0a81f1ec43d98b0ea80f09f499b53d58a4e15ba9e5cfe50b3e31e403b8726a6d709f43ce52d391ea075463c86a309c21e628e0c87b238146ae24d94a0a2d740949d28da90e7144163898715003143eea54949d0d45407643a916a9d7b21cc66f4db784fe0fb4690cdc71c51342ea4e84e1293d33162cd9024949721d4409490196d63bec5a941818d461a6c0d2818087c7141c1f18715093239da461c17d117712642e543e38a0e23fc28391351a16240445d839b092a230c662801d02fe36dc21587131bea23dc969878507c6292a461c49509460a149688dd311861e6a662c5071a1622ec1cd9135198a3af43898df511864b4a662cd0b11760e6c2839135198a1c4c6fa887d23a9342e4818506917722dc45d48c5803e005c29b887d1dcd22ee28388bb0e2644d468588c5002a125ca664d0b802e4fbc43e94b0918b22a428388f71202141c45d870f203a04a43899135220a21f424b878501321e64270879b263622ac13e80571a1623148d54d0b9a421a82462c1771cc2342c87d88c4a3574fd49bb9434a20b006486b501d8a0e22ec38991351db623b49404edb90fa026429387989177240428391351ace36dc45b88ba9d7b44d43de89011b6e44d42838d671d7a00640104ebd8a0e44d404d8c0d11ee3c8a6dbd1350a0e359c00d817f1876005435185990b1623dc6db4d67892e237245dc8a91156331400b91350a0e21ec3cc85350252526413c80a511ee35b4a4e88ba9a1705dc730820102b122ee9fa8057117222ec34d93cb0d4a232ca1a4cc58a0e44d486b8cc51c32237400c4cc590f631162988798920324042834c09850e1e72525cebb1d7a302234acc331d79186619b8cc48a0f359c48b85068b9702749d6455d9a16005a283c8b71152040c28387111ace15744868701013e1b642e586190a6e13847e29003222253a440546198206141c38885cb03ba05f42ae950d226a076c36c87991092186404b8cc5019e20240688fc50d4a1a5230cc59b09c618647e245cb8206141c3888d6703ba05f42ae950d121a076c36c85cb012e033c1d090f101a2164c6228fc510161a94424869591ca35cc5d646539ae62eaa30cc5c50a15172e2ae859b0206141c89a8d6703ba3f1429384e30b8a0e822aec1030a0e07740be8711013a359c89a93ad013a027c442801f23564414a584507a26a040c6b38507121a157445b94a91c32527c39185330ca6407476d88a927aa005a2aed1351156243437d86fd0aba1f2c3de87c927aa015c0488fa329064cac525455d8dfa3864a4f94b90dfa510ca0745079ace243445b9135020652a470c943126363314a01949f1ace22ac9b5801f2ac60a0c218842911521a5434c92ab1082501c1fc82c50aba522428386fb0c32172a9b5d135020652a470c9431263633146b3891928a9359e081913517021f0c48594a926d6007c68580170e0205f40ee8e9b2a1a22ac75e8ebb1acd4dae89a810317021f0ca54890b1156531c42f8f6323b64d8c0bb94d70e024dac86b859b10162054a6dd3771709535e70c94432501531e89a81031702531c04e817d03ba4eb2a63c7c329523864a6390d7002a533698d8cc4a98f1f0ca54801d122a5152a54c5ef0be61e62a4dcba7278e19229eaca0710ea0b94409869927aa136aa2ac7232642527a9b5c1db03ba4daa9d6d3ad0861510e43a82e5102633142cd8044a81f1c04a05801521ad500e19a83310f354c6e19b833b0f3536866d08b7286372f4457f8b1d06362e52595c3612361040e08189151655476e16f882f101946ae00f801b013a120c44294a89e9747e4a6d4b2ba02e040a1d9c84911ce2e1a12cc17f165630ea081d13504b21f0c1d981031a163d2c04f9499050a245c25350a38f2e227275dc0771d75040e89a82590f863d2c434949d0f321a8c29881029e97096448583b3226a1f0c70c84831e9536de80186d705d606c48fd4d6d8b3236da12cc8a704b235b445493849b6f21cc6284da98bda17a46b84d6da26a22a4755859927461a6a595cb2b1b6d09661d98da904b2120c240801684b3229c89a90a30f7a1f2c6d491ab003e44d44558f4b2ac6096403c90031ad946ae89a90a30f7a1f2c6d488a7226a22ac7a580172ac6500c50350a38766229c89a8e190906248a7a5c8ab263536a61d991351702120c2408e19286244d43e487bd114e0ecc7a5817d02fe109c6d49203274630a27a5d1350f921ef445383b30d461a7c2dd859b27461b5c9f381af20b6025c6d4cf671b513866a4f809318921e6a548c1af09b6416a45fc34111090ece89a88bf0f8638646738a91122e0eca70cc8bf12164e4c89a87c31e96027c0508869293202943cc8531013609e410f8e59086205dc48b87c32902386445593e29e97245c89a87c307662a466858e77002d0ece4859393226a1f0c54890d721463d2c27083b30d4621ac0bb879b0dae0cc42e485c11139435e02180450f3d428e34d869f02fa527c270804495234e4ca6b885f1d322a440bb8c769e97242c80191350f861e7c3cc886b1b4e0bac0be88ab1a433af421648bfa26a22fc48693931e96348404f85350cb61994338812307d20ee445488bd050a3c8c73f87989a4344d445f890d1e9622a485190d71a4205f4a1882e1235610a286bd135117e24347a593931152476c851d393226a51549d1869b2406) (ReplayFast.packedGroup 6 0x369c19d8927292e125c27487850e2a23645d38e37109204cc9c9809d01422b5c5498a4717da55245f18b530e9a0b444588b3906c2229446788cb1fa210cc21f881d27de251404c8f55205a535c72442d185a22f4246cc4970266359c2748ba31c6e21bc5ed47158266236438a502d8a4a49a2274cecf205a4354274924f920e44165c28b790d724236458953e9ad7241c5ad44e982663b3c846813309d240b431f8d6b16d5279e5f3874d13cd43562748133205a3b3c882886f120e3dac5be8b850c3643548c0c6b916f62d6c5a1916186d244b2882c4e9026640b47678bdb270a21e47b58bd10c7e1d1453450d596c62efc5a58d498e8a3522846c879248140b60998497205a21bc47a503daa5a2df2816cecf09d21e145f18bdb192a186c2038ad717da552479788cf1ae6232c8a4837b1eb3207494b471397c62fb48e28bd08dcf1b9c8b044e99d9e18fc04e80a102662374a2a8d6710fa123424d833d0e264ab47a988dd067a0284aaa84e929113d4e4a1951713cd3b3e47c8ece9ad72f8c5ed874d013a02846688f951ed6126c6d38f291ad60f02794c3b91ea60f026d0cf3b26651c568c094f918651c4e00e87a10e1f138481241338e2a1c4c0999105002e00548ab80ae8a8723f405741338a86240c3878b751eb21b643898715026621e42a1913512062de435c903d1e52527c5bd87c91b4137e601c8df89eb33d642a14fb58f9640722a1c70f0a86241c5d3854306321b6449e8edb0a863e8647e94cc9ebf22c459c4edb8d72186c6f28d7320763ddc846872b0e5a173c7da493d920e2f1230cc61b114a1d4481d92e31eed150e38783190db2150c30c8b7d170a2de435c8a7316ea526c6f2851b1db635ca30cc8f90a8618644568bf68c3304cc3c2870f0a860d2418c86d929e618641cd849b115e43545bc8b7514e6289c5be8b290c3640ec7bb851b06c6143407a954326524b7c49e8c031bf2118c6968d8d04563d7a49ecf7701ea40b481d851b1b02186c5138a73063206e407e901915de4b6c5868f5d125e493c49e82271f414ca61e193291e014b7e30d80b71fbe026431c84e514f94356099878516b5186636c81330f0a1c3ca79831916b643545ba8a2716862df430d8f7706d2041408384630ea222922a1c5430266186428690d58e1e1b64a4d461990f21c4c3878f631dbe52222a1c9270e1e2dd409988790db240ec2868a59066e235440641338266240c09993090266241c3878ba70266241c2a1813306321b6430c8a93178a2f8caa48bed17b61d3486a8bf70f5a2c7430d8f2f1ae6233c068843306f64d5459c50d58c3637946b98c651db73ddc7da872c94d333445b5461991fa04ca2a1c70f0266241c5d38133120e2fac30c8543026621f448387150e261c3c36c8f77207603d4286936b293e23f424687bf27ea29a4a8b938d18fe279a2a1c13311fa241c38786d90a85186609988fd10fa241c387848d0db240ec2868ee70a86435476d86190f39435636c903b0a1a4dac3df884127ea06a49c78ee7182e05fcab24543978a2fb435c854314993ed60dc812d15793aee7da8b5a82671c3c5ba86d90c3604cc2a0831920763ddc84694f316f2231435c8a4d0e561cb42d585cf0bfa06e461048c5970223e45c2429597821eac5c641338e1e2dd40998b8111f21c3c46286d90c3622c414a4587a9722e443d88bcc852b52bcaad90d5238a5542099c70f118a161c75d8b85052a2dd44af90ef0d72186c3a6813311493aee47c8b808b0f1c3c5ba8b8111f21b6438788c52ab6125c38787130a7a1b6430d90d50d72293446784e51d7610cc2c348c58e1e2e0438a87130db223143dd955f293d23163878b810db22314437949b0a1a3b7a8d5c7b3161923165c088f90e1e1b644628b7512863ddca8b80f52356279a462cb7b0e1e2dd438787131702125c47c8715118a21bcab393e925bd559e38787131702125c47c8715118a21bc44881a925bf186c36c8f77207603d4286956502fe033c21580d1086618e427a92deaacb02643d084e3066e1a64218500184fa4002ab0cb6b0e8e3c5aaafc50d293740ec5ba536b8f9a4daa2a1cb950a86526aaaed4d717b5556e5e08b8d1b022e7aaabcd351681555604e80a11c32394aaa9c895065e2032aa7c60711395496a9286a2aa97126447a55478f8a003aaa1c49b05020f02a98c907015d54be1f5805106a154b63d28b7aaa571ecc58e5443813e16648125241a88623d2574d4f724822ba2a92c5e909c231e2638ce6918e13ae61fb8eb8a9f3125ca7c5181a8124602a91c305098d547e5f68b3908722daa2d5c5b10b561caaa8bcbe70e8e2f52a88c52709c554263f0947580a615ca2c3c58728e9529e901869b0d3e164c0b88e99294d540647c94ff920e2e12a74ce37091e249aa73d2030d3e14e40e98c6ea45f2e7c9178bbea9c3542420e54dd87c20eeaa6bc7ab172953364838beca98f0d5c12482c69afb17dc6be54b98f4a1eac5c754979c2643aa75dc0791d761c4c38a93ef092e136c0bf842b08521a64a4b82eaa9630d5c163831311394fbe00b82e127de10a28b5c70f014214d48e0930322d505ee0bd8c78a91321c4550859b0a6e296419b88911019520e47a91c11c310a8e1aa84c705460c5aa2ac8dd288712344934c0d981a00629f4d3e9293d37460f78dd0a3d347a45bd543597ca))) (q (q (ReplayFast.packedGroup 6 0xb44461825918462d6c128813305a2230c12c8ecf183207646118c9f07fe31bc29c870f256e50ac0ea869f0d4a1a8c2c986d7035e06245be8b792036236c1038a73170a2dec9bb85670e8a229441188211a99236e64f91dd1ecd0ffe12c813305a209444618ecf1846394c43886c508d6123c0ec81cf03aa53a47db8c6f0cbe1a8c34f867f0a1a164c35286d7035e0ffc8ee9321127a22c45b98aa111b62d6a550c7b116f524f613c917c91b7015c0ab83c316862c345bd8efb09ea41b47c843ff91b60ffc12d917c8e1f045c8a342598266094416888c315423b3c71b893d1106241c12c870e935f0e6c77c493d989a0964099825105a2230c5508ecf127a26ba626c13304a20b444618aa11d9e26bc4839384954307640ea952518dd230e00a926c84b30944168813304b249b40be88c3003e31e224fc59910ee510c35181751dc50bf62cc8c4d1abe2a844ca879a84a304cc24f82fd04a221dc8ca85991abe204c929801b288530ce1f38e0a84d305b4105841c84a30bf4767825104d224f6a668907178a241c35c88cf1162547a3bbc90716d509a61288ecf05fa4412128cecf05fa127c1688133127a1b14128848b120e23d44248ba717ee2f6c6088777192a2dac5e2851b17da1ae45268ffb203634d446788cb0876309c2d9892f00ce25140da8c03138609a459984f918fe03d4a3d42698e8a489413489ac84a304cc168849f127a3b3c17e8c19193e4f6c24e8250983345fc47a493d927a0bf4515890717b62dac5fccbd10e8a3342515cb7516fa186c5a18b7b1a922d6a49ececf05fa127c16881331ca621c404a848f16ea186c5bc91811709236e7028bf907522d0a389c21f05111b167298871093a0252323c39b092a46548cb8df485fb0bf424f81330c8e21dc5158dfc8c8f0ae417e81332726127c8cb82d1232a23d400c801710c2008217ec49f05a204cc17e87130c8e4bac24c86c48e2721dc46d46c5a32a23d48ae92ea85fb0e6c24a919525720bf46fa8c330b2605f434e4647915a127c49e8877109204cc47c82d10d8a2fdc38984990c8e02c2389c13305a21b1460c87130c8f1ddc64a861b081244c400a8019002e27dc28d86e7139e1d14323922498331c4c058493d8266552c24f893d11b7166446d493d91fa0b4405748db98323ecc46d82df101d1c4e8a2817d2a1a025c9b28c3a8d8b394c4388499012a16646b68d5f0d89127e24f82d102661c4c49e848b11ea241c42488830bda2e9c6b58e69120e2dac4588f949cd339cc12d8fe5078135ae24f893d0e2604cc483848b11ea39a476793931ad6096c4248e7317b6186c5e28bed0d7235cc5f18f2f119e0dec7af4e739c022fdc3c48bda9ad7122c8cf8dd294d3370410d82908ca32dac30d89e716a629a4aa48ad7178a2f8c5498a471f4240b44658635102a39cc32849e793ce2f7a49ec49f25663b3c24f94cd127a241c35c8fa111625102389c49f1d9e0b4409989071eb235ac6a2887b1ea62f145b58fbf167222c4389508d89c23f927a9c39b1ea637d2816c36923621d4c3aa88cf11963fec373843b103a28c26b5cecf093e3d646b5902d211a22c435c8907288142365cf8b6316962f0c30d83691e4222c45df502d920e2f1435c945a9ed72d1c1e48b2c9ad73d64099849f120e3b3c16884851bfa4e4c43d8f6b088e35ac00c94de9ed7241c5d38485120e3dac7d0cfa117c53fe65a983c916713e8635c861b0c6e009c59c88cb1822406c5a983611f02038440e881f23623e0e4a4875321353dae16881331cee10227accfa1093d3d4e245817d1ad64eb41428e12946325244a28931146204148694d6782da10724d7c8f510ce249a462c8b116f50426084864c893f127c4629375211a250a24fc49f07363b3c168813323421254493886d135d127e24f8d6716fe2df43a68b4316b60da47c14e7389ca09343bf4d679ace2dd26b5c17d093210aa6b3cb431d9e127c2038b7d16f22e145bf874d0d722adc5138f8306c2233c46591491eb1127e76782d10266359c8e08b8110ce23d424f8f530f764b4a6b3cb751d9e359c5bf8c950266219c47a846b080e2de45c28ab716861ae48e288cf1ae6232c5bd8199103a48cc94b825b237a4df26b3cecf124d29a67008a688dc70c1c175451b8a361b8a67dc27f266d331608a94dc94632544615810514611b8e371903a982300f401c8a7ba11e29ea4d7ce771be9237613c949891b32faca958bd0916f2fac5e887b1172921be5cb84f517a51e166088bbe89d322e432f42d185a244d409983e3013a21f446e849b091a22dca4142d185a24c24274471591265462274c2d11705125e00e902c85a304cc24b8ecf05a221e47b58785120e13a45ba8e3708d621bc8158333013a02846b594ff26ee2054a8c943b113a1c547fc8cfb01ea044c95b8567135d21beaaa889127cd1e1609982d110f23b3c92042d185a2125c76789070e1f44144a742d18266028424b84e91d9e1e1404e9455248240ac4938e731b4e0b449968e6f204a37fc38780a12796550c04c470f9e8e1c3c32d867f0ae6152c02942d1892e3b3c099945516d6490419a80a1013a369c424892720562f145f68be317b62d4c168874d1f7e2ce463a8ae116391e165d3890716e91c5604e8cc50131125e27484970e2a21bc4838e3716e91c5638a849709d202740508ba71c6e) (ReplayFast.packedGroup 6 0x9343e6814307ee158c63a83988ac719cc2b1843308b6003c4838d4d17d923be5db8bc5144a2e9a2b1c24d0f9a0fdc02891eb0292334c2b182a1098e23bc24780a48ac74a147d1810f2282025a126c1490cde050c1fb824d1ada0e642b184850856131c6e5935903a60a847944563849a0fdc33981430cde052402888b11ada23f44838399001e158c26382b7069e15b47c38b6b11e23e8c6198bf917b523c6007944125c217942f78d1b268d15b65d58bc917761a9c36d893c8ac7003c45888fd0da2241c1cc82491a3a23c4477848d091e122c25a8fa326b233cc0d9856d0ac601ec2fa858d13ce3e1ca204d6d88b610cc126800f0cde19cc07a8d6b9a9a2eac5e48a25177535367c388ce98eb12f46e0424d81ea19cc3378d4d02920fdc028835b0fb636e46e0821b19e64b0411f866f0ce603d4126804109f6353402887db0c1a31d42b9424d8cde19cc33b80f507ee01440888d4d0fb6183463a824c9a9b2e9c30d93890c95093611f824d0ae6139423385c70b8a22bc6a6835b113a0b1419f82909a9b2fdc5d38bc527da35ec6d18d499f0e1a9c5dd4cf399a60b1426383b70521334e050809d069e0b1404984c699a30fdc0288ea10aee15d40fa85bf193f4b0499c807a98eb0fdc0288c75022614a42928117008233cc7d14c7587ee014463a82c51b82086c6118ebf022209ec7d185231851308e14880a1013a308a63ac50d01ea0d6c637d08f174d30a60208129184b08fc13b82c2984714fc60dc01d025130660ec84a8981f043c0f78e5a940b38a413f8dc680db0f541b3806c927b35ec3ec872b09ca46d247dc0bd0332309247bc61d1779236e08993210f41230632f8117118521de87b906f0a0e2dc4453905d17e920fe0078b608efb188c807473984b61e7234ac00f0d291b9e7cf86e7175906ee0dd81b907551b263a988a48d8b22bc59c46958e1a14b4a5f4567801e2e1a29bd0cf17ad003e007849f920a1bfa22ac16d2a090bb62d985b51af50b4640e881f12910ace00c8015002e2812122cb0d07ae2bba099c8fb1709003e00788a9001e04cc89a82b310e2240c72988ff048a0f8c168845521fa4114176869f0cbe127c460879a85db003c1f182d1026644d41598e5310e2240c12288ff08aa43f417687c90f361a7c24fd0032746265440644558d8a1664755873b1d790bb60078133226a0acc43883e31ca6327c176853722b50ace00788a905650bb61f1913512064702159c245001e23fc9fa890329b50966730815a84a3138429b424591ee003a018d2f50061003e0079541001e2faa056c17d18f1003e12882d102660914767800f1bb238dc0568d450916127c12c902b08aa0acc637925b263a04641db858b0bc2165439c893d0ace088417683050c8f20fc44e45678efa0904a3a42b38266376471b848b093e0964815809f05a214a42f4852f0bc6409434d86a31fca400c6838175107a22743bf835d05660a841de4455801e04cc12882451bb238dc056848b1d9e351424f894e84b3027c29a916b0b16496a056c251026602b463780f5001e3b3c22a82451bb209644838e3708d622c45b58b3919a6209c5ab40ad801e3b3c22a813304a209146ec8259120e38dc25a84b7096611ac04f82d10a5217a429a80ad16d624f481286a31fca006c9ff829102ae015c63a8b3919a62fb222ac13304a209140078dd904b2241c76784550b32306c8019111101511560998251048a003c12c89071d9e4e12007cecf048a09441688133001e191c24a91a12726436443685ed0be2179c493869b0d4631bc32d86a502ee046436b867f0b4617142a084550eb222c460782071526291c57f8b3901be18dc7c0861f1e2a18f222ad1a110925424739825b0a95003e7678245026611540078877248637f2007c4551d9e09141288133001e121471b939321b221b42f6869b0d4622c4352817716721b5c2d185c51cfe081c5ed8bed15ae2f8c5498b53148e1d344678361114a3f4421f8d4c801f094422a800f18de03d476782450ace38dc43689268acf11ac4588521104e2d0a1ffc7bb0f31003e767824504a20b4409985290be217a429a852f0bc638dc6fe869b0d46121400790031a0e05dc1ff883d0efe2274120835c88ab3b3c122825108aa21dc2cc8c91232a4e9c628817702fe109c04d8e9918511156767824504a211542428e3710da4e1222acecf129d0ffe1688133013630ec80182eb27421a548fd42599bb23dbc71b424584a20b4409988c304b23b3c61183ff2056091424e81211832330c637865f11661b2449e855907760f041f284c30516077c10d8171215e1dfa122c13304a2096416888c31d9e308c22a8567120e091463d81d30d3e22c446d4c4d89ca18f2122c25102660b4446182591d9e308c1ff84550ace123c4838e370d9224f481588b1048a236e3528cd0848b14948df869f1f8a01140e981710b26200c32f807b0ab209143bf46c99846045c3878c6f29ce365c29c456784b2115409982d104a2230c7678c231832075434f88b10d91115612882591d9e04cc79182d11186308c1ff8567091e241c46d893d08aa38dc4248bf71e8e3134286933d24b631eca848f670b26074c34f86a50dae06c40d78d1d19a3516c5f64c4d97b61e1c3a28bd0927b19fc80a48db9846045c3878c6f29ce14e4801911125e5159e76782510266)) (q (ReplayFast.packedGroup 6 0x2ea45d18e0f17411c7638e8bf127662f1a38ec61b0e3a18dca5187a521dd1c7631b94a3197e43ba328ccf3001e2e9c5e2861b0c6e40ec35c939c8ac7065c4ce80e70e6a1c742b180a10cde19cc33b80a707ee01446cb8651058a16fc6e0821b1986093448e499d8e6a1c742b180a1032e19bc3398677014e0fdc72d8d970ca216fc25b8c7e8e6b029c1fb80eb03ea396a38ec0a700a20fdc0f78157013a065c33786730cee365c3288dc10b7e0e4c2448dd08ca30d6c5d3861b2a9218da2dfc3f700a229a41624563832e19bc3398677014e0fdc028856301ce00544588c9f069e28346cb8015021e0b140498da7066e16fc306889d0b8e15ca2dfccf31b424e4c5f58ba70ca21cec407456380a20fdc2b181970cee16fc38e8d4d049a309c053805107ee055c1a78cd30726370238ec1970cde19cc6b6805107ee158c0cb866f0ce633cc126c3f700a2531c126807a8b7f01441fb8563032e19bc33981511162327c2df8cf30fb609322dfc6730cde043c33b80511a9a09346d0802109f61a6c2e08572849b0fdc028835b0c1a36e42b984fb0085065e05383f700a2057467c8d6b1d72034407381ef115e093438e85630e6a267463a8c23001e065c6a685be98eb267438e80a71d7207bc02883f70f9a22c468d80191b99308e6b685bfa1e615d485a85bf298e01ea4cec0a700a20fdc0ae80e7049a3ae40f7871d0ac61cd445780d11ad633e4022852709c226746b680a71d7201441fb815d01ce33e46b588af049a1c740f785630e6a011429384e1133a006450680d121e64b94124807b0c1a33ca4cec00f032e353434d8f3d21e51cd633185250e691c7612680a719d226741268051014e35ac67c871d001e065c6a68c2306aa01ec300858b291615e2611c99d014e014467c83f702ba003c0cb8d4d01ce35ac1628dc10436010c1248523268a01ea4cecd6b00a21f3429585770c0201ec478c24906aa370238ec8af014e01441fb815d01ce034467c8d6d19e60fdc028835b0c0e0b146e085770436148c021424d814e01441fb815d01a2093477b85ef0bca1f6c3e687dd1a9a15c427286390da718745db424d814e3ae40f7805107ee05740738cf9021e158c8258051014e3ae40f78cf90499158e11f899d002d0936330810f8e3a003c39140a7915e158c3698c75022e044c08788f10fba35341268d6b030604641fb8051184635241a7833d057a029c11f807b008213ec2c88fea9a933e8c2548529088e10bc16f82e700f6010427d8eb4984712347328fa28da7158c12688f10fba043c63a87d5022e044c6a687db07ee01444208c230082352411f93eb277a119c4ce8fa31cca1b4c2fa8703288e3e1c5f64c23849a35ac63a8119021e23c43ee8d4d0faa014400f8525184615c427d92c100f6092405393c5052135ae1fb80eb03ea3a82611d3eb09c616dc2f085a08ac731d408b8113049a0fdc0288c231a9214942b89343049a0fdc2b18ea103ea327a2b1c3f701d604f42b14d49808208fc4ce8fa30a5215c42f28dfa984731d408b81190226043c47887db049a0fdc0288c23027a07d46a48fa3193e13ec020823f133935260508d49003e13ec14880a700f535260208d1d088e39946fd8bef19a31b64a774c2398ea23c43ea93bd0fba045c3ed824d07ee014475080eb0ac613ec064823f133a3e8c732891d0e06308a63ac10f11e21f746a683f719a204546b580d101d604f44578da31b9635242728c749b9718143058fa3090e158a6a4c051049a23c43ed80f51a9215c26d1cd6b01a2043c47887dd1b2f35346b6c7db19e535ae08788f10fba35343ed824d01ea0fdc6b58ea099a3043c47887dd1a9a1f6c12680f507ee014466891f11ad707ec4774d4d801e0032668c8f10fb6093407a83f700a207bc75080eb19a235262868c6e99a307642b180d10fb6334406484fb0ae2182c2e085b72a3a22bc6794cd183b2158c0ed87d50fb6007c4578c2319a215c479d85c12a3a33ce5e28cf19852352431b4cd1803e13942338d032a3a31d631c8c298c3a186c5ce4c238c1615c4681874291e3043c126805111e2027c08b88b11846007c6f04c23849a0fdc47881ef1d42043c08a8051072e4b92478c10f049a0fdc02888f11d4233446118fa30a52148c614801b02220a4426282c498470934668810f07ee01441a78dc1058a08fc13d8c230226149432c8f6691e3043c12683f700a2039c075813d1866032447885750a4614947d18129069e51ba619c01f047e22c46788017185214a46e648f1819213ec960807b06aa33ca087c24d07ee01443e68d1b021e3e8c2958cd10aee039c2f38cbb196a04a2087c7cd07ee01448f5824d021e07640f780971d42149c07585770aea16fc2b1d2c118ce01ea126c3f700a209343e691eb0ac6027c6198c752581158e02883f7049a1f3468d8563028619bc33986771f4614ac47892c11a9a2fe41cc4d4d8f9a346c7d1852b1162343c094801d115e14242b98607123923c612687cd00a223c44f34d1b84fa0d3c1624c75821e025c29393449867050c12687cd07ee01448f581490732334c7d1810f03b2025c263852717f30a843cf49e78a5624f6300857291e3050c12688b10ac61f341fb805123d6052433786730cee13ec2ac85c50082303c06688af11e2334c7d1879910d22472478c467086603d43508d6a8ac7) (ReplayFast.packedGroup 6 0xfc4dd8035012230e42358c2706b6295448880b1001a37c442a82c11d1e25441118387087e276c4a24c3998724bac47486d91185262e1b091730032005c00a89cf006a305479884711a7e3bec4248e891946300c04a896f131602c40df91b904d6107c71282f705a512ee7fb8f2922620d8400a8017003200fc7d1809121f23e2c1fb8433070e0e2411180d1057a12ec0ab4f299ea610247af93070032005c00a8f292a293e2e00b8019002a3e2c767cecf14a13e2e7a984091ebe4c1c7c58f2988d63ca27c5cf5f260e3d4c2048ff70032005c00a89cf006a54548988361224e3e2c4f28abb1f2a30542388cdd071202ec8bd4f8ba1f20fdc00c8017002a00fc04884291f160bac1aa830705793e2e7fb801700320054a8a91311ea610247af93070342278494685a30b263e2a7cac019002e00544f28abb1c493e2e1b091271d1e273c4dd803526ba349c4678815087e202c7ec88491d4506867a984091ebe4c1c00c8017002a00fc01a8fa30d021b7c64188e508d60caca8a913106c2449c76089e51eae43e41fb8f8b14a211342158fd5030606840ab4f8b8dbe1aac7478f679efa2af43964f5f8032005c00a91569eb318443ed85769ea7246c6134a558f8e2952282c0170032005428280209e7b1b6476043bf89160efa79dc07505be49aa364c6250d913ca600c8017002a23a464e86d91ece4baa6b4c019002a35a40574ef99e7237946ae8fd91fa62542768c725002a005c00c89cf137600d49ae88e91d0e11dc6f28d27119e3df49b44ecf9222309a75ec6670a5a198a619c66f00a20fd408b81131866011275ac6b917e939fe08b81130aba010273ac65903b6527a739c0dd0c6d39be92f879e9cd33e647db811725f1396e45183d5071133f65fd853304fe1f04a4c8cfb1cde435c2518cfd2859395e3d991f8946b117451a4e37801e382e5bb8dfd920e2eda3f8cac3001e2b8a38ec61d230e232c31a8303033216cc4a2893700ce258c4e189f10fe2382c071837b1bfa1c744524e0b801202f489684f88fe3187431a85b309ea139c4128dfd01c602f405d88a50fe247426fec6350b663e046f0c6511855376600480bb23a242dc2eb85849b971b9436d8b59001e2d226dbcce9001e33826d1c6ab170936865cf8bab0d562e726cec5eb0a7d365e9f98b569af3186c5cf4d6d9f3e003c6144d6b885e10a40ea916e9a9351cc5ad4cf99dde2d5a679cefb28ae0eba674ced117e933865d88bbb102e2ed265dd18318eb18e45cccb9909ea2f52607c6af170929a638386690cbd07ae08a81eb01d6055a2a5c27b0a9529768788e750855279e46588cf0b52063c94b499d94fa35e4a2648f19f163672447c4cb0a391cee5e88ad715262edc44d8bc48e6b3e1c5dd86a717911c7e7a183bd07761c1c38180928e3b44343a988248ca343841b288250adb1d5445241cf97b6073c5a9862321ce41ba0e7c6db07fa073c81f83ba839f0fbc36d87250ac62f6c6c08f77172a03d433b8e57039e12dc76345638f9636da2afd49d0b3d14fe0ed810e86230b14161835504ad0a8e65d8bfb09123122126c52709fa15ca0cbc05107ee346c053835b2696370404881ef032e01d418983070622092c1518c6103b2055c078925d049a1e5c2af94b0849b15cc4478ede832f0144053835b07ee4d2c6e08279032e343c68d807b04ae0934862852709fa15cc447933e849b0fdc0728c0e832f01dc03c860d04ae140441e90a30ae5029e1fb8051014e1cd429f87cd1a3647ac2b1807b032e0d6c9a58dc10ada02440f7815701ce093429390c48adb18344f388690b8e22720cbc0510a7e1f341fb8d1b0ada039c6078015032e19cc29588b1115e1e6443993848adb1cd42b1807b0a7e0fdc02887cd23d619442b685270041194627d80208adb14fc1fb80510f9a47ac010819700a214fc3e6867311623684a8845638a7e1f34478453f915e0d260cb86770cde1cd433980a707ee01442b180d11162327c72d807903c207bc38f8c750ca2088c534835b1b72096c38e899d019e15b41a48185197a507c2df43498c1a00740bf834919c21b6479185730a7e29742f8873b113933866708cf30f4a33a2670cce919c233ce5df93830e5933a6877872d178133869128c53109247ba2b6cbdf17aa2fc42b687a5272e4a7c9b14a698ac603441fb80a7032e19dc339866f00a222c472d81e118ea19441118bf714d22f7c5ea8bc90ada1d14007876d273a18cc3964a6987ee158c06881970ce6029c72d81e10cde29a40078bc50d724e243964a6987ee158c06881970ce6029c3378e5b03c229a45e2471f814e0fdc2b180d11cb607840cb86770cde19cc38f8c758fb635345e28a6918472eac5dd86a719c129a67c3872d176e1b6c5d3471f814e0fdc2b180d11cb607bc39a8c9f00a2194411f871f058a0d6c1a7893d0136309a49ec4fb127a006238fc0a707ee158c0688e5b03de1cd464f8051008613ec38f8093127b148c49e471f8086065c33b8673014e0fdc2b180d11cb607bc32882a1133a1cd464f80510cde31fc2df891d067e1c7c126860d113a138440a85c90d3615b47c388ca933b065c3378673014e330c2df80a1067e0cf408788f48e3b158c06880a707ee12fc72d4651814e0fdc72d8399097637022b1c1970cde19cc33b83f70ac61434458865106b636e412d89070e3a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c45de8a6511a24d3c17e4a65979638c45de800d14c24c848c991be94c314dc9ca4a558f8e217c3cc850d2186096c4fb8b5917e626d452a49eb8f8e0d6c528941713ee2d6442f8bf3113a27ac12d87990a1a178c3098a55832e3edc5828bad079e03fc7314a5190be20b444e85b7101528060fd86731d7127de13f89eb8f8e430a4f2c6af1779278e43588690019278684c866493b70f9c6e783ba939f099470749bb99221664386869b034a21cc7558a79143a307488849b58a563b7a468c0a12ad652a43e382888d0b23945f9465da6d60032321c30506bd16ae5af8369168d150e1f08f368a0b219c7db44cb9d82190c798440999023cc21dfc67300a23d62159c525186508965c3800f16ed02c64968fa5099618e2057c995102502560288f430232360c0e88ec6808b33ec67e827f17f631240ec83bc806b00e401d89d714d50086472832b11d1006627a8af0802b3bdc85a400d8032005400b8021001a54c4983400d8a0a52ec0578df111c2003472a8225012a0acc1d289f7006a02c400b8019002a011498c87bb28610e963d98f0e863b1b04131c81d1195025600b8015003200d405883bf0129089613180af1be2089401a80b1002e006400a88e1063a11ac1d283bf90be00821d2c0151fee005c00c8d23080e00d4058800d1caa01144e789bb0566221488787a30f761f144f58a011aa237bc8fc87471aaa0674118915e863b14140068e550032005c00a89e504c611ac65884711fee348c53042638032005400b8035016201144738849291d06861c5838703320c0c83d40af84c602bc47286d91226068420442639092089600a8019002e00d40588045291d00fe2d58634806b02bc00b8019002a3b3c1df9307001a395428294bb0032005c00a803513ca0a5ca5b8d6914c100d601f80170032005428294bb001a39543d683bf260e273c4dd8035044a239c4748ca310ae0c741e6826528c60ebc2a188a106da0dac68b83a5038e132c231895b0c6a278c35788d0844b005c00c80151f46024434283bf260e098c4728857002e006400a89cf137608947bb83a30c31089628294bb077e4c1c0068e550f5a098c66588e510ae006400b8015139e00d423c8c0304ca0f3472182b3184e2124203803f139225a44dd92eb136a1e2c8c8865d11463e9430f83ad0a3a042c02492b1053a0894055465d8a0a52ec0068e550f5a0efc9838017003200548c882650f16239442b8ccb008a273c4dd80351f46229468b85110996134c50086351e0e4d7432e89e0936b26ec01a889f11421d443a791db075a24c405c91830c6e2784352935d0df64af2131c03f002e006400a85052976003472a87ad077e4c1c4e789bb006a238c0e4906104c60c741e682650a8636241d3898b11421d3c4ad83ad1262278c05c91830c6e234635c86f8863b006400b80151f46024434242638a0a52ec0068e550f5a0efc983906108d600fc4e08017003200544dd80351f460244933826308ee1e24530889f0e9e348c99589311fee43e4a8580d91f02410431c86c1009213e201fc0170032005428294bb001a39543d683bf260e273c4dd80351f4602444ed8ff707a63f4414b8407007e234447281c9136a098c23b831d0f12298414c889f265608bc87c8949142b1b0469649b5936a255423d8265131523461df9307002e006400a89db052e00fc4e780351f46024442a885712aa11e4342c8d114c10a5e28294bb1fee3f440068e5507a6006400b8015139e00d44f28abb19621a1414b88e693b700fc1df9307001a395428294bb0f5a006400b8015139e00d42358d232262099423b84791316255201fc3bf260e006400b8015139e00d447388e91946215c36c89550dee00fa4c5cccb10aa176c3c648d188fe0f022a1c8a3113e1eb46c488e328c511be63f8ffe877f003c562861d0032005c00a850529760efc4f58745001e2b142378df1114a003472a8aad0f5a273c4dd80350d5e460c4a9863509de150c114876711f623422a1c00f158a006400b8015077e27ac28294bb184e003472a87ad0e8a254c8c18aad139e26ec01a91510ed60acc40a8861101620342bd859d23a201e40c682e91292345c6fa446f8032005c00a83bf13d61d144578ff7142a22921dfc019002a005c1df854314a10efe28294bb001a395400b8019002a003c562861d139e26ec01a8fa301221abc8c19187119618d40cc83030b6624bc4ed89e514ca262c1df913104ca3bec206846f23a2175c34549db802e006400a800f158a461c8c181990d5e232c18189bb139e187431a85b3129a27bc4a2896d12921d6401a84071bea447c2668d171e5e20924c5c019002a005c4f28fa31a6a29946618ff6874f09941e687ad0f1222841d683a9038a1d3c3c69061074e03fc08284631856422c82043bf87860f341df8a609187187489644bb8b6a25141809208801b02bc7a984091ebe4c1c4618019002e005400688b113d63d4c2048f5f260e22bc6f88f291da244c2006c5052976006400b80151fee00341e48f2914c100367fb8f29226212ec00684331b6500367fb84bb001a3d4c2048f5f260e2394461c6d903431b9401fc8c325d500367af9307002e006400a80450122212400682b3109602c461387c70f3900367a984090a0a3d7c9838f2922620d847448019002a005c0d0898b13ca27848b98045139e) (ReplayFast.packedGroup 6 0x1f2c007809f069e19d448a81f10e0222aca5f952503a609621a7c17b28410b1642482c485ab19c408b84ac858b44d42b1817b001e141c39141ff8cda32d20bdc9171232229c9c241238246245c4538123122a253a091cb81024644d43e583f902f6246416282d503fe0b1c88b8055001a1c4481841ff87f2006c45591350f9649f412b807501e6477470c81ff098d0b5609188ab226a1f2c386853526060fb20bdc34f1232048c45591350f96003c28388a70ac605ec16a43ed801e229c5f691350a0e14d4a4e94331c821a720bdc01b02f6003497794a907d905ee388817a87db5274a09417b803a027c0bd4123a26a048c00783ed202e0b121f6c01f0f964c848168e6b0f3e09fc6ed42c5914e003c89a88ab0a0e2fb42b182c520890b5682282c52a2e2dbc16a8b3c858b4fd416284391a4e2cc2162caed164e54849e08d2c824744d445393f50f96003c283809711ba09e4627879b110a0cd445f809d0d2a048c162852d024a128c822843329b60fe42638e3518f10b1600791350f96237413c879b110a0cd48254123a26a025c13c87cb10ee19a46318ca900aa048c1f682c490ef44d43e5809704f21e6c424800f0a0e049448c84a30e4721dc6a488e68d2b025c80b91350f96237400782790f36221404e83350e461a54825c055058a0fe45c05045a7ea41145e58bf51d6a232a822d3f529de23349ce5041981a025a816c5330f310a3e19e828e9beb1c9439a8df4803334b431a801915f140ae5e18afd176a3d5c59b500f84f2318a6edd00f110a027c6ed501596c22bb47ab8b26a01f4c7ca0e4ff7a3362e127f5c3391e0609445254e0d9c1a00327eac61d17653ece30e8bb09f4718745894fa1819e025a08dc1a50855010608d80408cdb19b43e4852d206217cc4024f8b9b32046475f8f9a9ebf3d7c7808b1d1f162c2c4838ffe885b233c345843302c610b27c5cf5f162a3bfc780847f07862c1c1ea8ae71e6e2c447c58b131b0e4b227cfc4bd11393e5658d8817162d3e2e7808f5f160e003c7ff8b0b1dfe11fc58e891116420f0c1ea8ae71e6e2c445918b1514c649ba630c5c91e9a31827afcf011eb3246c58e4f53898e3d4c18284289ea74b2c1dc42138ea22294109878a9cdf39bc3cc416582ca1062385cc4d0ae503a607480968e131c243854f3f8be6043a385c70b00193cb62f781db0019348613f87c71a413ca61f593229e0f007c7964ed18e8a1d1c5f082fd17d13b3e431886500193b1e8dd8fc484e31d143a5827089db24b4276892e9d6720342f688109ceb21cc7594e63901a204c2de859c9cc30f9465e4e55892245e2704c1951579380e04f80a1094937d66d98bb69be334b45774db3972a36267038bd09b0710bc21481d5094d35a6603922499032e7c63acd7f15ed31be38c800c98c310ac8e981a500f531261b094709877480c61d809694bb398452e4c398c3a460c31a921101ba03548c54c3385ce10ba5fcd243105251148ed880b101a00349b192ed18763ecc0d7905a95e3215c23988e695772d2c7608b6294fb1d3c79f41f38e0e07ca46dc2831dd21e6a468c533111b196c38188058cc239d432d47918f7e0c2a189c31304a50c2ea54949e815f21c40578a58856f4c8429a800d088e120c0bc842a8563232c5fa42ada25628ea0a9cbed0227460c5db4043915e2bc485780a7022603440738043012e09e411f82210616201c1739111295a1b4c156404382260e5c021853109c214cc08988af15e242bc05383f10562212443888750f221e5c00682c3057e07bc0a98355108e44442e18fc5056e1b643a18efc856f30a461988e518710ac61f880430a621384299801f022603444578af1215e029c15b8a89102629e42e48d2315760d3c158800c856f010c298827d001a1384299811301a222bc57890af014e2a242e482b19f8a30a4156cc750c72460c40240438226039c05388af15e242bc9e882ad10e61e8413c8e2f00850ab608980e701a2029c4578af1215e4f441f88815056e1e643d087cb04fa09e41588043055a00346308a7d08d6123c48e866b185231d431c88d10d5e20167048bb0856f044c05388af15e242bc9e88803100a039c1cb84e3012e09e411042a7856e2fe2150c4830851044e1f88399022607bc15082a7056b21cc43a800c8543044c0f781fb07e222bc5788c9f0b7a42bc93991111a3a205415080a10a6217bc04b943d0e6a2232150cd1d001a35a443a827d1f6a292c172891d001e394c0c2810f2642236c067411387e222bc5788c9f0b7a0e6485792732222029c9e8881502260adc15082b50f3e055c0b0850d01ea195c637411387e20e6468e84c708d631246408d69014221cc409925325421214a1c80cf01ea044c5f682a70a1a360a153c799054e1e826c1d08f11a21abc5ce4d699a46292c0064c8183aa4efa624c3f1098e11ac68e80a7012e138c298932117da348c409884918924f7461488711901348e92983391923120c0064c8191ce30e65de85371b9130ce4728bf4984f3bf44724af180ee01d422c80eb26aa211a55dc4c7029e0af2156c27d055a37440064a65960a0f3c5ac4a5596a60f3c57f49eb8cca197c296867e8137077470140998f8e0d6c15f4097812e026c04c800c91a3232c9418baa85fb414c5fa9417124227ac41488150f8e2f2c4fb885f1552430c3cc827914aa)) (q (ReplayFast.packedGroup 6 0xa5e57683750d722d6c7358b711d7e232c40a8a6f24de2d7c93d811908d6121c4ed8c83052e212472e8eb116c1386e1518e269bc32bb45ad8b2711622d9435c80a716ba233c3d884f50c1e349c181855b033218f215dc56b16c62d0458582bb07ae0f4c5768e1b16b50aee5858b630ad62d0415d8de115da386c5b186b914462acc5378ec71d222d82763c71d23053a4646388b5001e248270dcb2711622d9435c8a23156639ac5b888cf1a4e205441092971bca452436f8b5f1d222d826f0c56b16c61ae459388b116ca1ecc5a08a231566378431b8f0d01ba232c411915f119d37865b186b9164e22c45b28def16d2288c559889f0c3a253c5b588cf12a62d8440a8823148a2d6c9808c7f22be03d406e8e1a85772d8c4638b0b0d722acc5378b5b1bc2228c30e93c105763a3c5b088151d222bb406f8d8d0c7a16cc5664e91801e2dc41f38ebf0232276c1de88491f36473472e821f1019378635c8f810c6e18d469385b31bc139ae1f3800f09162d8479b83bb1b0e2d7a6f0c6b90c6a4aec5118ab314de233c693843f06f625144a688a513de13446f04e4187a61ecc7b4876d27023d2418190fe8ad72dbc2b58b6a9c5b13d4649409587d619bc04a4e1b832a04d26fac37d1149376e1b380d907150bd644f88a305e913b67d5876b0ed208b4276488d8cce223247dc02711f528d60078a3480d3003c0344c7183ae31c2485c90b1f9102be43880ae866b0cd4aa945cb82f2172a0bfc871101505ce0ed9486812f05cc04b417982f2025a08fc11f012d0396072809681cf039c04b40ef82fe025a065c0cb012d02de05b8096803b007407740f1803a03c20c1c01d0305061e00e81868037006c0c1412580360492094c01b0251372e6078b7699e3090415e82bf0faa0152675c6050a5215ba63bc61d2109313e1f8867497ff3d5c59e4b3b80a22ffa54ccbbb17921b6c5d54a91839e2bfa4ddc0d1230523763578d2e906718745bb483185ca0d0a3bdc6ed16e90a0e75a8bca819f1ae4696401785060b8c94988151062033c00b82ba8ee340741c842e3a0de2cea141c00f002e20c44148dde85032a646988096820751847634017802e003c08188311052033c8578189102a291c5498ad717da2fbc5ed8b6b119a232c21d86c1128a2bc45d388d71e4a386c4a84017906a5184857953b0df6005c34f859b02eb05d404b40179152040c41a9461019e003c8578831105254ec37d950f2376201c34f8017033e247c14086fb0d3e007c00788b1050602d433593f90cb61d0c2b0928b07ee4462141c65f0cca199c29c428185021dec110410382060b8c2cc88031066005c14187710f3520ce171883523750b8e081801b106a5184067953b05c620cc409899511ba027c37e902491bb007c9564833820621cc716801685c70b8c5254103906a518408180972406502c2cd8a4b0ee24c6a081c00f106a518406790af02ea1a7ca8786a10db21bec3808803001a1dc4a4f91d50a1a40ec5d68b471d822d7a067c8a902061b6445890af02ee003c41a88dd0df6518438086fd001a0b94350859b1006136c6188e5521ba10cc049883317e62cfc5d68b591376025c81f80ce93774fc41118f6c9067040c46e90af02ee20d4a3086a10db220ca46ec00f106220a448e4833900e35dc2184103a15e05dc46e8c33001e20c4414810310664aac48f48dda15e05dc63b8835106230ec46e80971e9a2a4246ecc3b0b321a8c0d2817f00f62b0404b48d78c36326239dc6730cde2f1446e8ba689fb13f49ea46c583f619cc3a14391801a21cc05241498cce33aa066c6c506c62dac1b08b5311fa2fbc489847f22a6284422688ad11ae235465e83b9019a074c72c8337001a025c39d82eb00f201d41828183098e536471a8edd0292051428583911ded1cee22e873a929f227c465862d0ed1141e31f87250db6141c9c440af94f202ba478d317267d23ae23b8e8911d52376392863f0256237443bc00f10ed237639281cf123922fe0108eda822304540889040910b06540ce872c8e3f10fc74888cc8cef046438f4507801e2eda0e7c507039e44d45db41cf8a0e2f6c0e78b5320de0d844548bd107f71d148c241cf9702240c83781cf06ea2e041fd8bef0cee405c9eb8cbd01ea2f147d48ba68cef0fec08c8cbd27b1073e4548bd11702141c48c8903178a0fb40e74507970224345f685071f8224649c48bc507f62fbc5d39549149a35cc27280d111522f4427a8b950cee1f247d4903b01ea14340ad87990ade07bc2f3949e90ef2edc5f68bc50d562b5c5498a470e3a33c2283c7411f82141a3a0c7c903fd141e4558b39170221dc454890d17de54a42838df50e8121de1f6874192322f12391c533100919b61f786711e862ff43918a990cd91c8e3388bfd0a6a3d0c0ee93b08d2b4bfc244879f06160edc973467588b2131a336d3210cb2128a334c1dd1c310fb61f6872507fa22a45e884ad176e187433487dd258a014447881ff16a6439c5ed4669895a2edc35388a91b6512b6454913505aa048c4dd8fb500190fb61ba872515fe2e044868bed2a923d5c5db850728b5073e0e78ba6869f2f047d38bca86233c1c18842c593c61e7212ccb4b02f7372c5a34123a26a0b14800800f0a0e44d4091817b04b20034a1087cb07fa19d437e949d21f61a6c7f293ff0e81096609183fd226a) (ReplayFast.packedGroup 6 0x2c0c1eb8b8513df245ca1a465195fa205c57c45ad86b201ea2adc3691e41155646588b119d113b636f8ec0888b11441ee847f197a305c0dbc1b703a6006a0dbd52703a6060a0c0cccb10aa45da06bcdc70771019614b8b6d14462acc53781b716ba30d40c088af115a2c9c5b287b109ea141431a94fd0c72036403280d714de2acc51181b716ba0a5c5b68c35030222bc59388ad16ca1ec427a85050c6a53f431c80d900ca231c11a88811aea1dbc5b4874506062d9c5b58e411eda111206bc945221a37d43b6406580ca16d42d684ed1ed2035a282c4f50f62227c3b68d25046608d41168f55127625142da85af0c7a155406f804a83032dbc61a81b716ba288c5598a6f0ab62c9c65a8f81119e232c21f8181242218d44a4894d09ce24c44f7865083032dbc2ad8b27052e22cc65a818116822db41e488cb102a141457688cf087e3e047028c3514de187430f93c116c2003c5b891272266386c2d7831d16d62da46548b630e663df455e4ca98df619ac654865b022e3f942709519106d386e0078b7115da30d45118ab314de25247ec893116c6081c37d866b1952196c84688368a0b30d414b81b716ba2acc53780df189218f48c18637044613942788b610efe2b3470d4181996a0a5c2ad88b3164e2dbc61a8b6d036e2d745118ab314de3e04465881503022bb455580df0c6e18f48c188a30c3e13942788b611b1a088c7e78eda83030e6c0c08b5b0a0a2d7c3bbc66b0eed14162ad8b27036e2d745b78cb516b60f9c75f88cb102a233c21f8f810736060461a8a23156629bc30d8d731af648441bd84e7129225148d8893112da27343a8875516ce2da44848b7111ae161488f8b611d561414a9b92549db71dfc70dcb0b1b231f046a6455b8ab632d680a95208ab70a5c5b681b716ba22c45b287b116de183c27a8375186a33d446788230ab530d60db8b5d186a2c9c45888af16ca2dbc27a86c3292130d661a8b65115a3f445b74c35852e2db40db8b5d09ea32d461a8180996b03841e4836123fa18f261ac297036e2d7427a80e116da2d0431c863d0c3a4f040ce8b611cb63b6a461c66b17f922361e48361224d20fe42a8c6a8e3b1f1c1ad889d123648b2282c48709124952222cb0b13ee2d020dbc1b7088a2d9c3e28b6a888b0a5c0db87811a9a2d843d18445164e22c44578b6516de1d14357918712a6232c181855b09ef06648c14445836e111458587db16d511165ad8b6b088a0e6c48d8180888b06dc5b5829716da0f4c3d18b4106ea381461a826513ae07141498a6f0fa22d94a0d874525124d5c7078a290532177405541b7a02a13dc5af850516ce15045b1871d16e2003c5b086db088a06da38ecb6303020e6c3728021202e2d9444688af1e0d13de2828b670a820a5c5b68a23156629bc31f84f716e240545b1818107361c7441f8b650f4a22344578b271c0a1d147438dab114a0bd430f928f1f4a40dc3c5488d852e2db45b1818114462acc5378b6f153a49c47438dab1806256c4ec85fd111a24bc35f9436911b2dbc4118d26907f06041cd829716da2d8c5118ab314de22c44568b271c0a2dbca908d271c363e047e888cf1d0e3df421f883f08ee3f6455e9226907f3c4c473477787ce19da27bcf09001e2d8422284f68e3b36445ad44f796c606043bb861d16de1aac5118ab314de1c7431b444583020e6c5b1829716da288c5598a6f118e22bc4568b271c0a2d941e487a50c3a1a9c31a86371f023cbc27b80e1088a4a247a447778d4e18745118ab314de18dc06f80dd164e22c4457863516ca2dbc78684ef1196230c68b8823129114165b58777111a06045b1852d0f3e096c65a8849052e2db45118ab314de4484734850519ce278c5768b71036a0f3c47388e508ee1b6441f86df12aa27ac5b080f527960eb42648d16911b14b44464d9187360a5c5b683c9079e26dc59380a715d91dde5b5877712362d6a3bbc77716e22d7c5b186e516d640ec2868d911dbd405e37288ad117e2dba3bbc77716b5405634a8b5aa00307144744fc984fe389c1f28dc6852f0a5c5b54fa783b204927cdc52d298506de0db8b6e85eb08b417a90e09e0f288c5598b411c0a186276dd1a315d93ac67ad8f0a907f1ba436e883f16e13a466cc908304f642620dbca230c3a1a9c31b88cf033218d446585b315660c0c4a2896d0d1602ec0b581b70e5939ae3d88ec4985b1c1c08b8ebc917b1b0c739469592362daa336c0d11f410fbe54e927118590a5e48b8b5a83030a5c5b690cb0ad6231c14b8b6d2a4222ac5b18b4116e239ac5af83ef16b60fa433683bb077240540909135050e0a1492a811f0e1a4e940c0466d88d623a436c86df16c244d434a92ff117a196a1f7c3ef0cda19c408c8f37226a19847a185ef03ba1c82735cb71193a11ac7358aed07de4f0c1dd4e6b9a5e41ba723c6d90cb2541a6f0d13b03cd3086375913b0e590aee37591fe852f15ac5b18b41156629bc35c82bb052e37845b38e1b06ea22c45b287a50e8a254c4658823119e156c6f280dd032a37548c187331c6e17445b885fd24e21bac6104e1b82561ae445a88c7164e22cc55580df0c6e228c80a863d119636346a684e51c8d378614b86b9116a231c6f08b271166037c3e086371c36513c72d4de184fe0f7c9788dc70f8e2daa14bcde1116a231c1ba88b316b60a5c4edc7c11c35))) (q (q (ReplayFast.packedGroup 6 0x2ac6b8849d1d86231c18880f50242046408f8651205a00443d08f030f463e54088825b076a0edc00680490b9a0a7409b8139068a07840c984c71236241c219851319d2233c0f185b50e521aa601087e286233b0c46386651236144c188846b196a122c3868ce919063382188cec30156199448d85130db2231c781901719c21aa4006871919d206d463f8b33093a231c9878ebf26260eec7ca865104b60fa4a1a92b111ca08cc6f28fd3179e008418846a99d8602ac332891b0a26231c781901719c21aac63f8b330db212742e6871719d24c3c1dd83c11f2a04441f483e704b650d43288049256208cc6f28bcf00424d44188c6a9096102ae76189e30156390409083110a261c1c33288c71d86219c67489e30156390409088490f2e373c1e04311a76e231c76189e301563904090886719d22124989879718f638f467040aba00a231c761886719d218fc4f181b5109212742a08781286a411440b88230f622a3c5698d6111ce40bc472851308d6338436c86f520822da42398955130e02ac5bf87c704fe3ca497883e500aa0c42055c47308d6231c0da839b1f2a04446588b3301563314328804904e512767618b8f093a173e43489b4893b2e3c24e88c71d86149c3e2879910ce33a4424870b1c8235847258512893b3b0c5c787c50fb212744f18c0900191276825905b00a619443858e41118e3b0c24e8b3318f24014a1a85cf1472139464945cf8e16231c82581111f2a4edc2e7881715022da22e7c5131c82231c6db85ce98f33b0c3e28d6f0926172a3cec3e9276d127624e83dd276d1276463879d0e1639041dd846b03ba12740ea8ce9192e31e4670505b8f3a417482d83baa0bb32d49db505b87ce4eda3ecc50d171e1c2c72088c71c96144c3ec8ce1001e33a4205903a9e93241c9db4e4b9d86246c9db479da76e1e74286870b1d86246c07a8e411d86231c4838ce90816193a3cec70b20963b0c3e2879d022a014c3cc884910ce231c67480f51c823b0c7258a3908ce13946bd8a410d4a54746704e4b918e33a420588e48f3b3b0c4f18ede8e173b0c3e2852d1ade1c2c0908f488e17231c40a8ec30f3a412c3e2852d1f3a014c32886650cc21b6433385130d724edc63f872b166617dc06f870a8f3b1f142968d6f0136278c3ce8287076e024c72592e713c2181c38b892120a712d444e504b902a3b0c82583e5276d412e13f92870f8a38a464481d9001a278c199835126d6158444e50459d862394860938aa08305f487894610d3d40de40b8821151e2b4c521850316d140c6761891b0a261aac36f8de500421cb489d87e2a04b06bc36b50178e221c340065015979a205c5ec50059d863ece48b93b69e331abc76345cf918e144c76185cf0262386a6dbc6e51e32003c67445cf979e207440f8acb1476231c6f28067128a27647d985fd0b9e32b43ec8db69f672b2c5438bcf118e1cac39886ab03c633840078ce9226e35827b4c91b1d8530e64638ec3120e33a42968b8f0a6614d431f87250cbe29a433594350ca230e497f8c7f116530e64638cf9079e06d45e7881f159628ec5438c39015a2d94a7a836908e21fbc76085df1d1210f48434f4993c640b408f4f398a6614d4090855d023d30e65e7881f159628ec54388c719c23ecc3578c390adb0dac2b64f09847e026261ac3eb18693b76330865b022e0c2a73fc5330a6a39fa70dc90719d137d64f1889c986b046464442cb8596350a559c40b0a2623a40108f7d1e72458c6f287e28a8f0d6c44e41318816144ca798de51e7204c47be85468a273c245df4131881616d4a7988e50d7e151c4288caf0a26290c5e7864f10461ec449b900512f204c46f0454791ca008447488c70fc63a1489d8479038a1cc467c864f1c4215242a38ab3179e28ec5bd8bcd16ca207c168892f1432261c4cc90b91f292ace40b882314864dba3f1c4b1179e208c9a944b1903e205c894440b8c7e1b943f14111a7ea20541e18ab323d237d47ca8e1b186a50d41e68cf908163afc4f184b10a8631fca9b83b91c8203d400682851bae14c43cc890719d2290467081a902211f8e784938a896347a46fa8f95186a50d41e68cf9091633a470d840b260211ac9fa8ab31d7e278c1e18815123612dc25a84b10fc61f14aa747e39c82186c02b867902c2034464e87850c7112c66fa8ab31c360f0c7ca8c35286a0f3467c91e9096e102c9808ebf1b3204647c5828519c218747cc92e700ae055c06880e70c72139476e440b9c3637d47ca8c35286a0f3467c91e915660f0c9fa88150816150c6cc8ca908d6122c8ce8ce90436087c25884b507320c5c0758cef00f61f8c3018dc31139102e8f493f5120e102a784c8171785102e6fa8e41186a50d47008e1b06ea47a46748c951822186c46b8edb1e1223248a48d7b1e0e16cc5e78acb179a3f9c94b840b23713c269fa891b28513c1e40b882315a60fbc5ec4edb8dee4852720cba5102e2e8261acc3523d1386e6fa8f9523d24fd470d8b32971f2e4c40b8b8e9beb47a49fa8b211bea2cf470dc3d313dd37d659091e927ea37d467c83cd13dd37d68f48ab307864fd4483891b19d22f246fa846b193a320c4738bab17763e2c9ef4df59792150c1dd80f500d532d62438489001932a6980854295672acc9db8ab30ca23e541eb9435186b245c9fa4b33a6822cca559d3f51642) (ReplayFast.packedGroup 6 0x2054040891b0a26231c4838ce9010e33841a9889d0bee034a043cec30102246c055800f010e064c0808e41118e003c67481311d86278c3cc853502cb2aa400640ad918e02ac67c819306d211c42898781015904c646380ab19f2064c1b484710a261e0408880ada26602b2080c8c719d2144c66e8cf8810f003c40a8ec30102246c4f188c7015633e40438481001a17346738e4102622e3c3039052810f003c40a8ec30102246c4f180ab02022ccc0b28e41010e10ac9558f9f0c1a48b42e086a082cb231c67c83c919d2144c0f1840b1ac2259470e8de5004200d478d87e3128e17745e78e1f10463f62080c00f102a3b0c040891b13c6231c0558cf9088e305c2148177010e390408080a10b9a04c45c792870c0e151c8f04131918e33a4205851315661afc1304101801a043c1a982d7281222742e0807a810f278c81680ef19ce1572040c8c7015633e43c081e31d8620543d187c70f8a3e54088808102020c7c00781a919d204c424784d915a62f3c354800d181a17340b2891b0fc6021c289840b1d0640dc7208b330a6a1272354c4d915a6123c36c88c7015633e43d18ec30f8a1f1c7ca8111063e003c674813102021e040da808708e239dc0c944d9891e231c0558cf90f463b0c3e287c71f2a044418f800f19d204c408081e3102e13640da86a90fc61ba418846a9918e003c6748e831666162c0c9847106d210f43f7458b82fa305a26cc48f118e02ac67c87a31d861f143e38f950222020418f800f19d204c440a81a90202078c0068c0d0b9a059448d87e30a264e2c7418ffb0a6a2ccc0c9849d888e10ac8f0931501dd123e46380ab19f21e8c76187c50f8e3e540888081063e003c6748131102a06a408081e311ca23a476084790326123c40f881710a244a40c48e831666111c60b842902fa477c0068c0d01de36b403d86030b164ebc6f28512891f231c0558cf9063e003c67487a31d861f1c7ca81110f8a0204474847911ca04c43c08a8f15a6123c00685cd1a21123e18f88c7001e33a40558cf91d861f1c7608193020222d40be8c172ada10cc215431f9d86231c70d848f01020c7c00681b5118e338476187c5171e078c01088e5093a1f8c65685dd10a237cc5e7449d80b21ad4467818f0d1a1a2c26c85d90fda16145478fb0891f231c3858ce0826344cc23b836911ce064c4298130863f231c6708ec31ed2144c18f86df1c350c7e7b48513118e3b0c2e680ab19f2379470d826183c63a1c35441678c3a13d46e441019d861f1c46381110102040448380ab19f233a4241800d0b9a059c23588e902ca078c47388530962205c36c891b0a264e2c35f8535119e19940cc80f51bd20eaa0b3c7a31d861f1c7ca88c702221f14080890719d211ac0b288e7015633e43c08ad30262021a0b2c8c7015633e424e8ec282632f3c5c7913304c23e3c18f88a306c20a74111876716660124223865107e655641cc410188d63b0c3e38f95118e044404080ab19f21e040c9836902622a3c56981011df609840b292a319d105965e7882308d6078c463800f091e338400685cd26a610f40b24101979e208c521819308d6231c67c81e3036a12a40078ce102ce022c1b48419083e3bec1d588c9087a084408081c70d1a1a2c26c8ff08263231c67c819306d211ac0f1813119d2003c2478ce1001a173437c81670756106420f81c711921fd434646f9902e2b2c51d8a87103e0da47a08efb04c209742588f1f087a1062098c36908d6238425481b50fde328c899843d096102064638ec30f8e04440558cf90f02078c18c808108d612042468ce91946064c1b491270fc6016421e87ef010d02b665188e903c61bac3f180591ff604c4043408186323b0c3e28b8f118e1f1c7ca87a3015633e40f1855319d202b472086f90e52338448d85130dd602043f18e831ff62ccc0328447182e10a48ba82e10a6603ba394c6f9118e1c2e2a98ce91d861b7c18846f9918e3b0c3e387a30aa633a418c87c5171e3e540558cf903c623a423c891b0a26379404087e28aa7241c761449d9d0e0c4648d851283272da4098c81716c9021e54792a28103020404386e918ba239477c885110462f3a056c8c71d861f1c08887c502622e3a055c8c71d86127405580ad276e0044088819319d2401418894348263246c09843119c823da409841e3904220745e741939e923b0a056c0ab118e1be40568ce911ea0e6c93c8d62815b078c37c80ad02420f0413f8f950f2a0eec28680ab093a1e7409083c104b60eec1e18ec3102a231ca1a81930ca23afc9db41938f6e012414e91b70aa502b605686f903c614d4286849d1d86231c7cb800d07820ee418c80f51e7204641e187a30f861f1c32894351f2a012496e855302723fb42d78cad032502b637c81e30a6a143424e8ec3118e02b47cb800d07820ee418c80f51e7204641e187a30f861f1c32894351f2a012496e8553194623a409c85af037a064e0c987e2815b1be409083bb0f3a078c29986f902420f0413f8f95094602dc29a849d118e23a436c870b015a05e46708fa10dbe034418885128e17231ca1a81e30df204841e0827f1f2a127447486d904b623849db8ebf18fe194459992b1046642b461c8ffe8df3078c97f93b6862304840da863f0736231c392908314d21944a1a92dd021a25a48c18ca311d2277437c41e3a76e)) (q (ReplayFast.packedGroup 6 0x2d62133c2070352003c5f484070d02405c00685cd136a11ac23f8b590752099c190826b10ba350a4dac42b085203bc175900329b1267631a88a50b663e0a4c0d243288a003424189659d36465a49cc7c71a992436457891c84bb09741d648858cde15c42bc852d1a991fd61118ae3153e03441cc83f107e62c8c97e8b048fdf20dc7d047e3890253ec2c983a082e705cc0f7817d09063a6c0ef47d98e9646ca3e1c27f057d1ef6a9b953d07751e76380869e8f2b53245b840bd903a02f23c8c865101a0b649b140a5814a2f446f795028ef723943bd8b768e53182c28085788e172e1c48b8bee8ddf34d414b43318662131a328c80d102217b42ce45f9885235ac6c1833d0f350fa621484930922003207ec0fd01f2301218dcb89186e2e8200cc6d30031054e05285f88227187479740a5814a1bbc5f640a5952222ac59c80df014a2d4c0a983e30225054e54883c706c2037c86d40a5952222ac59c80df118e2ad442480a52a5233ec0918152814b2e041f48ab5143232f423f83b92a6e0a144558b39156a194442488a906364eb40e980a48df332f4009930c8ca31944377c90d17010c6e0e7831a8d531a9c6d946518d52162c354865107c62daa328c6510f962b4483746a997da2e0432887bd176e24649fa8e31178919d66d18b768ca32ad42fccfc117dd162e0078bee8aa70f8c85e8296893b1f2c7da885f19ce405ca53800c846f003c45a8ed10a261d6417e8be105262f2c5fa8b7106ea2b8c5298a9f0d72254c1588ffb119e208c4a2894908662e1c4c18237040e3c8c24e4237846e26b42a3c4ef0ed912761f880a300f201d4801899d193e032c34f40a3814e0d6c1f888b52a8e4bcc05182e9093a22744248ecf0f0e533c28686a30ade164c33d807b246214560748fa0893b17dc30686070e6601ec00681e102ea19d4074849c85d3219440640a386b60ba492992cf0146131a289c759116a3bac3d282fd17c1136626c84db0d3e1a842f5800c89b305f461e44b1887e41fc87642258db61b94112449d83b23e82247cf990cde045c3c8865a88a71ad44a4440b868251b21a4c0df15e90c7e14b88e11ffe0a5c48c953486233a1c4a342618c461bbc07e864a83c7014461286110ce63aa42bc84dd01ce375c0ae414b8e0e3592098c369246d04463c583290f0d02ae9db80879d86231c4f78ec3120e098404385df015604c44638f690a262e3c04081e319d23f9c93886eb0fc61afc46781991ba9021e13081110102380405581312972231c7b48513171e4afc0f187890f0e14540438ce9029649c437588e7102e208c3f18ad31d1e3fec5528cb3130248ec6ba4087801e021a130c553015604c4a5c88c7171e02047008ce9107e02ac09894b9118e3da42898b8f1bca33a40a580811c024afc66c8f07022219440558131118e3da42898b8f11d23a1c23581c519f238841f38f371c8104460408e01015604c4a5c88c71ed2144c5c792bf116a336476188150622205c18f855319d204444728de511d22124783826108d640dc89d82bb19f21cc476b85f71a9a3e7c44e842906b20d4c2608a8505d5044605581312972231c7b48513171e0c442a98ce924e2205c18f8ad30102380495f88b519b23b0c40a86df0dd633847838d4d0d7e07947fd88cf0e6606642fb8349109222741ad8f95022233fa1a4d2bf0f0e239c2a48cb3079e04ea18fc5130156020470088c7107e14542fc8ce90f0e003c2ef8ed70e550c464638f690a2604c45c780ab2972052c2a98ce882972f3c40f8acb015602047008cd903c620fc9b98d571562390c8dc8e3d064e144486f8aa51ff6114a098cf690a2602ac0408e01118e15042a98ce90262052c3d28bcf150e2b2c7f38dab1c8646e436f86eb0622194418f83270646329c49c8800863f078c3f189510d7e446a188cf690a26231c2a98ce90156052c3d28bcf1c861bac6d5808125361e8c0988e4103c63b0c1a481b91666108ca5e8cf91d1e44cc25841b98cde0144a978d8503de3d0c77b800c8297154c4638ce90a823da428980ab0102380466c81e3257e36ac0dc8bcf1596207c7218d5723722ac4375832721be256c7fd89cb029632ca0dccf690a26231c2a98ce9015636ac2a08cd903c6205c4118ad3032644ec1f786bf032a233a0c9d2711b56064c37583ef12a21afc4e99452832737940c941318aa6231c67485411ed2144c05580811c0233640f1840b0262379475380211ac23c6c3f193732276208c0c9d0890e6104c67b488c70aa633a420580ab0f4a390c5e740c38db61aac46783030185040638b8c6e8187188c32588850e5a406c452868b0372030c4a28411265d02f640f8e432372437c55840ad8d6a3a32055c0812029021e5c788c70102380466c8ce1230e1abc30e9183114a18d40cc80bd06f613d40718bcf159625841684081918e3b0c0408fb3286902069db8f690a26231c761808110ce33a44248087015633e40da81e3118e04046708c1511ca239c0c986e908d611dc2c587e31d1e2cca040cec306223b0c4638e1b0d72231c0988ce10e4a021c04088cf015a10cc0d4c4831d150206043809f0102231c0558cf91d86205408883cf06b6194444e8197245a184c2e08fc48263231c0558cf902031b7c3558de51efa0982043c1e31d86231c0438ce1120e33a4080800d0b9a40c2080cec313c6) (ReplayFast.packedGroup 6 0xa402c894900fe2a5c1b189651416001445240c7842e00a489f8439119e16d41808059131e000c0448937134e01fc095836308e232c44b283db0fe1022603f8beb0d7e0dca001c98f042e088c03f843906c60dd489f88cf102a0c042da838300061afc35a819119421cec20c923f07863d7c235820b06b62a0448d8a83175e24e479b82c71b821f0c5cf8047171a0a543128bbf04721dfc4c284e51362463a001d13f0872233c2da8217060200a402c8363126e25244a689731306264c3af805f05262594452800308a60014003820b082e107423a816c800b085c89f83010872233c2da8059005225344c98949130624dc4b9836304723544a8280c702da02240e08a908007000c0418005150608e46368d5108a91d7e48d8383a27e10e446785b5131e085c014805906c60dd45498c5708a62edc7df8bc51fa2221c4b28383114a538c8d193c68c4b0c040148d510ebe541445289930c4e189449a498f80fe10e41b1898f17d6264668a8afe931f246c4ee891b00fe263c02f8439119e44fc40a8217044624e44cf877f09ca26424cfc98f0872246c467913f042e4e0c3b389918d72333c57b498f80fe246c7fa47c387ca1f0a4b8cca1110f0d8c02c8217005210e4467913f0b6a25943f8c8a50c5e0e2239dc217227e0c0421c88cf0b6a00a402c83630eae0f4c1c48ca1221218bc39d4453842e44fc1808439119e16d401480591416114a1c6c0270d8218bc521894885f3055c0ad867300ad085e1b18439071a009c02c913f119e16d40cd82170eb21fc417c8937221225cc45287f3082e10740e080bb230e05b239dd13f00fe0d8c4528cb10fe63f3217cc36308720e34467819b227e37dc52b807f05f2402420e81c101761abc443816d12e2267c39d8bf308e2263a39dc36308720e34467819b227e0be420e80bb20120704357816d12de221c35c881f0e7637dc52b805906ea0f4c1e48f5f150226444638aa312362e1c6e58b7f14e646644fb900716ea3f0c5be4aa38d7211ac4638bcb17862a0c4fb900721de49ec7e194f095030f245a5891b168526467e38af6931f32c41ed4933808200323f8c36308720e3431788ce842f0d8c21c838d119e18bc1b188a5227e02ac3f48439071a233c0cd85b50e76009c6fb8a5700fe01641ba87f117a62a1c5eb910907a6108c17c90091ebe27dc20e8bcd01761d443a78933126a25cc4c99187042d1fc621c88cf033644fc2da802700b20d8c87290e1126e25344b989932a0a1abc3f8473b86c610e41c6802700b22a4c89f88cf0b6a066c39d8bd1131e251431780d913211cee21c8df700fe2fac1ea8aff07922d4c5c08363071a295c46388cf1526101c1ba911917de034401383c32a922a140fd8f4f1b2218bc06c8ba7114a1cec5ca8fc917b64de43a8874f1a32423c49686f71e391cee39d8ea08fe33f4421c88cf227e0d8c31780d9114a05b40e087f0842f11cc23a82171acd1fc67e693cf0fe2085a505c439119e1ad489f85b500b20d8c5058a80952342ac7e64a85a30e2eda52bca57001e10e446788c71b952a064b288a494af24244f74a43a0aa229251cc8611019282e3438629041648fa4f7c00f13bb231c21c8735119d26764838b7893234434452498fa1ca2f424b2c30125ee25923f8c08902d901fe3f8807f122e363a3f8c91900ff231c03ec375080e4b1c7fb405b922e2eda02ccd350d722b1c02c907515b501663578ac30d722b1c21c83631a2a2a8c02c861b0c5e2afc1c491a307922aba02cc7f1154e0d8c21c86af227e205445a8ac3114a016406c838d04461d7c5658d911ec21dfa02cc363114a44fc03f807d00b2016c4b8898f02da085c91f405b86c622945538a571416016c21c898312ca37dc1e48ab7155e2674498875121c226424cec7490e9e264656589db159d25963af90a68fe31abc3f8913f116a01fc03e805908720d8c1e98cb107123f349e780d90c5e05b445289731322085a2a8c7b70aa1133e2678f8c8dab2fd42d4c6af15c6294c54f8ec68aab01e403a86d48a3724bc2d485b3223e18ea26bcd99233a3cda133c399045722c412940179152003c5f7822b115a003c00b86a5179624740078bf504ce22c43ca4267801e2fd446784330aaa511492193070926259200bc00f002e4162115c00f282d005e0078bef001e4f84007856712362f2c5ac8361118e005c5f087590d4a294c54f86810fe23efc7c08b711fa237b41339445248600340da8483232e1b6434990170e561cb49b88811175a35b49ca914b02560b2428d8d192076412478a8f11180e135c115821884cf231c1334017801e2e1c458800f167e1a944ce88ad0b16246ca128267002e217c5fc8693101526d6503800c933b003c59f88ad17de22a4352800f05fa246c133c00f17ea2f2c7df8b711a6e099a4abd19317e921763858b2307a62fca2c7cb59079a2c8a2aac00f04ce2cfc5fa8eb50aa9099e0078bf51fa2003c5fa83e317e63ad45c3837517d2294c54f86810fe23e0446588cf103e0c844ce82671ada0f0ca0c83d5234a2c12190c37b1bd1099e00783e317e62fd45f48eb51196207c52986810fe220744a289f3139a255c5c380871f021c9454f899d113e35b430f8f55040e099c26d848102ee03bc21482c9066e0b5c03d84ff0b1e138c28685250a662e6c5f087ab24a21e2c591826b1a12)))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c3cd827900fe149c00c807d1232229c6de8fb50722027c2b1880d1a4626541f181790e6a10ac21988cf213d07fe48b807c80ff01f448b807d123200646de9389114e36f4385856300321f2c0ff88490f321434474906f11520aac14b807f29290aae1f18c290e6a192418d41ff984e07461f18297182a0964472401980fa0fe44538dbd11521c2c7da87cb03fe006448c8671122e3b742568535001a045c0f7865f02be1b6433488e50e6a21243cd82ab1ba210cc36988cf173218d200cc7cb03fe01f42b188a71b7a1c2c7da81d10a6614d4006891700320f8c388891907da115c424879b04f2533c351869f1f42164c8124457914e0a5c8d78455852e10e603f906e87db22ac03e87cb03fe015448b81d10a6a3ed4006856300321c44453906f07c60a5c29983f9016a48c434f82790d4a0b0c1118d3528ed006648c88a720de22a439a801883a31f2c3cc8873117220120d5d06f07da2f1203ec7cb00fa3d8c5c0407d914e41bc0e881ab00fa0f8c5778b751b9634ba16acb4715d623745a4407d80fa0a5a0d5c5330a6a2e047da800d0ac6229c6de87cb10be430c13c923114d20b541f18711093a533c2508c7303561b5a16ac8a7246229a442f8735170a13a4455906f114e470c0eb8fa114ba1bba0e8c50d0ac636f47da87cb07fa10e43cd82791702245422a902d25de19c416a81170cbe075c0e88fa102be03941558ee314a2493222ac70b16ea2de4229c6e5207510e6385884910be21cc00684390ef60f8ca9c4439914e045c5348922883b2824a3c880c87431b04785438d8a5a123a1c4c35b07ee36e204bc09700f50e0e0fd83e50ce61f5450080511d424b0c08a872900f606b40d78cd3001a181477b86c4862f0f7c13f92f10f9a371a11ec7031bf5089e36f94d0842f037c68040cb8156232a054d02715be2adc06580a883f3096c86141ed9052040e42f880c8197246c56b406982424bea02cc7a125f60ef200bc05916e2005c03440a38a262fba00bc0a3042e005c22e8059118e040c065824923ae164c960807b01d205d434f81b30db207840fc8bcb05061cb2065c017042e040c8d680a307e21174463870b01962474113930729f6164c96083992a3603a403d40cb802e085c08191ad01460fc422e870b12720d6c17e82bf0196115ca8d831703da0a42065c2170146040c1f8805924ae164c96080cb0731040e05183f1042e005c463870b047e040c49c835b057e087c40885932582347411e80ca820708fc385891d0206543c1c141038712115c081438982060d546464383a96a3ba4983423791622f5a113d4cf0f39028e0518bee83db0f749808c7f07320ee410f80c8814701645b890bf0146085c42f880b0b262034755801708ba4b040f683591ef20b6400694cf247a529c36c81db03a2405c7d084c701ce0f749b841ed8146085c42f880d002e01644ca80cb10be4d8c4058593258211740f6951902ea099c34f8fa107e60f7493b87a08147028c10b801708ba01645b88005167e032c113859300f64b040f6951902ea099c26181b2844f3f14a8c925683db01ec960817103da06ca065c217002e016446380d108ba52b42c9859900f621fc074869f2a32027411340a38e1601645b88005167e353410b801708ba231c03c807506b24b0464680a301a252b406585990d3e1b641138865113a246c2fb8bcb05061caa113c00d202e1c045d682831ae5028e10b801708ba29143c8800d299e1a7c7d087010e2214fa00bc01717ae1c2c5f98bef0a261a9410b805916e2231c5298a9f15c6232c46787951042208c219843d125e25144e389d512362f2c80192f31a06089c3ae87670a6e13bc27a89ad040e1f646b6861b06e607848908be104be2c8c0518cdb11e608da12fd06104be32fc2ee851c846f2dc41b78207002e2f5c3858bf324ae203434982c9046e086412f8b2286e7463439642278c6a18f430f87f50c61085e5f78815118e232c48d828283231c9c63f4069800a2cfa02cc059102a01a417284811ccd01a602c88c70e1601a40c88c61074230ec2c9882d0d422474a0580ee8323016440a88c709064c1c2cc819110261084213895709b1064602c88890b1501a602c82e700d231440c88ecf0b150646241957280d3200c2cc8c911de9016602c8f7123921f8c2418599260d0166463805905061c2c48e88cf086606a4767880b0b32517c006405980d20224a3080ef00b23bb426c40c785be10ba034c44900d102262cd845d2456518202cd1c91469001652b8089000a21747ba807f14ae02245f9800508720d8c42e8389042e2c8c1138f5d0eae2a7c0148059227e233c2da910901b20e32002ca57011200141b98b86800b06441498a570112085c014805908720d8c5e58c6d227e233c18085b5126e25944b988a5018e0014003820b29c10dce52b808904d3246c5f7419194ae02245f78ffb282e2f2a044c08905263f440c84089811210e400188cf06ea3c0439d89708323000c89f8439119e16d410b8301005201641b1893712ca25cc45280c708ea29cc2298005000e09a2063c439119e085c7e693cf04161a1c002408980fe2e0c001c07f00062a5c10b802900b210e489f88cf060216d404480c71f9a082c0c8823322121fcc10b8029227e10e446785b5060201644a283631eaa22920c8d13f0872233c2da82170602) (ReplayFast.packedGroup 6 0x29c01a80390e4a00f448d92c11226064c00686050e861a941f988b1037e03440448652837f0e640ad91df26b210ba044d4610d4a003446588151ed2166475b808901de1a8a0c9d2c1036a06a409bcb6b0152000c34083f306d22fbc798913308e22b9409b8c14802f02cc4898039006a0fcc0fd8673007a4b04041891b0e4a064c5fa80171ada2dc45f4855b046d064e054800307e64b0404183190d022dac1b48f3115ca11c460a9127026f03d4651903502b6252c04784cb01d625cc4c988a500f6085417987f701a7105c20f818f037d02ce1f986fd0e02003448d81fb0db200e41348ec10166111c03240b396d6020e2408429065e131a01dd149252d00e601c88af16ae029c5848d9716a602a40018b4b143e04ac78c8b49001e2d6469388cf1efa22c45a6882103262d1c12c88be806b00d41e6803b1696020c3378b4704b204dc5a4800f16b222fc0694083806a0f3401d80a707e6020c0598137169205cc48883cd16962d5c6cb82a71a4d064e05480030606287c2a08b4d1dde44845a79267032644ec70442a7902a003c5ac88b11dde0a9c1cb91df02b6203407a8ecf1f52045c5a342a7948a0e643f280d10f2218dc89893a90e221c3a0b9c00f027322d448641378152000c01a83cd143e04ac78c80d2816700d41e680b301a722bc5ab40b383de078401a83cd00762d2c09593f30e5a09645a9800301521cb439985d10bee287c2a088b51e322d24007954716b21bac69388cf244e0c0c2fe89d313aa25444978319033244c431e85290165020e01a83cd08b62d5c01d84331b2e233a01ec60b0d8e1d0a01dc035079a00e648d8b52806f1c0c383800c806b029c01a88af164100d601c88b1006a029c58b8b09025600ec01b88cb163a02ac89089ed216245845854035814e2c5c0958b1925321d1401d800f1646060458e8035000602a458b800f16462c7450b88cf11960c0c40a80ab2a3227b40da8b0b087a0fba01dc0a90006285c01e40398152029c4588b1700722c2450b83f3007622bc1cc8b210446477c1898083001e2c8c0698b1925321d143b591910eda2c7405584ef123606044068b1510923a1c6b440d3814e2c2401c88b107e600ec4578b210732020c0078b230626477c1118b1701a647e458d880d1d56212443a8c15001a0a844db40d3814e1e8c7378b1d0a1a14b448d8b1108a62c52041c0a90006029c50b812b007b3c64589403b9162029c01c80d101d6039c4578b210076460c589403b814e22bc7ac8b21162a1ae458e88cb0156205450e879108ba0034801817325e500e6053845b164210cc4678037963a00d635c891b1629000e539800301062a1a001c31b152e0fb452f800314c60e4454f80d3151600ec01b8039182200f453b852d264a29ac1e79229006a0ebc09b813914de299c23580d103c2111c1f88399054e131a041c00314c6034c5458083182201161f2804487db29cc0698a8b0006298c60884c314ee00f454383f7008a020a01ec31b152e00dc01e849c810729ac04188b107d90bee3e3827f00220a8c79489e281070c6c54b83c9091d000e17d8a5f06362a5c00187b3150e020c45884d914cd0bee001831b152e1edc53b8a9301a62a2c01c803d1cd229ea14ecebf0537278c96c408386362a5c1e9848e800730441c88a9f06362a5c0698a8b00060f341eb83d314d6297c5338a7302323e2c6548d990a8629fc0508535050a11ac4f08c831505000e1fc8a6b0106299c84b84d914be29cc8d38a6f07222a7c00188ad1535020e05483f914d600dc01d829b04460a7417d80d31516020c01c8a0314e60f744578a9b09d229fc7c58a5f026e04e406e80d1073210cc96088cf0b461ae449b908089d318743579187086641341cc43f980760a4c1c88a9f00720e6c91489d7075e299c23583f914ee034c5458a6f14e614b4223842922ea4784274879e87f30c6c54b8037007a0fe42a844e98f8a2a4a26cc03700724292261c7cd095b14b43378edc87f313d41fc449d8f623ee222bc3eb19d9034e22b803b007a034c65f8a8681a7034c247c8b114cd115e0698a6706362a5c3d283f991622a1a069ca7301a62a7c4838a9281a70c6c54b803b007a329c1fc87a5150e22b454d800514de29cc0548a9b1fa22a1c5498a8f1406246c54186b91a4e233c1818433221226042d780d314fd0fe60548a93007a00ec6538a03197e4afc543889f115a2a6c7e88a7312362a0c35c8d27119e18d4181910a87db00d453343919526241c539431b9526245c53942d5899a26fc4c684f9102e1612155c0a90de21bcc8f3918706061abc60182d51fa20aaa16ac0a912de187428d42ab81520c0c30e86350c6e16cc0cc892f22be0aac37986f118050aae345840d11d107fe0548f77020a235c4748021074642420e8ce03094a0d047f540f396de461c5b0407f85ce0b7c0bc816f0b2201ea03ec09d013e0fa46c140199b7a3ed43e588a9114e41bc455856300fa006403f8919072207fc45c81d110921e643cd852704f20c6c1f680f307f230a477e845700f20aac40a82d488af493454443f987c6533c7d092771fca1a7c2c986d687db01f403f87cb1f6a0e4445c8dbd1152229c2b1801903fe074442487990a4e1e6c13c831b00ee01d442382aa863707bc9108eb883a3246438581d11232309c38542d5a13e0b546938c808557)) (q (ReplayFast.packedGroup 6 0x19840a2801484bb040424687170cde029c1f984c7120e0d2c30b807b01d6056c1cc86590ade094e4588ad504a5093e33780a707e6196c38784970cbe14a400688b1120e123428486170af20514263834b229a23d20cdc083002e00e401a80a7116a066c0fa807b04ba093c483828c849f07d403d80a7116a0404246890711da093c1a583f303ea19bc0df8661060e03d40db8343182e096c1d6836916d5097645788b504ba2472146c18d049f14b412742718a1a085212ec3590fa21f1401a80170f46020c0f7866f0072029c1f9812b112212dc445825d031a1b6439085eb037e0c1c4078e0104e210a48e7427186d23b0447b88a4837f06fc1cc425d91161f443e2863f0a1a14a410a800d112e0b5c1468342833722bc00b866f07e622d40cd85250a52159412c815f02c2045c075800d00f60d2c12184c7278a1234448891c8337020c45780170cde029c32d83f3025622d436c819b02021234263817311da0d2c96587a1049f22c43f0419b9bbe05cc23588e90daa2ef20b9c899098d020e45a80832a8e05ca041c3f30336093c96080170cde22bc0c982a70106096412e800d014e196c36c817306a6131c235834104e20c6e03d80eb04cd09c6007944d116223a49a4425d8cde1c3432d4083802e19bc457800f0336093c9608193054e18fc01c8035014e0fcc095801f040e22c425685090ade020c0d4827104b90a9e08b87110cc509c630385e719bd097638a861683534a6c8e780c12691020e0d48083202e00343038f468327003c00b863f007200d4053812b0a1a14b445882150352064a127c19b115e22d4007824f12390966073883702b5093e03c80170cde0fcc45a95470c1a093c22381a90106064c80b856f0b8a55e2127c0171cd2183445a9547001e005c337863f007200d405383f30256093c0ad82590ade1434458821484b301dc39385b90b8a1a82127c60d116a551c007866f0c7e04ac45882150a1a15dc09f8660842b02a4001929b1b4a03141b48c151d8211c406091270bbe001c78940c596ce2d944e78b0a818302a40018369182a3b042388f312266449c2ef8f13011e03140608993114a389420f82f70fed066e45788b5001e005c3378039014e05ccaa3819b042a1434296824f027a22c494d8da50cbe3cf4032424f83de005c294800d06a61494296850d116a551c0cd81f5001e19bc01c80a707e60964960807b073249cc121824f00ca20dc94d815d0ac222744248c151b49096600b852d0a1a22d4aa3819b03ea19bc01c80a70c1a096436c865f028a22142dc85c5285d096600788b100ca4a6c7608da4842b551c0cd866f042a18342bb8237828a198210ac1f50cde0fcc96086d700f608541cc82430cc2051439388371de215d210ac66f037f04f4330419b83de064c0cd90170319066e22380a707e6120426d842905ae0b9417091e504ce03bc0a793448327111c2928529001a120426d842905c203ba0c6c66f0cb5005e00b88fd002e04ac484890710ed04de1978642802f04dc00b8039006a029c1f9812b0a820634457819b032655344af81bf0d9202a400191331c3a46c446b861b192a1d543a6895b12aa272c10a8930837f257caa688a3193208dc0df8bc8846f228c3728c9d0746192a0dfc0a900060db41b588a31c3a04ac1ba8c950d8606fc23b83a312a2300c326895d01c602c20dfc0a900060db4451812b06ea239c429913712ba22c4071825d0c71064e0c988a306d218dc06881bf073222c403291df085211ac474939d010e232a0dfc433088e233c5b7419b8a82066c21992c1088e164c0df88cf03260da45b741bf8d4a54841b484711d82106436c81630d39066e2a081bf046e553446b8e1d192a186c458819b0c7216c412c83692a4206a412e83190042003436c8eac84bb02a4001836d06d625546018d17016213bca5142598152000c46b8e1d192a186c89991b1099e25444ad8c03137a272c27c8fab0e8a085608290a8833702a400188b12a9a235c70e861b06ea03440cd839923be085489991b112a2256c4aa895d1396261c07180091fbe04149c5864d075a09c4546851e842b000c054819b06ea0db41b480e32a4225740d4842912a211ac2408215004108de458819311460da431b806501a206a41cc91df085211ac24088e9042b239c00686d91092357c95e41bf8d4a400c458819311460da431b806501a20e6413391df13da4e8c9b64193800602a4893913303262e7c5e48a3711ae484c46788cb18964d9a0c9c0a9000644cc8938f7d12a2255460189bd12d2064c5178b111756349c0df86211f4a042c12e41bf8c6a44b426785b309f1064e05480032266449c7be8951137a46c4749861b192a35ec37284d1229607fc27c418d8256150445780a9175a2f2c529828317ea35ec46782b118961b9c18185b3125e3c444ea8372826f005c01c812b026e06345de89110da906360958911000630a477e873511d2008423c819317762eac5e490b719323ccc611818d1579064e054800302722ebc51b8f188273000c0108de51ecd04de00b813881671abc5db40179226005a01dc0a9192a00ea00bc673002e07ec01c891b07e622c45f78ba718522edc0018c951c3a1bb452081ff01ea2f544dd815a802f19cc0fd80b3007a246c3928039006a005c09b8bef011338742d59126802f07ec0598673002e) (ReplayFast.packedGroup 6 0x155611b81848aa313d462a8769060212f228fc2150309146ea498d82875f03fc1e583ae8007000c68b41ff800607fa054c0a92211141600180a90a09144e00180a91e3103f600180a901f902f605480bc8a07000c05490348623000c054831089f7000c0548cb287df02a400183ee89d7000c0548ec68163000c05844e98152000c7e743a7800602a41d344d9800602a447d44d1800602a488144bb815212ea265c0a913cd068605481a0898b02a430c44bd8152530225bc003015228c2168c0a905a112760548df8892f000c6a9448f800626b2246c0a90006140a231c0a922bd1176054800319a9116e05480030bfd114e054800314b510b605480032545106e054800308351066001910c882f000c0549136881b000c0548f6487f702a494b43f981524a3a1f6c0030152438a1cac00324dd0e46054800311350db6001862886d702a467b435f800602a4510435981522a921a5c0a91ab905a600180a902d10d160548462868702a486f434180063e92198c0031ea90c6e0018faa860f000c0548f84855702a40018f88854f000c0549006853f000c0548acc851f02a40018f24851b000c0548fd884e3000c55e425d800602a4275425380063ff2127c00301523c4a123c0031259090e0018930846f000c615422b800602a46014225800602a44aa42158152000c4a841f3800602a44ad41bf800602a44a5408f800602a404741a9815224da0cdc0a91299019e0548066832702a44a4418d815224ba0c2c0a9128905ce0548ac8828b000c494413d8152000c4a341318152301a079cb79044a2dd2062d40f1e8a2c5a040c0811195020e8fc8bd52a2e2e643b6404d8ce651d2023c3bd1f4e0ee201ed4eb17c100e630e8f20806b1f343b84015802a242400bc017002a19bc01e891b122600e401a80470866111c7cd852d17de338c0794047802e005401e8c2d1236011c36c8703001a2fbc01e801707e6029c00a81fb0a5a239442487a11dce4cd419840478a5a063201ec017002a07ec33780470df600f496081930ad1011e1f98017002a246c48981fb0cde029c45a8047088e242402686a50aaa22c43f08bef2222511ca49835f098e11ac24188e7001a2124a558cea809b0054489801707e6246c0238447121207ec33780a70106182c0f987430db21c0c0068481009a131c5de8bf511ee279409b842c81070054489891b008e242420381fb014e22c45f7808317da000c5238b1d176e2f6c5e892670555020e22383f329a223a49b0846b0636548c214404d8db21c1c38194d111d200341728d1e808f005c00a866f0c7e00e401a80a70256011c39b88b112122fbc5b582151cda3cc2023c0350072005c00a891312122fb402392c10c7e029c1f9812b0106013436c86c50aaa0c6c103806501822fba041ca8517d9011e00a8913002e07ec3378039014e182c4848bed008e1d0c36c804d119e53bc4f2404da9de2c8c5de8b7117c223dc4f2868b06d21034a314047806a00e400b80150c16242445a866f0c7e029c09585c511621f849cf8214802b00542238017115e020c39a866f007200d405383f311620e54098804700ca0da42198735018a14b4330865b01ea0134006872122ea21f424684bd1c9a0d0a062c73517b6233c5dd83fb17a9011e219866f025639a4023804d80ca39946fd86d9119e3b045fa40478c7e031448382710cb5005604188af002e19bc31f8039006a029c1f9812b027a00541cc80470a1a14b4292852901ce22c4026813f0cbe05140628e9b0e3208520a2d29b116a247438c8144809b4a6c2868077009a05140f7811702bd051603b801b001a136c774806517b60da40cd9237255e204c2de94b4809b013432f815f03de03164838720809b143431f812b022e06dc006890709b60852023c3f3002a0e6409e8017115e19bc05388b5037e196c33086d9022e04fc0238259116237343d1804d0ae213942e385b9018a1f140b9846b051e4c14110880b067204049dd40c58fc224744768ee702010136300860d001a532c3f0404789f64d0c2b84015827a01e4053822b0446091c10e821b018a0e5c09e8077010622bc00b866f0c7e00e401a80a707e604ac098801b030a10bc080848d009a01941b481a90cb2005496887a0802b22d4337929b0fc2051400a84c7008e0d1414f8b1c83530134246866f02b63e64330929b0a1a2f6c0cd923710f213141a1419b913e353c7d1413183de045c0ad40c5843a091c09e80770106005c337863f007200d4053812b0cb61c3c6fd8c130a1a006c006842f042a143424680c511ea227c7d18fd510922b82062c48d11ea031443c8130830b081c00d842f0e4217ac2f9956b102606a209ec083002e19bc0cd8185027a090c12781ef0e4208dc77b424f827a005c3378661048604f400b80830336061433780a707e6045c3908ef70bca04fc2b7839904a60fcc1cc808300ea0c3418381b7098e10bca244243827a063400b413d802e020c0cd8185115e19bc01c8035014e0fcc45a850d0a5a1494294824f04ba07d403d865f027a20dc121839884bb22d431f83f3025622c410a865f022e003424084c706a62472127c3f30e4219640f781dd02b6131c07585ad1239061633783f3049e1c5c080871904ba07d403d89070c2e0514292865929f20614146814f0af222c4284428d8732090c7d041458cde))) (q (q (ReplayFast.packedGroup 6 0x25a305c50f0661169e3fd87fd0ea6169c2eb860b0b051dc62408c908ecf20840c6475d837607a23a8c8c714662ebc39a80088757016c5dc8b130ea22e2c3db83ab113e30a46cc81190a86096c75f8cc308d62ef447486d90cca4b9c286878b17651d463ae83ab875634dc3a8475d985233bc654475180b62ee41ee8b13075618dc068839911623afc1118bb123be395c4658bb5102a20347678bb68c631c54318471f831a3562318c3c300b62ee45d7875116260f5c1e68af516ee2d245db8631120e46945de8efd117e2e72318c76717621c7c3a8805b17722c4c1eb83cd16920f0c4638735175e1ecc864863109ea2e2c465875d09de20840558823176e2bd45198b611ff6061424782070fb230a489084d68ecf22c438f47518e3e1d443afc8b117611d4638f83c300b62ee43a887a30f621e945c58bb30ebe2d2430cd2f10c324ba23afc05b17720f3c5bb80a715e91d5e4ec83728ea3231c39a8b7711962edc4108823175e016c5dc91c5176a231c39a871f078628cc46784330c621d7427a8b8b014e2bd41e78b4913ee241c5d98bbd24e20604610825521660fba318c6350c7a03448ec86308e8338d46ca473b8e8a06041f7471f965e016c5dc83d515ea0f245a48b7707861c7c8d287288e3f1c5438f4729800a2d8238ac71516ed1c7e4638735173a233c1c08d728c5f1c24493438ba4c600521a4c19908c502ce1bc838516ee0eac5bb800516c23f4451988cb1f0218bc31b863d223a187c2d991a703262bd44e080b309f104265a4871f000a2d846ed8109119218bc8d383491bd20e2a317cfd114662e746149347242635cc0c9837b114a133c274c751048504266ed8b490e3e2ef47e88a33119e0e3c1c38f870d8213a4068862f01be0d241b289671e9e03645ce85191db6042238fc43f119e0eae5db891b1f0d09765d983610e3e016c5dc8bbd06c244cc4468b771fa228cc1d5826b0e5208ac2748f8104b91ca65bb872917790eae519805b17722ef41b09133111a3f444eb83ab0e5336ac5d7871592362eda1d5c215045606fc0c284e912d6484c4658f810b6637740854107820e0eac0e48f768e2718e4a5980e28e1f3264383d2130a3d1ad61fb80e502ad1ab64f192328d534c6c1754619876e371a2ecc811101a444c2f68da68b4b217c44e456398423df427d452b88f613ec4dc8fdb12f6378228dcc210271094e3d58d9a83571d1465f81110c5100266f2872b1196233c12985af07f500060048001035513a63578a330d82063222acd01212a4b72059ca3300b62ee406f845517620f5444f88a30c3e188472d80db071610fc5db80b309e2146c27487d31625146e1118a3309ca13c43bf819300ce2054414824313a22ed410587fb0ffe17642d240b381be231c31e87351b96246c059445589ea18e46ea86c30a091076333841c887307ec1f0844708fe246c7a9441d8a5a1f146b788d1023e19821fec57d0d5a1a221f1c895098d098e35e8262863f008427d4251966e037c57e41cfa93a0942078c0f1106d006600c8919258e00620e0c02b004e18ea0d5c61909f102969988664803300644818b8111fe006600c839b0e0e1c2c35c8439052e0f8c02d861d0dbe23a405288e482471b7c47480211b561a2c0e084fa814b0084344868b0382176427d401991521c1c091805b014a006448b86a8814b1c1c00c80a50246016a052c6b916f6381c5b9401991521c1c00c80a5226a016c48b88ab16fa2dec30e8b290e8a3b545a140a5a26a016c4558b39039e187435c8d2d15fd00663a088a90f92006438586b503560294455831f07c6393c295852711ca4d84424879b1cc60b9414441ab922e22a43a087c90e0e1ad45c0870b0d722dd476983e300b639f42868f630195006638386b9115206ac00c80ca814b1c1c35c80a4835706ac383870b08aa0f8c02d86df0c3a41bc45486b907fa245c5a98ba706c2158c8968bcc87fb06ac383870b08aa0f8c02d86df20de0dd445487dd0d721c3c1fe8051190e4d84972927d28f2282428d41ab8e821c1c385845507c6016c36f906f11521c4c9b081ab0e161b7c38988e510920dd43ee89170e2a0ff4028841d25c91c5630e86b91be11c4ea688917208d1c3e35a93868e0f3f5c5e24703887a0a3a102c1a704091bc60bc842a8aa71cd470341238aa644d400c81228ddf105c0c24255995a085412a46d5866e1c4a369c21b051519f62868cc0809b01347378cc50cf91ad6349891701e51a4e2838bc48d0f068c0db40e1846e25fa06cc0d901c21552338cb8d245e2f02174c52f1c5d0a46148883905d119a64b482248ca714ac303857683c71f6c0f14497892e061202dc05b16ed192e53a913c8c93028404e810e8c8703541af4629844a261c137415983e248840ac46258db21a7477e461980ce270a30bc1dd22e117ae08f91cc8b0b17ac2c2460b939a0612300c3f5267117fe43988128a0f141c5d345eb931a08aa1dac3b51f41174667389e323aa00320a9c15317d516b62d6800c8b6b08bc21f8f6c8b63471c26d45ad89264eb22c8cbe5166e0f245a8458b97e62f5c9ab8be08aeb53dc1c34571903e20740c2456f978e2ea49c886db001e2ee21e2ceff163e0f145aa4569906e197a2b2c2dd00f5158e7c08fc306c231648218c8f0ea2090c70e80210449156e121822489971a2c3448ec10995) (ReplayFast.packedGroup 6 0x2f7c3d693c8809b006424a83bb0782027400f87cb117605bc0e5876110ce1e5c3c98bfb00621e243258e9508523d3418a84b900f64f8c49385c3009a1d0a3c4c00f00b62eac31184e50c6a2e1448487348c971dfc458864a8ec3027c04e94ff11051d46406807f10150aa600c83bb07820a2c73082af05522274493472981ca3e82317c0190c5e23d2390c0190c5e394a38dc1f313f51c565128baa8e2718d431b80dd09a11c2e00c8b828dc7006448f46bd8622358210ec21d0dc5000e00181928c9f36c45cf4019914e006481c46318dbe2de22f3c5f30bce1d0a2fec5c90b76203a2f6cf0516e911a60d884688ba3087c3438e588afb38c45bc4549813e02742d643b58d4e2de21d2c02700520e3a14bc29716d90d1e3858bf285a716042be85548513524c408880d1b0617b41f4426fa3ee064a0bcc26f0422002c6a1415582323d0c33285331c2e3cdc1e084a302aa0ed40bc8f96849f489c73840c199460da40608007049d016e02d8b7684e7227c3b040b3832613444b0871281170b4c06940878a520032042c3670485016e3c4808517761af45da8289165e016c38a8bb90c6202cc5d98087000a2d844708bb70116214c010879111ce3bf45a4846b14322c4c1d28bb10f76174468281210946172a045c715175e016c0428bbb177218c40598bb305122cbc35e8e8f14662ed4131907100ce27640cd899b0326261c5db818d000a2d841a3871b036a022c3758e87227623a45a48731038a28642fe8b13074a1edc1398bb10a921eec32785d117391c6e2d386e904551af638a80850e6a1af40598bb3010e0a24597808517761c54318800516c20a645db885f175e3a3c5de8a331842232c4678f7d102a0c0c219880b101a0634173822b00fe4c343c88b488d7b02cc5d9808517761c545db885f175e168c35e91f511962ec440a87bb101649343cc4299890a394a043c789010a2eec1448b2f0e522edc38a88e10e36021404381b50db22eec1448b2f175e28cc14c8bb50b4f04f44724299853202cc5d987bb010e07740eb82891052543442f9121101604bc38e87cf0efd0a6604381dd036a027c36c805b0e2a02145dd863101662ecc1448b2f175e2ee45198bb10e4200145b085a71e1e08cc5da8dfd177a1c6c8fa88e91f1e439474788e5033621244cd89b9068e11ec14c8f6d04b610cc98887508b4f2c4c2d387899bfa2ef22d3c289165e02145dd8715000a2d845d8808703ba06d404f86d901662ecc5d78a3311c247d438d90e51d1e23940c288490b4e2edc1ad87c714a240b495587508e432ec404381db03ba1b6402d8715010a2eec0598bb305122cbc5d78bb914661ecc5db87b116262e2c69c8b49120e2ef438d88e522420c445da40878db21c540428bbb01662ecc5d787891bfa2ef439085cd0a6a1f845d887f10f462edc7b180871a4d1fc60598bb30e2a02145dd8289165e2ebc51988e911ca0cac00290e523ea3a3c5b0819b031a27e41158e87169228645898f0f10b11f8638a8dfd0e4217cc3c480b3176614d41ff8bb68f131c546fe871a8ebf09fc73a8cb51c4d1d4671d842b085205e41728ac48cfb3abc73a40b3976e02cc3fe44438f121e343a7851c87570c9c27d425d901648b444e41098042158a059c715175e0a2459786310d722edc3c088cb119e10fc483825d021202cc5a441098c621e041448b2f04ba042215bc0f70819065623b920480c70c0c4d589d313d2110c0318199032a0dcc4124289976e0a243fa8bb307562d244028bb50e2a2ebc4838bbd1d0e36ac15b875116c2111c3af884910c63b3c3b88e9b182e074c45886650cfa2ec23afc907177a22bc1d58b490e2a2ebc7438289176636ac3a88b610ebe20145da8b611776016c5dc83750e2a2ebc51988b117621cd454e8d27119e20541fd880b031216342cb86508ebf111c4028bb50ee238ec8a78c1705ca01fc562816f1dc51d461448bb3115e2eec02d8bb90e2a2ebc5198ffb0ebd0dce31e84f506e50ade5de88af17760dd438a887685132edc48388af17760dd438a8bbd10ee20145da83ab169222bc5dd8bbd0f021f845b08bb70e2a0a2440a873511950a26890885f140e203440582e70e3a0a2415b87a087572edc43c8e0b177a0e6c4578bbb100a2ed41ba871500b627dc1d587510db23bf489087f10cfe1fdc32d487990f238dc5de4879915e2eec5d98715175e36ac02d8bb9146611145b08ffb1d0a1d7e3f2875e817302e412348779dfa1d4242ec81f20f120165db87e912222eec38a88b11009205e35280ca900b1cd406547fd92222eea3fbc3dd0a6a14cc142828725de01047c947f580b62ee45d987a50ebd1fc65a483dd1a662ef48b48cb508d60ef447388490fe22ed48dc8bb30a6a4cc23f8cb491a662ef48b4846b07ba4a945b08bb7196a4c4c3fa8bb312222eec3f8875e8feb14d402c47f3a1d6468417281008b4f2ed420b88e4812f0cac04b42cd859a169a3f8c05b17721c545d78a3311d21bac3748ffb0fcb362c1f747e38346006a3f0c36908e218c438a8baf1d821bac3eed13308591f2e0eb88ba8f93048433247c38a2e116e10a913908b51cde39b889c8d0f1a1c218479d87ce1ef2328d3b50ca11e56798917301ee04c23c8c36122651dee3d692650e9a06046f191b91c86072427d40978646169a03fc2e505be01fc006858d22ca)) (q (ReplayFast.packedGroup 6 0x2ea219cc0190cfd0cbe00c8b00862b00645ee430980321f7a16dc01917a50b6600c87e6857300645fb42af85820fdc02a42a9847e5392101ca0d090e11ba0e7c02b1af628ba061c0c31c61072e4108e30837709ac7248e0f0bba216a0d1c1cf0f31061e007805b289e31b45b189ef166105ae00c80e91165007600c88f92a820074007805b0fd2068c0e58907144e2dec5c28675055205ac5be87450f4a06ec1578b75030e233c1bc820318a50abe4308d370fe506ee00c87a50e8a289c007805b11c22d0c8de8361119e232c220843f104206140c988a513e60db41358e49197e1774744885a82d700641548905120e068c430816b0db203cc8d08e53168646f423582b906c219f20b5c0190552003c0e589070cea2e1451381a3080e218402d82af1146188c3158b7522422dcc4678433088210fc71887f3069620543968b43237a25b40bf81bb02d615ec34642af801e072c4838675055e016a154c1cb120e00745bd82a903450abe157881502fe0b4e2bd8688855f38c45c242a9801e2e1433a88cb001e016c2038b850cea289c4108823119e0a2e27b84628407208406141cb920a26720d1c907003a24140078b7916f62e145ad867510661f6431a91890c6e0e8489684ef087613620c3d04316e9058e3a4874b096d053600c92b71705007648288611052202c2bd800f00b623840a6801d02c623e44838187025622c46b687350396068c47a41cb801e1cd44708d6d00b612542908fe309d62a6434441b78e2a2f220c3c861105223e400e880b0af6003c02d88e1116235b439a818703471b643444187801e1cd447a8df10a41058e0b18861001e22c4456806511ea1cd429089071a6a2e120b1c8611052202c2bd86d9115a241c0d1401d90c220a4405857b02c6241c47c801d030e0ce447a86d90347003c02d873510661a220c3c8611052058c4058187036e003c080823b11ea068c26f800d0efe07643dd947e8347218447a882902c6202c0c389070bd23dbc08c8664830f30fc69e82e5001a04040d1401d9052218447c89071016058c007801d11ea492c0c384950932109c210800d0406165c2f4858d0cca1b4432892610365061e47c924e803b20a443088f9120e202c0b1800f00b61fa436c871902021c5c10182e5066a0b640e587d1113a1b442db88b10b3a01ec232801d030e06ca0e5c57b170a1d640e588cf11961a345bc8303031e1cac5138b730bf602a20e5c6ab16f106de3e8800f120e19bc0db85b70bc2493426f90cd0efe22c453a41b78cde2274197830506ba01442bb85790a52137a0d1c5970bd205be41b866482c720a451c414d80325502018c019006222cc0078031029a4fd42228bed1b96232a0a6c00f006253fc482805b120e01320a3c01917d50136055857c8063068c8758495028e0f0419b821d1cb23a54026800f11c200c4482816f1f0e09fc157877f09ca05346b686348063068c8758495028e0f0472c833705d6087474a80310ef239845c04031834632e40b18495028e0f048758337009a003c02d88e10062003486c887b1ada468436c87091f0e1a2a018c495028e0f040d190eb1cb20cdc1758079001e32e4470809f0de21f2c01885a1234235b43cb84e309ca534c4848dcb0c69068e24a8433028e0eec25c81a2806331c40188c3e82df0a2c43383ff0f7646842f7830925010536080865f234219942ac886d1999051e24a800f028e1a1c2144147801e12540a3814d066e05bc2158e130866068e026800f1b96233a0b7c00f092a051c0a6833b23420284026805b2a4e06dc03b85a102de192432c84e31f0e139482b416f828e003c0b18495029a0cec8d086d900b6238438289091ada372c345414da75a0bac03a81b6828f1254007814d05c2051a0a6d35b0299051e164849f0032003c24a85d11ba60f0c103804d028e46840e581a302420464006886d124e111425c8cb902c606dc0c4800f1f0e016ca15902b1672233c21f88cb05a22f6c1b68f2f02de1a3a0d1c04d028e068c8d041cb8032219c968892703a6326a0d1c00f039636840d141cb909203d4007805b1e0a28945e181a30d0620043a68bc110ce23ba0d1c0f5001e233c21988ef197221b40e9800c828f003c24a85d11ba603d436c81db020204941f3800f0bda016a026c495001e016c02681472342068c0a682e1043e1c2408083c11792361c5d541a3892a072c1e081a31ca24eb20d1c49503960f041dd81a3066e10a425c8b84834712540e583bb028e4684026800d0e1217bc2f282d30852068c25c862f07fe20f415442d3828e4684384804d001a17942f7849503963a5415483ff17d9072e07a814723421b640e58f771755072e007805b0e0a22c408c8bc9167a3d5c5814147809a12540a381cb05a64eb419d843085a7003c0db80750346385487541cb892a0f046d3886d17d9051e0268495001e053410f81470781053621487e30861051e00c800f092a17446e9804d05b60cec006886d03960b4c09283e707c205340a389270bce11a408d801b19710b4e00784950ba2374c02d811916060b4c484844517fe2f22169c019116210120e5c00f092a17446e983e5170905be1b382d2809b1254007809f013a01340e985ad085617447098b84809b12541e0804d23420c240eb920a809b006424a83c104b62fc45f38849009a172c13b84a31642) (ReplayFast.packedGroup 6 0xcbc45180cf09291e462be88ad05b5006e0c1801b01cd0876651822a80fb027410e807c89a708ac4c68747188e350c00584d31562329c3d48628880b2aa42488287080a0ee23c4c41711cd1de60be842a8ec31cd443591d48ea30ce432d47358e0a1c0c00647218d7639ca37fc0f502323ea419d457d8eb215660a3890b0af9126e0cf94a500b50db606a84bc82ff48e4457923902fe0db448388b123d10db645893f482ff48e400e817f050e126c8b48b8082ff205437f887102fe0074457836d0ab2330c0808d9c8dff007437f4719a03a1c8238bc6a7186d1ab63a6884d18d5194608282468bd3241c59c452381261ab206bc7c501ad140614280d689bf08f4006433d9b320cf42a140119652003c2e88f0107aa2bbc328800f0ba23c040088b7d16520f545778b810e2e0f0c31f84df16e61f6c02883bf0ce6184487985f10a463b64a588905170e40ec57783bf0bd217c4308867300a21f6c2bc86ed03ee186c03d87190a0254b20fbc1f70d961d0a38ccaef0ce61c5c558864d16fe03d459d81f71dc5137e00785d11e0200445be8b2907aa2bbc5c0871709be1eac3928905170e1c6444f81810222116c394c6f72002388238cc7ab1a3236fc8ac81c723c6116a38bc50d11860efc9cc46518ca22dd238ac2e507d1058e44f816284bf1ea412f40838fd2020a388c6e5117d1a7623f869c8e1b187465d46a19a7a1d42268d40709a107ae1f081ea8d0301d4a02401b8d02006a0c1c68103051676340859c80b71a8402d469f8d3e016a384d4cf00b503be077805a82eb05d402d45958b2a016a367c6cf00b51a5e34b805a8d331a6402d417182e2016a0bbc17700b505f60be805a8d9b1b3402d47058e22016a380c70100b51bf637e805a8df71bec02d46cb8d96016a363c6c700b516662cc805a8e071c3402d459b8b36016a2c9c59300b512ee00f85331cdd058e4508162874b0e9425d425f8016097a041c75901051b4646394408d470f243c8469d87ce3d4a34dc6af1bb1154e4639428891b47d424644d78d02154a1fec43b0e050a763e2829c83630f9c706411b8362046a16ac61d07f903663d28c52804f009c06c42a18b660b5207ec3e109ad01f6150807c80bb017407e41e387c2078a0dcc7db0371134667d88f0832f1f340cb44bd80561342014c0290979121e243920e8d1b32d43ce46538f8a194a345c7cd1f911a1e1ee8f928d07115c74844fd8f7e13f233fc7d5258519f61f88c9e849b1efc12646778cd619da33dc6a71c0d0a8e3e082a28ceb1f6ca97423d8cce08f203fc2e700fd19667f18cc88147028c1a342fd803a0bf214ac2950929189e7b5833a8ae72aac14b456798b60d2a211c42305b514f64db829688bf50641a343eb88be0de2100ceeb068d04ce5368cc881233d7c24f401187861744780800f165202445c3801111ce11ac71440118ba221240088b80812309fc6e98b5b000a04ca007cb810ba23c04594800f16fa09fc1ea8aef002230d44f18b751e5219643438b84801f14f400783eb16e9003e1008b7901222dcc3d588d320d6003c02d88550acd0fae59483d515de2de478085d124f60fac235867a801f08045948b7901222dcc3d583d50ba20e6c28b8e2111a6346402d889f0c4e003c0888b872002127229ec20117022ca4048878107aa2bbc78085d1078624ac2b985ef0a7a19d4765927b0cfa0faa33acb5b000a2e1433a88f9170d19d633a90468ae708045c08573170a23e45c38e4316fe19d64158d928ae708045c08b2916f20f542e888c7000a2d6c13d8b870a36390c352867516fe4d8461d427b803a00c2100cb2901222dcc3d5878107aa2bbc2e883c30db203cc08c86650a1a24ac100827b170a233c1c08637077a227c6f5427b81221e0436c8b2901e617441ea8aef023219944958b8116f223e45c386df1816016a100c6a5076a067e34d805a812b1a7402d40919e0202443ed8b8081233c042e88b2907aa2bbc04a867f170202445948f010ba2181c1ea8aef012a2dd402880f30786027c30d903b0a1a15cc2728d7b0c721a941da80d106ee016c0ab88a50402067c3a6935f16fd02463418f010ba209ec0488b811e02174459483d515de02545ba8659170a0014345849316b51a2e65b85d08d0f124c342c00516b51a0e59483d515de0f0c2e88f01077a025433fc0f501e64ff233ec1dd0bde024233dcf010ba209ec08c8665263e405c5c38c8300b519e6351805a8cb33c042e883c307aa2bbc08a865919122df232cc8f90ba20f54577811516f202741e18b870c3622b45bd87450722016c78b8b5b248a19645bf46698f56145c8338fe110aa215c334465990562914006849307751946841803704f60fae08c83eb077918be44e8353084118ae5ab93f3119517ee41b87288bdb0ee41ee83e51ffd006600c8fdc8b2300642c845d180324fea1e2c0190789170e00c88d88b1700642c5456f803215ba2dbc01913d5033600c80cc85fb006417e45ad80321a122d0c019116d165e00c886e8b1b00649c7457d803250d22acc0191a8913de00c8dae89d70064a3244df803241f225cc0190cf1100e00c8402880b0064202449f80322c7a24ac019178d11be00c892488d3006433d446580322f92222c01916a9109e00c891c8843006449043a1803222ca1bcc01917e10db600c8926869700645cb433b8032))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5a313c1170a5719bc75c437f8b32067a10dc0510faa18143398ea11dee39e20dac91b0929025e2e88b5306fe0f1404b8b530fa617441ad821b143e2c943998b570f9e1c94315852b109222743e88b4f0c4e059430981b514a204f42c847d18f9e1c9410d862b078a025c5a987d30ba20d6c2958849113a48b4425880b0b21189e31583c5012e2d4c3e985d106b614ac42486268a571f3c39983c516a617441e1852b1b9e1f42313c89d0bc61342295c8e7088a2ba42e881ef0436159c3e7873316ae2c941ea8627001a0c640028e8f0a561bac47246278f9e0f1404b8b530fa61f7c5a78ce71ac2189a3efc62b0436159c22287cf0e662d5c5a98b2507aa1eac71e80051d1e23940e4852b064e355c2c888630ec11f461ad84c708661c945ab93f3119d18ae3e78733102a1c9431547cf888a2d4c5408b248e673ef42e8472d80f605dc34f4615834629e4270819e8bef13842f3c5990bc31bf40cf44838e8618542f085e7101d11ee33588d0812f11147fc85d1012e0dfe4838b58812f174448d891116ae025c9f98482812f17442228b2507aa2ba448d8b4b12222d5c21281ef03ea0dfc76780970195109636f86ab0a350dfe21184450436159c2e883c512362d2c592872d12222d5c1bf83d51d1e47d450f90e5031a25dc6f08fdb084a1ccc6bb437f8436159c22287b1164a205474c88cd0b220dfc8fc40978ba2246c5a5891116ae1aac21191f5143e2c948728e8f030a256400288491d9e239c472859119f2072404b847a884b108c222821b0ace10942e883c506b6246c5a58b250e5a24445ab800516820f5474791f5143e43940c689771bc23f6c0c289590e661cc447480210bee11ec44e81c50f8e2d3c7218e210b22189c21482df05ca01ec39a87cb8b26067a399ca1f088a1b64375819f07de1c745a7472d8846111410d856715d217441e2835b12362d2c5928a1f0d4a120c0f081ef1fb61cb439986eb0bee24445ab90e511963a3c065881507de3b3c6728b4e8907108c22283c3084a17441e2835b12362d2c59283d5143e131c235891116ae32746518c2111ce00148fa90e511963a3c0658627051a21245a0881507de0c6469e8483169e4bbc3e38798884b11142118b2516a62a0421287bf92221742212cb5708662c942e88d510b22001446788cd16821a9435588152556164c02d817d084a3b3c40747a99ee63ae2078cd2b01e1086e222821b1ff11d862cc880a843711145748761078a1ea459283c30ba2086c41d88150c55086e33f87b50fb60e24028835b058e086c44e89110c0e18345ab8d97032e01ec88a81f5098e112caab47a98ba20f142228ae90f6a0f0c3ed838900a20d6c163821b164a487c93e8a090f511ed61c487db06b60cfc2df8869032d1ea67de838900a20d6c3ed82c7043652c43038197222a2d5c214800516811e7e3ed835b0142181c6fa85be8ec32d4c3aac91b0ba11d4e0bb805a87a70dd41e980908dff1dc421546b58a3208da1ddd5370775192e33283c1050e00da1ddd42d077518be077869e86bb00344f18f02861b028404f88690f764aa41ff8cfb113a14c41ae830d1a0e1dfa2bed1b3091d157e29984e289c31b1c365807a804f1d4c0134305860a0d346c143c788ee0852157c91b0e150a8e1e3832e840f138481040278eaa009a0a9c91b028e1c2c0a98907068d054e2be81532521074e737949f02e704843434153828e05cc2be82db0f7611940a981d305460a5c1578ce7040e1874188870b0ee212ec0be87050abb19e434f85bb0abd12ee006855d26361bfa1c6c6d90e0a1cd439589e30bee18ba188c4bb0ec23412103c2db0f760abc6738815092a4a54385881f103a1dc435c80cf0c6a18dc19784e5071a192c1a5820709ce009a157c33b0ade186c45287eb11c90a8e02f81d383a6051a120c1f50d69074e2be82db02e61c2c45882e30f8212542328cc90546074c19d92951f921af422241d388d62aa43e08ce719fa00342228471052e090413c85cb275a14cc0e981d70cc909063e08c630f3e14cc04c82410b9502661ad82af01310a8e16d8aa90f8213543ce8ce70622003422282a304fe04843da479d8ade23a2188c49505b622c41718cc90622239a0b9c8e10afa0b6c0b988ad084105ce2be82db115a15f416d815302e61e7423283150f7e1ea445882e3092a0de43e5844508fe0f941dd8ecb1a62048408f8735275a00342ca81770a5e067c77084e28f97207440f8cc91fa206348dc8dab1d0e11dc11547af84d648a23d4c57d05b6125445683790d7222c4275479d88ca044c18a41738f3a127c23283150032054c2be82db0f523cbc0b98e4289ab24441bc41738736125437586e902e613ec8dc41738c42332424a86e90c3e1bac0b987cb09aa1ebc6ab47cb8646239a26acca70c3e188466484d5138e22c4123925105c51efea13833a8f5311142be82db02a61ea423b8479062a119424a8cc9252a4a4435c8e8d0ae236ac10a47a9893e0c542228265075222c41e2479d91c215f416d88b11ffd1e461328fca82a7054c38546ff81de10c20a9c57d02a60a5c1b1929082a715f43ce8791092a0f9c23f81531c6e0d1c37f83ba82a712543d488fd12220d1c0a98e3c8f531e440958cc90a260de23cec44506c24a423cbc6df00111e462be82db11621e423c9c57b033d1e463c882e306f2) (ReplayFast.packedGroup 6 0x2dd4457800f16520d84452834105ea08b43d887b3023a2dcc2618b0c850f03cc41286b111d211ac45784050e6a0a1c72383c082ab08c43b540f38d6218c441986e90dd603cc7008a2716fe2dec5be884b0f4a1e1c9e49423064e0d6403084fb09a6104c1678341114901861fc80608217366408c825b0c821992079c0f310661bac37486e50db220943588a2716fe2dec3a388af001e2ca408588e7075a2d0c0aa84051d760a9c30f8341131a48321d6c74708ee0d840df81f3045622944b589d10c3e0d046a1822d141e0844624904f0759042e0078b2916f62dfc3a38a270dd61ba437286d911c6214c0df822b12d6042c5a18155080a3aec94e8363068230d4116811c8217209c8c880f51072042a202cb5b02ab05542db84050242278c0068fb70a6a1d42252cd4b094920ee79880c101ea20e609585b681e71ac407948338d622de2412c6b108dd207e36687ca8fdb2ca45138e85253a0d8c7ba82f5186a0c1c11a811c8cb3196450d46b1921e2e02348cba10f4a2e8a252c8810309105623a84730f661d1c30e8f2106de0dc420a8691216e40a425287ed0b021ac41af876a820f381400c953919462dd40838b42902348d45b8480f82fa1c0434f480593222ce23fdd02f174d0eae0e483aa8e371bec32d40698e3601a443a803680d31c6c0348ebc8e3714b4781871a8f9f2dac5238b5312020da489383f911491ed62be81848ef31f3450247338c36239c76d8b2b0755123e24789d28e3700dc83b46e197c64f1cab08b388db713bc2ad40b98c3641447bb8f7f0fb202e20ffc61b03fd1af6380800c8bff00340be869e873b30741ce449185ca12446184107820e3a242f0c71b10b112de36484b68ba31ac4739459197c62f443a385908b7f072422e4591914a2e546ba837d1efd02161b280848b072efc3d88b8c8aff164c350805a8a57124c0ef44d5841a00a2252c3710826311c2c0857f0ab5117e8198bee88472fbc64b8ba6878b36a42ff43b98f4a2f5a199c6db0dbe2eb2160c5950bc10af6184883905810a8e11f82a2808f09dc02342a384ee34c41de82bd03b20ccc2524275850a011a0d6c6e10455049623f828507720f041f38124832f007c0508ac105d504e63ff87fb10a2160a078c2bd057e1f6c02a40d98b26204204bc4470359006606c80f10ef215bc09c8e3708be0f142e8873306b614ac1518097032e1f6c1c485bf04ea23941488018812f04e471b845f01b2025c42480f10ef215bc472409781b203c43bc81391c6e117c39980970ba2108c26a85908b5b006447244d585c6244435e837888471de409c8e3701b21744399891106f203c42b7849508be0cec1718cc90a560a8c0958097078a1ed43e9842323ea379487287cf193904e62e8873301b2135406c85d10546025c39980f1120e117c095891b06761bb424a86ab1d0e04e20dac6ed1d8103c62e88733120e1744399891b01e104c60988225245225a408540f181b217441e282a30a561ccc07881b50f3e0c54488837908be0b8c6648097092a16b43da87d3084636ac8fa8e8f032a3a1c11590e503191ff62cd880a8f6b0d6c12e45ad922212541bc88491d9e218c00281ef022e0a5c3b887b503be05f436f85ac8f6b1b642d6479f86b61f1c48d860d9ec6294479385a4836b036439985d109aa036439985d102a6349c0da40f1878a1744399835b01b20b8c29582a30786065c3ed87b50712189c2df8dc1113a20e413a911512221e7c306837901e249f40028429052d03c63ed867f00f607d4078462783de189a3fbc2df1d661dc23ebceb30d2d118641c84608f5319bc02887a88d2f0b7c91587710d2e1f5a3fac44d035b1d5450388730ee206b22b4c79b04f215a23f9c66b0fa113ce13c84f28ad319ac01b847b0ad11fc61aa844905be3eea3f5c1fb0fc61dc43f3844918cd1f9e0fd84e10fce164c95580e500f51f9ea7d800d0e02067a3f1c5990d0217da3aaca071a7a202c2cc859b0b261dc400692ab0de1159e4f187988a4321cc3b0439d8fbe202a06ccff901b2174404b82a307920f143aa843306b614ac3e3839d02ca14846e8439d90d222742f18798832f065c04f879e81b33fe404b83c9166a1d54219852b05460f142e883c306b603643d187ab0f4a159c21180510f6a19fc2df8cd3113a07d4306807a81b3025c1e49239167e2cd406c85911fe60e749e440d9812e0f2491c8b3f0eaa0a8c2e8891b166204ac3f480d912222cf46d58e87032a1afe0f989f1042a1ae4693830300c620947fd8271244d036604b83c924722cfc3aa82a30ba2246c5988a1b0a5604ac4888b3d084a2a749388dab1d0e085406c87e3109248941cec39d11cd036646580d90d7e0bfc14647e39436208c0c28189087a2c9c3f0c80b23b61f7e2c9807a8fa300dc46046a182fa3b3c35047558eaa3fe23dfc8d71c3a08aa10dc21b01e11d5604b83c90eaa1efc59e4755812e0f243aa918916611dbe4728d7d0e5514ae04b85d10e6614ac1e492470a56025c1e485d10e6624440d98b3c8e971da43b7874b05fe00a2295c779092a174439989110a551f3e23b847905191af624a8cc90d7a0cea3bcc5d112361cca151c09715d20a8c17147339ff2051a295c3790367205469340e582ee30cc0d980e50b36016a0d6c779001903c633780510a56189c0b0800d01e206b4669462b800a)) (q (ReplayFast.packedGroup 6 0x1a5c2cc868080eb22bc079820700ea0f9c0668bd107822f14523839b118e2ce403f85c3163a54a47ff83d3046611348d3869d0a0e2e9c0f0802111d2406465784fb03423b6c44f876a80ff03cc103807517a20f045e2839b052601fc113821114321b82113c293178a0e6c61a821080ff03cc103807507ce03345e883c1178a01fc2838ba7094a0f9c5e88a4714321de45b58b9511d202e646b80b9054d01fe1498b3917a20e6c079875f234e046415c8bdb16d628341c887450e6a197c332866f0a1a3a146d58b95035608b46ba4075915e0f0457f8bd1178a291c10388c716720f5403a85c3163a54a47ff823300fe2f8c2c688190342228c1ea872104a901fe7ab807e80eb0f045e28bd1040e0e6c079829307ca033403a8be30e8e22941088235278d08465f18bd105722ad45ed845f044e4deca688dab064e072426982110c5108d603a8be315fe2ce41ea83c1178a081c99282f480eb03cc10383e5019a2ce45e88075174e08d4252cbdb0e8a523211ac20701e60f9457f8bd10ef238b45ca407587822f1457f8b3907aa2f44523820701e61d7c5ed807516d634fc5788e8504690d661ac83c5996a1ef21acd1df1d660f14189408782320d643138a0d010d0d663378bfc80ff03cc23f8a112572454c172807f06b1114e1ea8afc86b305f40bb800d183a01ec40585f3103d01d6079844d05aa01d2103c8af040d04c61b4874515e222948c8861f0261081e1e08207003212945a98b6b06d22f1476086eb057a0d621ced38b1d81081e4578bd1073a2f8c3a383c1178a2d4c103801916720d848d88ba71d0e0d6417a84c30b86448c58e42f597a2291c2d08b9504aa0bd44408d4b09ea1aec229439d878201d43f483c1020e2f1203ac0f3089a01d21bec73508c10b5630e86a70659081e457820717a22d4c58e8b39095e2bfa155c26109f5095e5a5864f15ed081e4578207078219645e282570dd61ba400c8bd116a62f8c59c8aff0e8e0d8406f88a50d46283c16a42578cb200645e88b5317c62ce457f836111d6037c68a91731b1a45b447282ff10a20aaa103c3c11e560f041be8e05040e095c5e2839d0db21bac25a8359803219645e88b5316722f6c3518358896b403c7d78035016a48c4259c59b0cf10e761be94ee84af095c36f94ee84af187412b437d8fd20f04079844d06fa01d62c288d52926118439a8e9b1e7e01d479d839c88c30dfc2ff437d8c3a041c12bc019177e2d2c57b8b3118820d848928d8c840f22bc1e0854704ae2ce432c8bc506723cac103837d08c1081e1e08b390cb22f1419c84b30d9a118436c85b70cb602d4103867889672ce432c8bc508c21b6434f80b50b6d11865ca8bd115fe16448b6850484af22bc1e082571e550a1ea898a9484af0f0402a854704ae006414386a508c201945e28c21057a2d4a230c3c10a8e015412b833929de0df636c865b0cbe24ac05a8678850f0f042a3805504ae196400c828700ca2f1474282bd169a2c945758b4501be3dfc7ba8504857b18fc7608c1508e21b6441d4287867233440cf869f125651f212bc0f311aa1fd412b84b3096a1dc42308eb284af0c24079844d1c764ae48a9825725ca130415e407581e6113403a81770ea60a1c2cc837c8b0b03cc36786cd183a01ec16f87d68a8f2ce457f861d1eae1e14a7e44e986361da2252cb530d2653b224ec14b09bd104ea85809086572e9c37687fb192e40ec7bb832b0bba07142f0405987ca09fc9878e27090e016465a8f2d06fd10167608ce30db242740cf43ed8b862f447628be28783244c07943b58b721672079c0f317010eb653e84e9114906b636e81ac86fb3a6c08740f391f203ca183c72106d903ce0798b86820f1a9c01f40f381e61ac408387e916f20ed401fc6df0c3a30841f6803f0c6a1a2401090c7099a1612083c8ad020d08ee0f68aa90475041e38580f3104a1ac4083837d144e2e1c5bc8b7b16b60eb45be8e8515e222bc0078b2906c60d6211ac7450f4a060417a8359044a0c1c04282350a8d0eb64fb88af1ffd0df641586a106fa1b342bf437d9caa4a9c215842f09260b7c006807b0b321b3c3a94287903e1a7c367807a820f2e1c35888af001e196408382871a9238145bc8b7b16862ca45ad8b7d0e8a0ea478b8e851b560fe2143c1070d6222bc007865901e620945bc8b7b16862ca45be8361050e11dc23c83598e8a1e946d582f5114a0b561a0822a859f1b64375869f209e36ea143c82b11ce23a442486d90ffa34f431786cf0fc1041e35888af001e03cc3f48781050e3524a9c8ed3020e1b6431f8b7916862d6c375883a850f03cc412882b10be202c2c987fd0d42281c69e87e1254e10ac65286cf0c5d097e12f82291ae900fe35b803e81e722b438580f3170d095625288810e8e0bd412a410b82160cf439a4255866222941b384bd0c720df49c041558c42187c0c2835f138a0cc462a825e823b1d1c40d815481e7047407986b100422de45bf8b7b076a0b5433d872b1842095208ec0f3023a411a096cbc31c862f0208ec11d07362dec5bf87470d622de451380f311d22394010884910a202c45ba8287115e003c7ff87ed04fe1ec496b8b728163008430d8edb1f5240ec4528f0d045613ec1b8836f017212740588255025a1cc208ecb7b01e62d0c5bf87470d622de451388e500423a1c42881ff0456) (ReplayFast.packedGroup 6 0x25e40f4856316960d840ca8f2f068615a6198826b194d158e20391a71cc2158c620944a8a3b0d8c51b818b16622f041d08829032e2d2c1b08195111a10d4357861d096a431c7c0840c886b18fc1d2850308d6107c432873506fa10d4027441f874a5434406880b0fc21ff41728599089616420cbc8290fe211fc422810d08023acc0cb92aa86c718fc1ad83a10fa61d641b1873120ca1b746d5841f0e421d347218e4523721bac23584ff0e320d848998061114a07cc6ab8ca70c3e272c3d5851c89ff211408684012556165429784ff09c5107e3f48829020e0e9420f86d9009e1a7c21ac6790b764aaa20fc8e50ede2124352858110190d8e31f840706b616e469386b9191e205461088cf1efa1dbc21983030db2013c0868327166e2c9459a874d2372098c0ca806108c607cc6ab8ca70332272c3d5888f0c790c9e69386b9119e0c0c7be8c21191e3f44190885903721d3442591b906473cbc09e884709f6187c4e683231a8506e664786b901522d442d99227032a18f406f8270821b11fc8d38568809f0e9433c85990dfd001e0278007011604340d0d06502db1c44596410d86c6001436e90130ff61e0c81d408b8ad61c445af404f9662062c0028b62800f0e843ac804f000e286c8328b35164e2cdc35c8d270012217440e86e91ff60a3c8dc40078526022c00286dd0e421f5c3a68dab1d0a2bc48dc8c1502f2023c0df82250ece1eac4c2896b127e001c806408b8ef215ac5118b6716d230843a6813d0b4e1ba442388cf23720eac4e2821506421eac19393cd1149013e1ad83a10fa61d643f48829009e286c8328b35164e1ae469385b918423fec4678dab15e210cc21d808f037e02a44c989730b66489c045863503c2228c3108d9502da11ac65a841f05923aca027c3a110521fa41ad87d30eb201941b180050dba041c6d58e8515e2023c0df8225130a25cc4b5893f021a0f94003825d10c63b3c65a8022800f0a4c2a0804f000d043638c87671e6230544ef80d2800f0d8c31f8293073606e48088d150342363421a810d000e08e2423ce8f04c6211a09ece8f0279219e5e08bc30ef62c52430c7211bc60eaa42cce8f17b22d3c09ed07104c604f2084c6df0d560422428c6dd0ff6390c390408b964a2cd48328b271c0a51642388ae51e621fa4804808a909b20a412e4847a0e206121d5d1b91c860eac6ab42d385a6202a1e3c4171d46085209ec1851d0e04f447288e70dd20f1a422ce61090e50b2420ce990e390e361ad87c70ba901d603a838c84f701d413d416b80ea05aa018c075006106de03a81b689af01d426b465580ea1952041c07501050a0e03a8282856301d4158483b80ea303a386c0750e1920e603a8b98906701d4a2e482b80ea3ad2413c0751b2d209603a8ce8903f01d4a8b47a780ea1e9a016c0750059206603a895e8eeb01d43ba47ff80ea400a3fdc07527391fd603a95488fdb01d49e947d780ea4f7a3bcc0752a411da603a93f48ecf01d4a4a475380ea43ba1f5c07507d501ae03a806a8ea301d487a474180ea2a22398c075149d1b8e03a86e28e4301d45f3442180ea108238cc07516ad0de603a83788dc301d45f646dd80ea2f7a36bc07517e91b3e03a86d68d9b01d442246b780ea211a358c07517a91a8603a88408b17208c3b3426d9d1209b42c546978db219e2344c06722761ca48504681874a10ac26d87710cdf1cd4327c5990cf1190639a8678811709ac045417980ea2f7c0c08225130e07cc4e88be727be39140bc8d568c630d14037c43d00dd0d166c587a50e8a060454e83ef051e00ca155c2ab192d091e45183711db60d140f9822b1cfa27445168246893301d43e6803509321c62314cb5f14322d1a204c471081223a2313c6ed1b61183629089b48bff068c3a945f390be0cd640687c50c22227419a92188b9714cc2e592ee8bbb166c40945b98dbe16e22eac8150c1a02aa2dcce310d5620543b7459d8c461bb48178c991db600842f045918de200322c6c91b17a104260848c828b0b11c489387dc8b030b941be43ad8c3a0eb2213c075084d15a63a0930c8ac72bdc8d38b6283ff01d45e48bf51d0e293c9ce81ff17550dde35c83771bd1157e03a8b6f14322d5a2adc8d70161151e35286af0df641a40fe45079562355c8dc8327068914161a281aa89cf1abc0e7c1cf0a250e960bb8e990d4108de36084f11bb903e61ea8fd1242234b4a7e88a509ce0d941b38085046e064c21f83a51199017630d921128f6145c7e883d529fa03e4273823700ba0614258811083fb1bec33386110e861a7c48d81fc89ab1db493f830109a913b642f87c7203a15a2269cedb0e1d13065ba861b2426235c76d818d04561a8c5a144b58cb2144a257c6fb0cbd129648d8010893b067c2cd862e88bf166c2af44538df641da1d0c075074111362ea87fe882b01d45c243c186b61f1c687439d8dda105464b4235846a2f5a185c6e910a2239205dc6df11ca21440108c830d4e18747998563216e1a24610856d017616042ad42f58dca47b481d42a7873a2d32079c56f1b0101d6079891100e909562298b36846b2efc5a684ed16c908ce1f28c3500aa3432116c667093901d60a380f311fa01d2113c3f303ea03ac0b0407580ea2fba108c4b50f9a14b4382830a80eb22b403a420789e218f20d0c3d5214903363528c4c80ff))) (q (q (ReplayFast.packedGroup 6 0x94c5b44007884201ac0138495000e0e840828fff052e048c0424105804e01ac24a834706f20e8400387bb06b6021441482ca810b0de40a98e3080d7009c385802706f212541d0800700d63ffc14b8123070d01ae1bc8495074202141c3403f8e222dd2013c421004e01ac01f409d8d46223420b90bb042901d62b886b3030901ae51b818b019e2cc201fc027179628dc0c58b310742001c3dd80051fa22d8c01f8123013a2f0c5cf8d7920e23b6c38783190d4600845a586d908fe01ac4f18125001a0ffc0cb93ac80d705f42a4801f0ab900fe0c5800516c63f4451b87bb010a28645e1808d169641c45cf8d790d46134a013c0070742009c39886d720ca01ac36f8f330d4e037c01f90110176101c02f88e905f61d9a035c02720ca1b5c39883a1000e1eec03a8fff0ad6048c04e872120261fec419806b11ae32740108edb044a13ec1b0856d020a1b2412140758dae1cc43dd80850e4201d42af856b0d460d840469013106601ac36487bf0ada1942046caa90e6a046a03ace8500ea0bd48094075857a276c38c4027800e1e04013802514a60b4459f40278742001c03a808d02461eec04e813d10562cfc5f48d6d0c6e233c465881d06f60c0c01388a4827b05b40bd83a1037219640f48c21027905ee3888ba4827b04f40bd85a683d34fcc09e93aa83731eec23f86b9119e10cc986842902fa4c6c4f18125001a0ffc0cbc53101dd027667383110ee212ec04e87050235048e3dd885f03da20a43aa880b14ea52743bf8c010769023603a8fff00c9009635586df084a23940108c211efa00942f085a7001101d61d080070f7602344158b3f05fa34d446788cb1fa210fc1908be916e2205440e8a1915522d6409180751eae12d2091ca531ada2eb4373856d096d01d603a811a811b0e841ad87bb0b72021404684071432196435c8d270e222054554876f0db2046c5d28629027a2cb208dcce70ee200340be86790d3e046c2dd86ce811b02345938ffb13b6048a046cc6913b60232042c35b0f76217c41485a5010a1d5411d877f0aae34ea091c659011a2c9c5928b371d0a305442e82630ddd02360028b41027a2da2042c7bb10be2132003c3a1000e3ffc04283470e1612541bc8387052e20a424a83790d720c540898123011a0cec3ce83231ac1048e30e86df11ca2124169408d874a023422592ab0fc2164c4328640811b02340cb41138736110430e8122811b013c1a98734810b02345c3808d16f2001c0468fff082a02145ad408d800e0e843ac808d17c21b5c5e58a5310562cfc59194250f5a3f4446588cf060610cc19081e917d2098c79792650ae20634198829f13324d32046c0071ffe0e840468bc11662062c51b8b63162a1eb47e888671052033c2208b4b24ea065444685b5131610d410a818524262e7a067c6af0c3a34b4289408d800e3ffc1d0808d0fda419436e901f1b561eb443087ad1b561cc43f4882906c6041c38c83a506c20994a31888d2266275c2358215045607cc0df841f132e272c4b5884920e60e9c83088e50f1a110c1a0854529fa0b3a046c0071ffe0e843ac86b91a4e323c4678433011a033c59a8b0700121dec36c86df009e2cda067c6b9119e10cc1818711191e1d6474781e902262e8c5ec8b1910b2469c2b88afb01be182c06741138d72233c1908e8f06063df4610875904a20c9c08981b884a33a3c35c88cf08660c0c7be8711191e0e6c8498a75052218d431e8251234e42c43bd8ba4852320543ac84e50b661dfc05487a30755094606f82510ef62b9a046c6b9119e349c1818f7d1842323c7ff8b0b225e2c9c3d6877b1d1e02a42d992270c6a18f444f80df070a28a41384007800e0d1c385849506f20b8c1d0808d05220e1e0a98d2685230d6c24a83790fa620a4086844506c20b2c148856f0f3a2394191c46b1092107a168cf570a250b2e36f82b18d721dba148c829032e10cc95583870afe088c2e2877e832f0e940278c330e061cd4148877110ca20c2086c82906b612541bc86b90fa6065c2b7876e811b12541bc86b909d5001e1d08759000e2f8436b8bcb14a620ac59f8fbf1f022dc45c38fd10562233c1818433064207a45f4874d0ae20b447978959139a0cc41d6861f1ada04345ac826b0752275c0e2847d011a213c16541e98fd202a42d785b30e5618d436c861d009d001e0038420810b0e843ac8d2716521ae4467843306063df46108c8f080e3f441908b7d0e222dd40428b7f28461d344258e45064502163f4810701520e942d785b318661cac31e86d901a2037c33c8aef0b361fba003c3a1000e101c0f48cd707462f04598818b173e35e47e8921311ae13142b18b4b08820d3c5e1874d20e23cbc399819323e60212220c8290881158e76d8fd1032a2cac258870e898b1abc6978512888311fc1d2841f08622124404869711c90e8e0f48007080e0d6c1d087d30eb211041d188510e2216e41938b2c8747335c3f48829020e158c36e90130ff601ac38c8c9d00420e8c26245638d72233c3b784330a3b1b640274441800e07a466b840707420e6c23f836310a21ae46938711119e3df41818b2d17462e9421984410756098c6ca80670f5607843ab436388fe1fa44148107083e0e94424943f11ca164c34b41e9800e0d8c28e8bc3069e28dc0c58b31178204b447381c91fa20c7483881a9030a) (ReplayFast.packedGroup 6 0x9c00c930b01220b8c1e8832f07860e843dd805f052e1a34964850110d2375c29883fe80bf00c4003802700324c2c171805f068d00c6013800700324c2c1e99239000e009c00c930b07a6104c1e18fff164e1a3495292c910d20a146eb853107fe0e82013c027120a001c018800f801e1c2a018c907004f00c4385891b004d00c604280278062009c1bc82e3092a0cec086832f01be4eca086c4210062009c2b7833b062a04346c0834a821b0e8401880270ade125418a834705c60de40038019021a3ffc14b85ad0d72044a086c5410eb204ac1a3837907360a4c1c483db04b6269c4d287b91aae1194086862a804f00c40138b3f03422cc2013c031000e003c1ea83a1004e2bcc57b8b0515f6001c0cb924504a9065e372800707aa40441e987d306b620a41584027800e00c40078019032e07a40e483d50736009c23f823b04261fec80986dd201a20cc68c423b973e0a545e08b8d17860d3c6cd421384260e545d142138d7208bc6218cd7119e0b241c08d730c6e18f45d28b892016227c30f84f1108e20046d58e9e83d30e844148197000e006400783d30fa60d6c0f4825c832f001c00c8031001e0e840cb821303931b5c5f08bcb1ada07245f44213800e0064018800f0742065c428800707a6006433a800f071209dc1d0867f0062065c17580510fa6084c23f822f08524eb4955817d127a03ba109c031042600145b34213800e00145b18b69278207261bb8f2e832f065c36b823b0dae00145b8419790520f4c3e9835b1b8201441c4867f032e062c36e81c9080e084c353811283931fa413b8995020e07220cbc1970477084c117ccd7019d084e23f8829083e07a675f8ece839303648eb807b0b36375c1204197800a022c5b14027804e02763fd90130dba0274806418796be544c5ae809d8e5219a2018c031055e00c4042c4a5000d00c601882e307420274197818701be02120c3c00700320b8c19783d1093e1c2c24a837903923efc2b9409d874200c4171800700320274210849506f2469c7f78296813b0f0c3858347234e027414b818700bd027608c91a704060a5a018c007001e0e840cb84130fa60d6c018809d167e41942dc8b30813b00c4003800f032e104c1ad83a10fa60f545828af70b724042018c007078600641d081970826003c1ad81e90fa600c402a833906a21cd432d865f02425042018c0070032003c20981c907860d6c0f481b90062048408f809d0b2a121c00641e984ee33c2018c0310e6a19920e4c47f09fd06e62928529196a10020cbc3a1000e003c00c83c30232469c0188197167e4194598921d0fa60d6c2dc8186832f001c00c800f234e0464018812b07420f0c1e98187032e062c51b8512832f065c36b86dd1c7a212c0834197800e00641cd800502122dc20c3c45706b61f4c08c87350cca3cdc65a85f10a5e178c44e883d02ea17ea097cffb1d0a1cea018c00f0032283410183d3164d001e0038905025e105401880072472049671b861d024900c60978007003a00c40c38414825f241c00341258d5e34b425a409d8a4a3a7203ac09d00e9008e2498022810b460c1bc4007810a001c5948415144e033a082c22f071d00b646588cf087a2bc405e4007874204943dd8007020a065c0e481b90e0205f40f4880f0cf21a94365909d025e00b4467883d0efe10cc12941e982fa1c0404f83a11236184440786c70d96138441e867903d2014c2f9824d0b3d07a63dd8357049616946ff877e837307243dd89e3037207a436584e1107a084c128800c83d306e44f181e9047507b613e932683d3065c3dd86fd03d106e64f1891b0f7618440dc84e10c8e0d341ab94810b9e148a0dcc61103da014c12681b883db059494386fd058209e431741c99236065c3dd81c90e0205f40f6880f0cf21b2c84e812f107a1dfc3ba82539ec601f20f6c1f102fa1c0404f87bb0c2219cc27e81f70e8620f436384e121e2124c0f685a50b3e19e20e4c7bb13c60724109800d04761b2c270883d04a30d3439f889c8477278c3dd800d032e07a42ff87bb107a500c39b42139236065c3dd86090dfa07a436584e1107a191c18681ed861e0c120f4c1a3033d0726308867309fa06e62e781b8832f1eec37d8ce7032e0c440dc817d101e1574365885f10521f820dcc7bb0a4612ea0cbc7bb19ce1bec2298aa9001a05f440786790d961384097883d282905ee44686a30a05049609280850e1505b61b08790827b232c3fc86a50f2504960039417024a02145944125820a101c0428125027a2df420a8a2716ea2dfc909874d10963f0c8d8836506ce3f448388733030a1ad4653413d810a2df40428415024a0214082840702da04f41cd8b7316fe1eac35683aa82db001c0428125027a0e6c2a38b7f119e08b418e91b91c86289c18c81c906d504f68238fd1144e2d0c5bf942306c21a8c18e90711e5e0d0c2b48184824b001c1d08105010a049409e841480bb084c02e413d9fa2335c41487e328be003438083a5027a1a7c0a984e105e6130209ec7e3001a1c0409e41539caa003438081f1022a14aa09ecb7515de34bc3528460824b20a41d286fb0d3e1b2c27087e105be21246e7843082471bec2f3819f1256166c33281211c46047a08dc7ad0f562c3a082c08516521a1420a40859236001a035d2ab00f60b5c1f44027800a2d9c5ae8b5f1cba)) (q (ReplayFast.packedGroup 6 0xda42388ae5018229f43ca40df92362f6a06dcd8b025e2c54a5b8b4a81a71cc436e856b0dae1ac40c587190ece1e943a28369032a320c4738ca323723a145728f31011e06fc0608795132625cc26780d321561db2066c63117821b7c01e40bda2662ae2056d35711ce096c23585ec812301145eb8bbf00eb1aac3cb401180222dc2036cd8b025d01161ba8000800f38dc37140018002001c5c04033902a38c2000c001000e051a00cc4491d2d003e37d84e10f961cb2000c0011212003a000c091000e000459c40058dfa18143624001800a006400083d313b60e82013c475006500160038bef000e2ce40368027000a01140038ad1174e2bfc21186230dda09843138c99063d01b60138005008a01b4003942b00020e843ac800f0e4a2e9c57f8b1d278e01d46968c9301be484c45e8b530d4a11fc05684d3031a019c010897713861b648b3813501ea128c05e84f9099218ba056c43f020901160038b39000e2fbc0228005004e001c5d391190dda02b41f3903f197901160038b39000e2fbc0228027000e02b65a9807586c2001c5d38a47278e3a045958e1d096244cc3874045800e00145688001001e0114032406d800e54a2022c3e703f632f4346869d254a4aac14286c70582375a002c005000e2ce2002c00717de0114013800107421f040038a47174e2bfc0028b6b14322d4c1b080ff111a34a435180db021a275c12d8e5f11ca1bd43834045800e2ce40038bef004e00043c08007148e2e9c0028b6b14322d4c022859d20e201d2022c00700020e840028b6b14322d4c3518ba7148e003c0728be320e24f1c018cc4b09a5009e0038027003200c41e98b388063000402283a0804f009c0038b3916a62fbc036803123522bfa03ac0ad00e900c6003802716a62fbc018806d800e2ce41b08a4700020e843ac863f001e1c9422986fb000a2e545b580cd15fe20140bd80df1fa210cc21f846b08ee11e46248109035206344bc822b017a459c6568b1d026a1f0407080f510921994472850d0bae03e403641098d82081a07cc849148e1c940c981a9130625e411c9167041e082c09d88010a9a2f8c31e82b50d4a203a036c2230eb2153c27284cf09e21dfc0368815041e232c31680f881c31f042688dc5280e40b437892ee819b19ac38d84af0a6614d408b88370fa21dc417095630852088c56c40bd81be1152013c00107420114003800f167244648d38aff2352469c57f847f008a2c742298027172a037c96e80f50c96128ca5085ca801f001c37080bd001e04942f440bd8002003c4d785e9045e38da042c711168d000600380010dc101fe33381b90e3501ae37d9082804f009c27086c718c201fa02ec2df09c1009e37d869f02ee0df43e585e700d50006042800717b62ce40008b1d004e101c02e8aff017a2e9c0b6890917de1dec7e18be3019a0aac42b902e819b001c5d38bdb010a2d4c4848bef1f8611fc59c93c71a5e481c35280cd019f203c2f3800c819b101c18c8e7b09f6370a05ec00700ba2bfc5ed8b3900020f4c0138407163a1eb452380850e4a037c067850f1c6e1bec5f7877b17c603345ca80bd16a60d841329173032a275c4c5822b01ee0d0420640bd88fe02f2066c0df0a1e3f4410b823722ce25d44bb8331031a12c407c40bd99563a9411e822d0a1a149473d82e5023e212477483e90f0e088c21990ec80bb001c5ed8b3900020f4c013840707422c74523808503f601745d393c7019e38dc5f7877b0ac62f8c5a9869d0896112485787e30fcd0176095800717b62ce400083d3163a1eb40138a47010a18fc33591a716a60d8413285b528c63a0c4eb80f5038a033c71b86fb17de198c0ca898b0a1a06fc115878b12d6063444f904f0d8218da000c00716722f6c042800100320f241ea8aff07420e0caae8b95000a2dac48491a717de2e9c7e1921b075603945f140018526001c5238b3917b6021439283a10eb200145b580bd15fe037c0678fd11c6e2fbc00080cd174e4f1c6978fc32426324c35280e102121eac28b805c821313e421b89c3027625f48b340e189921464824864d0db203d4317827713f900060038b39148e033c71b8bef1fa22bfc1d0875916a60d840ca888d021a00043d582370226147a000cc49111a06541b08fd101be042466588550bb6000444f86210c3e1e3c13580e1047100067e880df1a5a18e445286c100020512089c8550302392444f874f142a01b2084c1bf044a25e449f875d240103361f2847f050221142ca82c10a5e033427140bd800e02140898007167200145b583a1148e2f6c04280cf03362d4c1b080e517c63cbc9e3800717b602141d08b39000a2dac52380cf01ca2f8c3a68ab503362d4c0ca8fd10df60424aae80bd027903961fb81fb0fd620d485784e108960392084c3f703f604220cdc12b000e2ce40028b6b07420a4c5ed80850e4a469c1c18ba7278e55745ca8fc326f21ca4326845b01ea215c63e89fc832f1bdc23a88e8822724245f741098faa086c3d4406d8336064c4c2806c810b042483280852022062c0078f571c6d01b611c806d0485043621f88cd060215d2084c00f0bd238dc0038a47019d02160428091800e1b82042c00f000e291c71b805f8256144a018c12b0969009e0028b6a802304245b1400f884e001e007870b000e0044007c91b000e003c4838031000e) (ReplayFast.packedGroup 6 0x144a08dc027003a044c4828027009a38da089c907004d04460228b65021b103c23141058292024a013c0011162009a070c00103f60fcc335815e81a7046c5c887b7163101d60228074805b22c40004027805a10540168b87005a2dec0168b7d005a009c3a287a5198e103c5ad8b75019b065c29d873a805b00b435886dd0e8a009c80986d70ad61cc44198031914a1f643d287451d4e0dc476d8eb115e2141c36d8246805b009c016803117ae2d942c682a6806300b4013803117c22eb45b88d4116b100c6016802700620334018802d004e1d143d28cc7081e49c431880d2806300b4013803116ce2d3c5d18e1d06d211c48d887470fb900c601680270e8a1e94663840f24e20604018872501a602cc06fc1970a760fba069cb5f16824f0470e8c4b0e1d00c63d292710e8a103c663802701c204bc01840cd96ce2d3c0da8ba2816701c45a3403da73600f2016c027005a2f5c5d087110b1a2efa016c027005a2f845d1871101be2f02016c045005a009c3a287a5198e103c0668bad1ada1f6445289530a760dc40c284bd18ca02cc4e6857d1a8e01fc51e40cd8f4a1d142078cc7005a009c93880cd174e4f1c29d84d2819b1e943a2840f24e204bc48d8031973e35e401840ad88d632d447486d906fd00b61cd802716d62d9c5af8b710e8a1e9454e840f24e23a9c48d8b5f14462d8ca898c9d1bca1a2427d4027819a02b45bd80cd015a2e1c06680ad16fa00b406680ad16b618fc3d28cc71b16009c097807116850336016863f0dba15ac36b86b101a61c643a2872506d2229430e8070815b00b431f80ad0e4a03345e68bd716ca28ec5a6802700e311c41b480711d8103360568269015a1c94016863f019a28fc5b381051b16042603f8512820b2d9c5a7847106d200f4038d133194601c2066c0ad005a1d143d28181019a246c76487ce819b1a5405640bd808a0a2c8c340ad808a00b40568bcd17ae2efc5b28a3b169a43a49c18af11d0e36ac1b48ae51e62212c46786bf07f20ada056c02d015a2f845e58a5316e22d643a287a5238a3fec8fa8369081e019c0c2826d114a27ec0dd8330815b00b40568b6717822d3c6c586b91ff63a1c8fa8f7d06d202f2056c02d0c7e1d143d2813324e2103c0c080e1019a04bc5a58abb06d201c6893845c805b01c401680ad0829038e035810903fa1b2c74c40ad92361b82038c07116f601c45c3807116fa01c401687a5153a331c07180ad01562e0431887a5153a02b440a8745081e18fc082810902461a944678b0d16e610f40aa8c368213199c0a5871b095e3b3c2948525296a047a082c0010e8a0f7c0828b73024613d46ba86a50c7a088c4ff88ce820b199c3ed861102964b3c26f40e396b601c6016858d005a01c406f407f8c3a1abc8c187d901aa1c4a038c02d04d21e946638745005a1c9454e807f0d2a18c4035891b163a2bfc0718b95009213d47a8918f00e208a424740e38002199c0a58e3f0e3501fe00087a5153a331c3a283dd005a1a0c34a863100fe015405688150156246c1848b951aea088c16382c306aa26542ec40ad8f4a1d1420788cd24fe10f42778185129e15f2016c02d0ad6105436e86d70d62062c5788dab1d0a08944e4822b07221d14398863f015a21243eb86e10182407c072825f102a3a641a08a7103123c340c640c180020f7436e86b10f4a042c3a2863f090e0d6c39a80c10212196c40a83390ed649fc69287db0446223c6f582be81830a4c35886dd0e8a0e6c28681b90f1606ac80682090f4d00b6016929b198e038c5be8b7b170e03049bb40e3808a0004016929b198e038c5eb8bbf16ca4e0c69380090196205436f8bd101ca3b3c431817281c70114016929b198e18fc0828be117962dc45918283155a1d144a98ffb035205544b187d9114a18dc31a8371060e038a082c02d2536331c0708d8b020a2f0469386b91ff63df48fa91c5020e2054055828f1b860392082cd8b153a1d14056812f0c6221241a78bc501ca205474c927f129e062427787b481cb00041ee87fd0bd6202c4068599043e32d42f6402d805a2df45bd87a526ee2dec5be8cc7170e03064118b5b025e2de2016c001090e00b415c858706b606e405380c12856161c15c87a301ca2efc9c180911a4e032c39a88150cca048408240e58f4a2d9c5e08d8b1a4e1ae47fd8e851efa47d40c681850ec61d943ad822b091a18d447388a306620c941948218805b121c663802d17c2109c5e58b7117ae0a0c1ad8ffb238a1d1446580cb081e20542c589f501ca042430e8f330a261f6418386348213000408587350cb6199419c81210fb60416767954f001903963a2850d03721e1c0888b9b0ba6216a016ccc701c200b45e28bdb1a4e3fec7428dab15e208ac2c58bd0805b00040708cc707be03945e68bbf27062bc46938ffb1d0a36ac01688cf01962054083822b086610ec0c685b3049e18f40f080d119b60e6465a859923ad039600080e1198e0f7c6c580e51782349c35c91f51ff6471440a80ab020e3df414788e710921ff41408761196903960008d8b06b6121c0568631025e21241a7810b0e6a039432d866506720484006860701f316642fa40e580021d141ef850d03721e2c02a8b8d04b65002070c04516ce2d8c3bc8b6524e2349c6d588cf1bde018c610821481830ee45f04027804e18c48638b4d21d2)))) (q (q (q (ReplayFast.packedGroup 6 0x58c0138129000a217c405880d213a057c013885f0ffa058c002880b213a164c4068521009205446b8835d02aa0104380869f1f421a940688b7b1baa2dca0b1c04902c638dc01387e90f0201945a1813d170d058e0248129000a03140a8806b02c6205474c818916e62dec5778b0d0c1e05ac6924163804e0124094800502a2019437d885f0a42202c40687fd0b26055434f86a509c22dec46788cb05ba208421e8b73161a02dc7c88c370c3e0d7a0aac7fd02aa01eca6a82dd0e1200320aac7fd02e252d40ba41519c6e1082049c0010a863664142809301ce5142094c049004e217c71b800513ee1f1c17e84a10252108476986d90c2904ce42f87c70c2904a63e3885f0f3240b45548dc525de1cd491887090cbe077c7d0869f02a21cf41024049800238dc3f48005004e04cc0aa805702fe20544168e99105e4b040cd8129031200140628cd7119a06845b88bd717362c8c5828bad16b210ec3078d25009244040de81628343246c0138781010a04f4143412980020fcc0fa80eb02ae0f8c13381d90251066e000882d258220bc74c881500ae38dc1ee891b0972298446582270d4a09d413380ad034e0f8a0bfc133000a009c0aa885f10162034097909d02bf1b543d041558266001401389f705fa1e7c40a88cb0d4a001471b802712360214202877882670014013813302aa20540af88ca82d7441c7bd87490c85057e0138e370fd21e0448d8065050604f44134155804e0084062885f1c6e1fa43c0880b101a1ff42c991df0daa1e842868065026a01cc09e814b97362c8c29b9023160904f61b48584826b000496083f30732039c075856480e72d145848b4d00e62baa099c0011c6e0f7409788151196246c3528283015a224467383ba825f00041ee80890a420f12010c85f0f8e2aa46e28f63205a1cd497792310e123e8433c816b108100160028021170103ee261821080d30c5c0004005805a00040138021000a01a400a8e3701f6242409940fb9c6e14b407d80b31c6e21c452c91e70daa210a07dce370f9a4cec059c0ab23cd01a60228e3702fe479a002c00520c600140108069000222c43504069800222c4000802100d20054059812f0e4a057a059c02708a60552034c0010042001432a8027102a0f7434588cb0d4a23342198069029609d418983992396126c06485990d0d01a600083dd06b20f141cc8599093500160008069027a00040348005033622c40108bd101f604bc392813501662eb45f48b590e8e204207dc02708a603ea0cdc0011162009c0108069029602ac06593f7033a1a2c032843b03272f449e38be307da3c840b6c7d906e212f20a5c453084d01a601080270f021fa4034816d02960084013852d17de009c5b58ce316a505b60028027004201a40aa872508a6057e09a8bef016702cc57f953316a505560108426826b00845b5412fa8562dac09a812e80d3009c002808900421fa40138781084e01a40a5c32b17dd022600083dd0a4232d434391692a6e0eec0098285001a01040ed84b2800b0004013801707e60f14044802d0156479c0008017004e0fcc1e280210156232c3528005084d044e38190688113009c0958f9d09ce1482010c113120a052c0448815119600845bf802d02e6057a010c14b004e00840aa8b431a921f1489081f919e50086044881523ce000408986110296055401380891cd219cc010881523ce3a640fb86d928cd022600080270112052c08985f302da22c40b9c83b190d05b6000814b004e022408985f308a6008645880ab16fe00844654089829605b440a808916fe05cc465417b8002184433988b107ea0144a6385790b8e1b32044c00102da052c0aa8d490226009c3c087e922420bf474c8a492a722d0c6798329011210b20b6c001029622c40b680ab16fe321c0b9c83b02bf052c013811308a600820acc0010c221f1433983f500a20efc8f586530a4e057c073815882db044c30880270f8a16941ab885f101a2654861415f93c64b340064155800222c40a58027022610740aa80ab190e20ec5bf8021970e23340ce8cd716b610ec5ba81970c361c3c01088530599055606b885f02aa20ec4658815066905563e290c3050a0a6c7b185270082035c38087090be61a7c7d081af1d31035e000827f07be035a0a5c91b022505261188462822700040898e37003a04f68f388b10155044e2108001004e1f140a48015285604f4089812f116204d2042c08516b104d609a814b17962f5c5ac882b1ada45820a5d533010b02145a5413d8002009c0a48015224222c407dc027019602ac141877927e63cc409e80fb0579052601680538002051414e813b08d21f1406580ab0d4a479c7e480530ca61a1c009853f0d3d051600087c507ba14047b185cf0536149c0208686827700043e283dd0a0214b4992813a827b349c57b413b8002339c0e94135975a2e7c5d08b470b56362c74291f51ff611c4899818d043904be5828af715d63374579411396e22bb4a898b4116be23946bf8e1f1092143439c8644804f044c5c0812f1212009a097c1130dc20004458812e82671a4c5d38b531b622bfa097c113004e38dc092cb6b0572331c5ed91e701561fa45e286ab1ff631b4181861d230618d42d981850326273434d83ad06de136420884cd23a1046e52385128227046c0898414823700b408d412398be) (ReplayFast.packedGroup 6 0x4865a583cf15ed03f67fd8e8502260f3c5a78a1f01fa2d32089ce851ff62bec5098af901fb36ac3f240f7800201144588293002a019431f812b002e161c66380f717822efc3c28bcb171a2d2c55d874503022a7429d813109aa154423881c704d60ec207bc001116202bc0008065002a04ac45880170b0e3fec07b80f9808a331c5f08bd705062d6429b8745081e464431e895304dd03de00088b1002a005c2c38cc70256019407286d90dd203dc07c884921d2123447340f98002007c03f80330a72164c32d86652582050c68e40f781e219e40cf87ff034a3a6492b40f18b3624ac0b740338cf200cc0cf40e58a363b04413407f8e06017e2cc867906fe00ce0d28ee2804f1ba42464015800201940028027006622c494d8cc700be4a6c6638091017e005403a83d7164500ce000802700ca00141e18033017e22c403f40c98e0638ca03fc00100fe1c0c05788630b3203941bf8679034a3a6205fcb1507ae2bda03fccb501aa45a419b8ee5067e17ac2ee80ae80670004013833d1b32046465480fd02261cd412d821f01a61994286892b0be2204c458807e804f000403280051162009c2c38cc700660244037808700ea19ec5cd408797820d145e54033800222c40028065004e161c24380d506b60f0c39a80330672196c32f852f0502047c1db823f01e100ce00084870e6a03546cc811908ae096c332850d0a5e17c40738fa102ea19f403c8995006601fe70080af183d00ce2fe87ca804f000424380d50b9a22c41ad829307361f6c04380bf0d5e009c0198bbf146e362c03f4033819600cc06440d5800250b434340c98c0e218c44e40bf8002021c0dc87db1162121c39a8665024200342e68607007202fc424863f015e2f045df8bcb025a49c42df88e6817f000401c835b113a17d43a885bd0b2a19f405f80c8815f1ae4065403990c603e2013c04515f62c1457c8af707b2268435c8c2124e2085200aca1315f62c1457b8ffb0689001600088b1000a035400a900d082a1ac471b890909ad0056002802701aa052c01c9013082a000438c8e37002a2424808877d031500e600286b102aa15ac01380d502961c641b48039082a000471b8005004e0054808861d0a5a15ac38c83690d6238dc39888a50fb2207c3a4890910e23eb4057818b04b61b542bd8db51df6203407b846d0caa16f418d807b035a0bcc0b440399c6e1f3499d80390e410556002950101a9052e4d79013082a000471b8cc3121203d4512818a81ab001406a86e0827b00041ef827f25d230d498880550546047a088c00107ba04bc40a86551ef6441c67a822301a21a941cc92c10b2602b40c8805a821314b438287c881ab00b40028415000a1ac436b856b004e1e04084900d0222135c30e80d50e320da4790813c81ab1ac480687b110721874a59870d0cf631dc398878101aa1ddc9859013203e0e742ce40d59072403435887312022015406a83c1203e12ac4e989d5083213a40c683011ea1044648d86b1201a1ec441c86d703163a1405c8111057a1c6205cc18b0d621b5c39890130ff602e464e4111a01a019c08c81212022015419c83c1203e408c286835d0e06196a084c0050ad6009c48d86b10dae062c74281090e320af40ff410983161ac436b87310736051440f813b20261fec2ad8c9c80e30614147878880cf080c39a8108809b11ac47493708023011446783490c7900160168004800f24140264005800a38dc00380b2800b001c0028059000e02ac46586af00ce001c00285a126fe4fdc008843b0156232c352819d00e2064c039c293008a16840558bd1172a183c0aa407180021c945f780270c7e1bec0388b5307ba01cc16c85010212048408f8d0b033d042600083dd077a31fc33284891f2d01ce00092f108d6370c0394067800e0014033805981562dfc5b9805916f502065508b7280cf009c00280070102246c03340a58a6e3b32039d2ff0149019e055938328d2206402cc7471a4901069c187b128d1004605582ad019623340ce8b6916ca1d1c7ad8110800f001c008800500822dec6c58a27021101065ae816716c900460028011000e18745ca86af186e2f42008c007120e004448d86af23ce08d441088230c3a0704289807f0179004648380070736246c8f380110d5e233c181861d0382144c03f8090800f01040038e37008200143f480270f02019c0a58815119a232c21986a500b20b64039800107ba140418983990936200c0d140599c6e01040a5881511961a943f480270f020164039415589ea1d2a02cc00125e2122402c414b9c6e01043f480270f0204bc039cb6b17de04f45a940678002010400285a1004e052c40a865511961a94032815500ce1bec2f3869f00e61c9c34340678082019a0aac0011c6e205446586a5119a10cc32a8043084e1bec34f87cb02a303b433e414b804e18fc71b8041025e0194213872516a601c45f740738df61c9402b863f1c6e054405a86650a1a01cc038814a82a300041f9866b03f64a2c07041298a42019c37d87f30cd607ec34f87cb10ea055424140679c6e109a024c001258201ec33e8355191a039a020c049000a04a40208815119a009c0a8872502c6335c74c806716861b2c71b8065080a2e1a033c18900ca000421980c508762dcc5bd8b0d09ea183c8838f7b00ce034411189d9073212ac1f08aee8083)) (q (ReplayFast.packedGroup 6 0x4053812b000a0f0c02f802d0526007c2b5818b0e321d9c358900d10721ec464188e900421b6437587210cca305420b850d1276496202fc00104f23c2200fc001005a0d6c05387c70baa007c0b2805f0a6640b4a62866480bf00040738fa123ce1c2200fc7c719cd005600088b10002001400a83c30026007c6908065048a10540958b8700ce015c273805910be017c3de81d103e204540f583bd05f23a6414287fd01cd017e37e805e80cf00041e187c50ce6173c14d85010f7a07c408a846b02b6039c2938dc30f31019600a842080a71f1c30c401f8002005400980050786007c1228f37067a380c70881191916024a00fc00101ae4bc4974813d1c06102a00ac91b00260014033930b003e1b5c00a829d005a298200fc0011162004c033930b000a014c2b5801f053a02e480640538026019c985800500ca02fc0298087015e066c09740658026019c00283c302560a7466b851300ca23a400086d926160a7402b84b9044e0f144348ebf00da36a490b86250066205a036c0010db2089c75f83c500da05746eb87270b2a19e2036c0010db2039c9ff85310b2a1624367862480cb000400283c3078a11ac8b48c7f050a375c29885cd0b2a138c9e8850b025e168c03283fd0aa5019e009800500da01bc36b8a5316e22c8c00a83d70232144c033406f802600141e1806d00de007c009806d000a0f0c03780bf013a0ce404380ad08d64bfc71c88e8815b00041dd916918fe0324142811e813b04ec009406f80023cdc75f8d99023211ac47486d925cd01b63e3932506b608ca00fd01f07ae4042009c0010026007c6a48b8700da22c4515406d800222c4000800500da379c0a684150cd60a4c95a8a2716fa2dec3d28513015a0efc3ed82b3095d01b631f8415005a001495a8b5b144e2df45bd8b7916861ae44748c210dd204c200fc013000a0f0c036801f048a2e1c33b8b75082a00b45be8c951f862d6c5bd8d8b01bd007e00984150002004c0378b7d170e007c3d288c4803f00044588cd716b62dec00f8b7480df0004458801316fa54b4009806d170e2df40378b7d0526331c04e80ad96e601145ad8b7b0e8a31543078d8b0a7620fc39d8551051e002c10588e90386106a04ec0e30cce2dfcaa2871a80df331c5ad863116f501b621080139236000400986dd000a01bc80883d7203e22c435887450f4a0f3c38c86d70ad61cc40c58d9f1b563a140f9817913960e44060806c80df000400986d70ad61b7403787190ece22c4358891b02561b5c398818b1b5623a437286eb026101be48d80010736004c36e806f201a1eac09586d7031602746cc85431952096c2358d571906239c390884900fd022e000900d03160e6c36e87ab02561b5c458809d0d62150c2358c83021501be016891b00021b743588745014e4a6c00b839b0dae1cc40c58391021636ac036d0130ff602c464e403d8dfa1af2009c91b0025005659183d71609004e00a801300de00b400080050b1e3bcc00b80d3007a14f40368cc7079a036c5a6406f8002004c00a8293116201bc00b858700da2e6c6638be116e22f2c5ac8bad17ae145c7fd83690e8a1e2c452840f1aaa09ac24b406d8002005c2c3812b00da2f045df8b4b15762e7c5c686711b3e38742ef87c280df001407e8aed079e2d02036c001008a00f46d580050256005c2c38cc700da3fec5788e85042a09c44d0824f07b20a341b48471201101b6002951316be061c5ae88e9073e3882009c015002601b4016806e810f109403a83d7142d01be94d8cc700de0ccc3558e3100ea1cac5f08bad17ae16bc3a280c280df2efc5b1806f010d01b60008013002a22c40368be114a62f2c5d68bd70e8a072c061406d800200541cd801311620d6c149806d17822efc5b18a37173e1d143d286230dda22944748fc30fb20dc423a84730a0901b62dc80750f46331a009c001002a004c03688b117962dc45f08b231ff62f5c3a28aad1ada4e540b688a480db00044588013002a001494d8cc7015a02fc045811307ae2c640368b16815b004c94d8015198e02b46bc8bc1177e2d8c5cf8edb0a7603366c5873a815b004c00a929b198e00141e180af015a164c4168ebf1d9e202a056c0ad0b3616640008cb503621a1c7728dd6815b000496080f7093602b40cf839922d21924369401380020054458801317822efc5e58b63146e2e7c3d2801f9b160332009c00111620e6c00a800500262f845eb8b71175a1d143d28ffb081e007c5828d6d05064e543ec836d1ae5007e000804514a60a4c09580a707b22e6c4d18d550319004e00088b1002a00141e1801f015e04b407c8012825b164c03c882d008e495a07cc59b0b320004243804712661a1a009ccd7002603de02286a50d9e069434b800880270004056805b002631fa00fc001008a0a4c1cd80050256029c1ec85871342268c4d4897b198e022c7428ffb03ce32bc1278215031a2bc46c58bcc802b001400a80f71de604ac2c780f1084a007a078cb15079a2d2a00fc02d000203dc00a80051de6005c0698065198e007c5e08bbf01b62f2a00fc00101ee00540028ef3002e034c663812b00ca3fec07c80e50db202bc0138849003d009e874802711cd007e03f80f1003e14e43328117036652d2078c0f1006503de000801500ca001445880fd0256005c07b8587198e144a07eca6501fa) (ReplayFast.packedGroup 6 0x1040338586803f007c00ac1230029007e02285530156032c69393830d861b043c2874a802b00040028447074a004c60b8a6108d6147447440138002111c3404007800200140538447123604ac8d38a1904f6022c273930d074a02ac693823a800b000445880051702001420a80131c6e00740034005800a00540108013120e007a01bc6350056144a010c001002a004c71b800500420194661890901ea04640db4015800a012400a8036809300044588001014e004c71b80210d624034484861d0e2e062a010c0210256004c023c11b1c6d00de009890714a900864838012802b00044588013002a00840008cc301ea38dc48481b68043004c4c489071c6e242409240158026241c37080130a96122c06a810125c2241c71b86af0da1004e00a80130dc5005600088b1002a004c0028021003d00c601e869e80430004010872500260054002812b008e14f40328017006200dc1e68b52806300040098015008e005c16c8057000a163c29e83c3006200840fd866b08f603840b08259022e012429a87991092356a024c001001a3864a0188db0726131a023c01317de004c37080210eee04ac66b851300421ddc018800507860f142e68047002600542e18cd716d62e545e893c7174e14ec30784f51b163b6c038811117c5011e05081fb0ce6181401e87430d4a032c4658815025d00c600080210e4a0054009800516d600c45d38777071601945a98b95079a0122018cc950061007e57f83d7163900560098005002a295400080210e4a0a4c009812b014e00b400f80470dc1007e009801f0dc1011e0098b6b006f335c2d08b9517a213d43078d8b0a761c7a00fc00111620004053801316d604ac01b8021148e144c29d801f00e64fda00fc6fb0002029c00f86c70f95005600986e10002012c00283c3006e004c34588b10b42005402392f109124c3c46f80b716d603d466b85a1172a2f449e38ba71b16183c3ec853b21a2155200ac00125e211ac98788b10ebe00546e180a480970004022803725e211ac13f88b107360a4c002812b014e0f644d489410096004c5f788e710921e8428685a1172a3ee45e84037805a000401b80210e4a0a4c009800516d62d4c52a80a7172a1b8403780498572331c5ed8bef008a01b476084710a762bc45e885030e8a2a740e387af0aa100de00088b10042004c0028b6b057201246638037174e00c630d806f0dba1b5c3588745006101be6258bef0572331c0cb8bdb019a2f4201bc487006e035404f84df0dc22fbc2e682b9198e2e5403680590da24dec9fb86c107f901b63578d8880b300042f385990d961b1c0a88678809301141cd829302561ddc1ec8ba713522fbc46b8197011e2bc45ed40218026109a00fc0012582142c021845f025201240d781a51a3a17ea00ad2ff2661004e00088b1000a007c00a80131a922e1c010806d1bce053420a8033256a139c47486d902660162036c001000a379c0a68033082a13b44588058806700043e38a4902b23a640bd40218842007e48d8021002a001429e801f01e2163c0328085079a417a010c91b002600b4002801f002a00cc036802102421ae4033c0cb119620543cf4021802a007c009802d006601b41ad8005078612e404380ab0042019c42489e311ce11ac0378dd080cf004c0168033000a0f0c00a801f0972021c03680ab004201ec03385bd0b9201dc0f7809902b64d640ed809480ef01ec009802d006600141e18015003e12e4043806d0156008403385c90b7a1f1c03c8c1b013201da03cc00100f6004c0168033000a0f0c00a801f0972021c03680ab0042019c2e485bd0f8e017c073807726b2479c02d40778002056c0ae84bf07320a943cd402180422f5a033c07b06b6004c3e3889d0b82019c019871d000a0f0c02f8015003e12e4043807905de01dc016806d0156024c0f7809902b64d6429f8095a3ce025204cc06d0156479c24d40938f8e003413e9143058a11ac96a8e2b0c4a23a203dc001002600b400a801f006600141e184b9010e017c3e392c100f61d44366867d0d9e0924a6380d10132053c13e83e30952068c0ee81d50e1a025203dc00125820d6c44e8613014251241788cdb03ea1cbc03d408780020d6c3e3879f1d3203ac0fa8c4f02b6407460c406d8dae1d9c3fd88e880670004009802d003e005400283c3002e11a4036885f006501b60028015024202bc03640338f8e00cc04385271ec5021e000835b0f8e2944960805f1dbe430c2b082a5113a0e640748e98806700041ad87c714a200b49a594c7132a00cc293880d0a12224c2bc40338aee224c08140278a2a000200fc91b000222c40008005002a007c07880651de6005c02b8013078604ac2c7853d0f02039404386d90dd61ba464780af004e1fa442f807f006617842cd8593063200340f7811702ae03ac1cb8e99026a2032032d01f079a1c6200fc91b000a007c009802d0786017c3e3806500aa07b419c8ce7001a024c391923081270ce42db86610e6a14cc977870d03ae19b2033c8690c062272032c005002a007c0098a6500020014890852d00da00b403385cf00ca07640e68cdb00df10cc2a9406780ce16da036c719079e4042033c6d911ca21247db406593c6197200fc001002600b400a80a71236007c17e8bd7104a00865f48b9b0a6e39aa00fc7c7003e045c73f8566803f))) (q (q (ReplayFast.packedGroup 6 0x10e0038257173e1bb45e54011802200de0158e368023011401b8011170100ce6258cc7000a101c46588cf05da0252008c03700b2001401980510086004401b800500a2005c5c34059806e2e040158005006e0e94028804300b200460088b8680b301ac0118e550cde003201bc045000a010400380370056013421380cf007a138402c8771003100ae357802b11950136002800700e60e94027930d00f61b640264037806e011670080ab000a101c46586c30d82331c46680a7081e0bdc5e68bd7179e4dcca424037806e479c002804123260df2020c48105ca02e201bc037005718743578005080e233c31a8303005616cc05e4037800a205402280370fd2001c0098bef15fe2d4c0078040808b01cc038835528d501065e287f505760104467403780da01cc01180a5108a11fc0478401261a3b2c17481830b8a0df2019c007170e2bbc5ba8627000e00142038b8715de2dec5ba8b7d218e367c1554007806600dc003401f833a2f445ca86c109ea0112003c01f1c6e001c37140cd9c6e20543b4800f05be01dc14440c9902a18343b4401f805a007a000c22700010116022874a812f025c00040c385520002060d169000100260228008817f011426540b9a29e000201dc045007502de13380008167321400040b181ce0002014c045005102bea638000815b347400040a7808a118a052d3e5000102869748000813f4b04000409da5e2000204cd2730001025602283fa8127471c000408f88a20002045c3dd0001021e22c8000810703ac000407b982e000203cc399000101de227800080e7111c000407184920002037c23f000101b61f8800080d70f7c000406787e60002032c3970001007e0038415003e017600e80b31c6d00ce003841480431384025401f800222c400384150066007c010805d006f0194095803680cb001c41d405d800a01740038b7b018a001c00286a5009602ac03188cc803f0084019812b003e01942d480070a8201ac41d806680d7001c94d883b1196331c5bd8007119e20840228303000a101c5be8b4308c618740ca90c7099606640c786f30c761a3c150822a80cb007c010800500ca001c095883b039d019600083e11b323cdc08c80230209007e0108033000e007c03280679196032c40a85f280cb001c00286a5009602ac466806523562dea032c0ab000e2dec003806380a62dfa00fc005003e017646780cb0866016e1d2805b0095007e022929b198e001420386a500962dec0558e011eb6007c466404b80020e94025405b80ba10ba029c0450e8e232c0ce8005080e44ac7ad810c808f250c0028043002100fe01f8b788067001c20a80330256048a01bc61d006d00ce00384150042011c01980070102001402880ab0526001c15680cb16f6000e02286c1119a06743a5894f1e9613d4277863304e60bfc5a280031149014600089b3074a1384025c05b019e164c2d84033800200841fa80510fb600cc3398611077e531c2bc84dd09c2119c0248ed9033d012637d819e808f00040028021052601ac0f18049008e014c02580a480a700041fa80528097011405588cd0196067470093b912a61dac2078d25129e00a45c98b91041a3cba023c00113660e942fb8152808700041d28042802300141d28011085e136c215846b194a129c473867903b22124023404980020fd43d18a050b0d005e00283a51caa004400b40478b36201c01387e080870b9c61991c7105a0362010c0070841006e9c187a50ea5005e00283a5085611ac24988e9001a1b6432740118002001421991c7119e154c41686a50afd001e00088b1000a001c010801700221b8200bc00107e6111c71b8c85090a453c8ef81370732131c07581ef00350046003812b0236001c5e88001000e008400280430872005c5238b95008a170c30784f5000a101c00886c3008e02ac9fb8f4b02921d2a023c001008a183c0028407163a2d4c0238bdb012e205446681491ef5011e27a82650e8a3fa470791910a220d7a010c021000e1b82010c0070256011c003812b023600040228007014e16840028407004202ac06593f7055a1b0c360846305fe3d2c5e840218002029c003800500861c942d08293025600841848b9500922e9c30d8bef19323b6c5ed851728f603d47308b53032a116a024c00107e6111c33586fb001e09241aa8601058e04fc32f4043800e109a020c0450d723df4002840717b6018c0ca8214804300042238043012d004646788cb06060014203882109ea004200ac0010c3a0014223832d05f9001e00083f3000e241c00a901f0d620fac0108839123600048068005088e062c26b802f0e42020c6a58223073203447bf863d0c3e188435d835e805f0004002844700260e940ff930d0e3100860008005120e1b5c20380170736469c14e843920261fec36e8fc31eee239447481c510ae13ea00ac007120e04ac01080c5123600142038015008a02ac0658553055a4e0ca34819d27561d1c2078d5508c500860008005000e241c1f98447002e11fc228829d08724a6c01080191c763a64133802f028100860228cc7000a101c05580cb1c0223349c18f5b003f06740864007800200141f984470256029c48d8007120e007c39886d70d621c64806818b10721ec40ff84d71d0e004c390830b1d8a352c041881b078e088c0c283990d762b7200fc293003e) (ReplayFast.packedGroup 6 0x4469380cb001a1a943578453003e006c00187a3000a203c14d40118016000c00380ab0b86349c48d800d801a000a007c00301961aac006cbbf0f662c52003c00b0006080406285c30036001c890800d048a004401f400d8016000c003801b0b860314890820100663bcc00880250061002e016800b001a000c2d0800f1702006c00280030f46001c039806d0166121448480ed1c6a02e40568c670d51003e00d8005093200d40398e9b0531002e016800d1702003400180070036002c2d087a3000a01cc06586a50d5e109c407801901da02b407785270582527a005c00d0006168400d80690016003c00a91e70d5e415c3b18b7a802b001c00d8069000a008c07d803f270e1b6424e86a50d8e1384465809300420b7c0388815278a360a007c0a317ad002e00284070016460c3578c5f230e00bc465400b80360014014800a801b00b402e800d001e05cc007800d0036000c4fb801722420202007c00d0006020400780ab001a006c2a080d7019623343528433002a007e003814d01961b04a1580ab119a067400d8781000a101c5bd8aef16862dd45bf80a701fe186c3a382f70ada19348c8844c802b006c06b80030f460014296801f02fa159a007c00f001b003401386af01961abc00d8003123600542c1402786b6000c3d1806d000e015416380af0036346c02f800500e6009ca0682eb00fa03bc05c89e3188a3862013c00700da001400d80552696017c50c807300260e943cf804f00f610bc74c93d1100e049c30b84e3004d0036002801b143201cc48d800d0d5e032c00d8007000a0bf4890802505aa0482012c01b0f020094021400d800a006c2e78aa90ee200340be807a8063006c00280130015007e26d842b194a1a7a007c00f0009006e016801b00610046003942b000600143f480110d5e144c82b918723ce007c2d98763060602a200dc0030572241c01d80030572246c00180370036032a01dc003006e0ae400284071236006c01e86911af6233c46585b3007500f601b800500060ae448d801b002618740e0905723ce1d8c048403780061ac43d286dc806340f4001c02d000500860498020805f415c18181990b66029a010c42b085205dc9da400f80221082001c003001e1b8200fc61d0ba1003e00195010006003c20a4011804201dc02d400f80061b8448d800300221c8436b8731000a101c0c580bb00061ac400887211a96062c00f86d7000e40443988005001e1c640ff8e8706160f1c4e9802b203e04740c286bb03ca03741b9402b8f8e0232008c00300221b82007c00500e62864007401f80061b5c36e801f00221c843eb891b00061ac43a286d70e620014203818b0302489472191b907561bac030401f80061b82008c91b0fd2000c36b86b10316041c0174003806e004400180cb27ee06745238005080e007a00cc4db0061003e0038005261a424c04580ed23be01e2001c02b0006001c0078011003201040228403007a233446584330d4a00140238427019e0b9426d86991495011e00280070d3e11840cf80ed140e164c04c86b6807b000c0208007002200640228403001e001440a80c9140e05f401e88cf0866360c74d8c3305be127405b8679035e1f7a022c005001e011446688cb08661a9402480470bce1c540674047800a3a6c087804705b252a2024c49d06fe455471d4047800a001c74d810f1e7e18342cc85e50bde1d042e384f6808b001400788150192281c0be8493085610cc01e88ce8083001400780110082025c40a88cb0d4a033c2134033800a01cc003808b0df1006600780050006001c0088029003200cc46688cb08661a941be887505ca136c40985f9016a1a643b982d88067003c00280cd019200cc3fa88cf02fa14b4219809b08550066002800f0052006446586a506fa21d42484019801e001406481090065000e0018018807b1a9406787f4804701bc2794003800600440078a47000a101c50c802b00164fdc065819d003f1b0405382ff17a247e45f1400b800a001c0208097102a232c35286b908c2033c6bc86d929e231d441340038526008c00f803d01962dec41d800f019600449fb80ab148e002c2298002807b008c00f80110056003c0028007042200cc46688cb08661a941be887504fa0b9406184db262203ba019c00f000e001406680c90fea0ce40be8705119e197c21981d90855007e1498011001e00ac01980ab27ee032c0058453003d00ce002800f005600a602080971e6a0df2011c00f000a286403580a1013a3b2c011846b001a14d41d9933080330044371400b833a02ac156881905064e0c8fc874705fe3d6c0c28029139a002c1058138802f001c5c38aef1686189c5ba4011802e02ac4668011002e02ac0318b7a802f00ac007800510be476c00880210841004648d801101562334065881900a64e0a008c0050056004c026400f806e01140158011170200440078ba7084e001402080330d4a033a007c011000a005c237800f0df6033403b82df11961a94144837d009230bc24e401780220014020837d0d4a232c40a8427001e1fdc00c4011805600141d28011009601442704011802e00141d28007008e00440398041009e4c3403d86d9007a11ac474808516462f845828bad04ca0eba023c02b000a0e94023800f00a301dc063404780a2005e5c38017008d0146002802b0025)) (q (ReplayFast.packedGroup 4 0x4d2008c00b10be019c00686d5102620342c98e99105e027c041922300f1003e0028003092a0024005838d1a4d0026001800d088a0024197800f067615bc880400f800a000c00584950d72448406540098006001c002800b0f8a125435c8e37068e12b4004400d9236000c00282db0016125400691c508ca06cc044400d800a000c24a808b05b6002c98591c508ca04bc74c83590106021c03c400b80061c2c483802d00061c2c48d80030016001c002834700ea1252005c91b000600141a3849500161ae4001800d074a004c03d92490675003606580048017000c18a8347052e002c2228003092a11c47428dab11ce215c10a8003000a0b6c8fa8003000a001c16d853b1b160612005c005000e000c24a83470d72002400180050016125435c80cb0116003406a8cb510ca030477283370bba17aa005c00305b60c54005834b1a26156400780f30675003e24380d5001b218c03f400b8006001c00284950d720d1c00580098ade0022005c0050372121c39a80d50c0e00e4065400780063322002c3790007001c3708007082a000c0038005120e1b5c39884071236062c05d8106800700b4002801b120e001c001840707d61ac42af891b005607fa003c02d0016000c2e180071c6e241400e800e800f002c00180c50a82170c00d80070156) (ReplayFast.packedGroup 3 0x10006051a000c02d00061c2c002800b1236000c00280070012156400e8347088a0004357861d092a1b7c05f400980061c2c00280090017479c00040098006002c2ac814506960b6c000891b0cf61252000c0030e16246c0018005092a1ae40048597000235ec19d400180060014004800106720cbc24a8e37001a11141a382db001e127c1e591c508ca004c20482968003000c00284950012165c0008a4d06750006002800300ce002424a82db0016003c02b91c508ca217c00887a12622005400b800103ea195c0ab40178016217c74c8ee3101a164c8ef8134802b002c42f808300ca02c477182210b26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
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
  intro h32 h42 h44 h56 h58 h59 h61 h122 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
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
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2726 u61 61) u181 181),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z789,Z3868,Z789,Z789⟩,Z1425,Z2038⟩,⟨⟨(R u7 Z287 7),Z2854,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z935,Z3962,Z935,Z935⟩,Z1562,Z2276⟩,⟨⟨Z486,(R u128 Z3296 128),Z486,Z486⟩,⟨(R u6 Z1076 6),Z4029,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1731,Z2412⟩,⟨⟨(R Z627 u69 69),Z3489,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1281,(R (R Z4098 u32 32) u56 56),Z1281,Z1281⟩,Z1869,Z2594⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2770,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z840 u89 89) u113 113),Z3910,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1456,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u71 Z313 71),(R u57 Z2927 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z978,Z3978,Z978,Z978⟩,Z1582,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z519,(R u128 Z3313 128),Z519,Z519⟩,⟨(R u7 Z1122 7),Z4046,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1772,Z2432⟩,⟨⟨(R u70 Z664 70),Z3581,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1333,Z4125,Z1333,Z1333⟩,(R Z1902 u69 69),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2800,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z875,Z3928,Z875,Z875⟩,Z1500,Z2181⟩,⟨⟨(R u1 Z379 1),(R u128 Z3095 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1000,Z3996,Z1000,Z1000⟩,(R u128 Z1631 128),(R u42 Z2346 42)⟩,⟨⟨Z556,Z3357,Z556,Z556⟩,⟨(R u71 Z1156 71),Z4063,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,(R u128 Z2477 128)⟩,⟨⟨(R u7 Z700 7),Z3635,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4141,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1946 70),Z2677⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2834,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z903,Z3944,Z903,Z903⟩,Z1525,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u42 Z440 42),Z3211,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1041,Z4012,Z1041,Z1041⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨Z579,Z3415,Z579,Z579⟩,⟨(R u57 Z1220 57),Z4081,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1832,Z2551⟩,⟨⟨Z739,Z3756,Z739,Z739⟩,⟨Z1404,Z4157,Z1404,Z1404⟩,(R u71 Z1988 71),Z2695⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2742,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z795 1),Z3898,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1429,Z2045⟩,⟨⟨(R u7 Z295 7),(R u128 Z2887 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z945,Z3966,Z945,Z945⟩,Z1566,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z495,(R u128 Z3300 128),Z495,Z495⟩,⟨(R u70 Z1091 70),Z4033,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1744 u106 106),Z2416⟩,⟨⟨Z633,Z3505,Z633,Z633⟩,⟨(R (R Z1292 u58 58) u154 154),Z4103,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1879,(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2780,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z849,(R Z3914 u32 32),Z849,Z849⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 (R u121 Z2974 121) 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z982,Z3982,Z982,Z982⟩,Z1586,Z2331⟩,⟨⟨Z526,Z3317,Z526,Z526⟩,⟨(R u7 Z1129 7),(R Z4050 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1777,Z2439⟩,⟨⟨(R u70 Z673 70),Z3586,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4129,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u6 Z1915 6),Z2651⟩⟩,⟨⟨⟨Z161,Z2806,Z161,Z161⟩,⟨Z882,(R Z3932 u56 56),Z882,Z882⟩,Z1509,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z396 65),Z3178,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1004,Z4000,Z1004,Z1004⟩,Z1640,Z2358⟩,⟨⟨Z560,Z3375,Z560,Z560⟩,⟨Z1190,Z4068,Z1190,Z1190⟩,Z1806,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z706 7),Z3645,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1379,Z4145,Z1379,Z1379⟩,(R u70 Z1951 70),Z2681⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2838,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z911,Z3948,Z911,Z911⟩,Z1533,Z2255⟩,⟨⟨Z453,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z453,Z453⟩,⟨(R Z1051 u69 69),Z4016,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,Z2390⟩,⟨⟨Z599,Z3425,Z599,Z599⟩,⟨(R u57 Z1229 57),Z4085,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1839,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z763 u32 32),Z3810,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1408,Z4161,Z1408,Z1408⟩,(R u71 Z1997 71),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2751 u113 113) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z804 1),Z3902,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1434,Z2054⟩,⟨⟨(R u71 Z301 71),(R u128 Z2896 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z950,Z3970,Z950,Z950⟩,Z1571,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z503,(R u128 Z3305 128),Z503,Z503⟩,⟨(R u70 Z1100 70),Z4038,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,Z2421⟩,⟨⟨(R u6 Z642 6),Z3522,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u122 Z1308 122),Z4107,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1884,Z2626⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2784,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z858,Z3920,Z858,Z858⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2126 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u122 (R u121 Z2981 121) 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z987,Z3986,Z987,Z987⟩,(R u128 Z1617 128),(R u42 Z2336 42)⟩,⟨⟨Z532,Z3321,Z532,Z532⟩,⟨(R u71 Z1142 71),Z4055,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z679 70),Z3606,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4133,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u6 Z1923 6),Z2661⟩⟩,⟨⟨⟨Z187,Z2820,Z187,Z187⟩,⟨Z892,Z3936,Z892,Z892⟩,Z1513,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z421,(R (R (R Z3183 u58 58) u61 61) u190 190),Z421,Z421⟩,⟨(R Z1025 u5 5),Z4004,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1650 1),(R Z2376 u106 106)⟩,⟨⟨Z566,Z3382,Z566,Z566⟩,⟨Z1196,Z4072,Z1196,Z1196⟩,(R (R Z1823 u44 44) u164 164),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z721 71),Z3670,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1389,(R Z4149 u56 56),Z1389,Z1389⟩,(R u7 Z1967 7),Z2685⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2843,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z921,Z3952,Z921,Z921⟩,Z1547,Z2259⟩,⟨⟨(R Z472 u106 106),(R u128 Z3247 128),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R Z1056 u69 69),Z4020,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u42 Z1704 42),Z2396⟩,⟨⟨Z610,Z3445,Z610,Z610⟩,⟨(R u57 Z1235 57),Z4089,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1847,(R u122 Z2578 122)⟩,⟨⟨Z772,Z3817,Z772,Z772⟩,⟨Z1412,Z4165,Z1412,Z1412⟩,(R u71 Z2003 71),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z814 u145 145),Z3906,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1451 u61 61) u157 157),Z2062⟩,⟨⟨(R u71 Z309 71),(R u128 Z2903 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z973 u148 148),Z3974,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1576,Z2317⟩,⟨⟨Z510,(R u128 Z3309 128),Z510,Z510⟩,⟨Z1110,Z4042,Z1110,Z1110⟩,Z1760,Z2427⟩,⟨⟨(R u6 Z650 6),Z3546,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1316 u89 89),Z4111,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1892,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2788,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z868,Z3924,Z868,Z868⟩,Z1488,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z370 1),(R u128 (R u122 Z3090 122) 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z993,(R Z3990 u32 32),Z993,Z993⟩,(R u128 Z1626 128),(R u42 Z2341 42)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3328,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u71 Z1150 71),(R Z4059 u56 56),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1795,(R u128 Z2471 128)⟩,⟨⟨(R u7 Z691 7),Z3611,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4137,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1938 70),(R Z2673 u56 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2829 u56 56),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z897,Z3940,Z897,Z897⟩,Z1519,Z2214⟩,⟨⟨(R u42 Z431 42),(R u128 (R u122 Z3197 122) 128),(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1034,(R Z4008 u56 56),Z1034,Z1034⟩,(R u1 Z1658 1),Z2382⟩,⟨⟨Z575,Z3388,Z575,Z575⟩,⟨Z1204,Z4076,Z1204,Z1204⟩,Z1827,Z2541⟩,⟨⟨(R u71 Z729 71),Z3696,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1396 u32 32),Z4153,(R Z1396 u32 32),(R Z1396 u32 32)⟩,(R u7 Z1974 7),Z2691⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2847,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z928,Z3956,Z928,Z928⟩,Z1553,(R Z2270 u106 106)⟩,⟨⟨Z478,(R u128 Z3292 128),Z478,Z478⟩,⟨(R u6 Z1067 6),Z4025,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1716,Z2404⟩,⟨⟨Z618,Z3472,Z618,Z618⟩,⟨Z1274,(R Z4094 u32 32),Z1274,Z1274⟩,Z1851,Z2583⟩,⟨⟨Z781,Z3824,Z781,Z781⟩,Z1419,Z2016,(R (R Z2721 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z790,Z3895,Z790,Z790⟩,Z1426,Z2040⟩,⟨⟨(R u7 Z292 7),Z2855,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z937,Z3963,Z937,Z937⟩,Z1563,Z2278⟩,⟨⟨Z487,(R u128 Z3297 128),Z487,Z487⟩,⟨(R u6 Z1077 6),Z4030,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1741 u106 106),Z2413⟩,⟨⟨(R Z628 u69 69),Z3491,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1283,(R Z4099 u32 32),Z1283,Z1283⟩,(R Z1874 u5 5),Z2606⟩⟩,⟨⟨⟨Z35,Z2771,Z35,Z35⟩,⟨Z845,Z3911,Z845,Z845⟩,Z1457,(R u57 Z2076 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2928 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z979,Z3979,Z979,Z979⟩,Z1583,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z521,(R u128 Z3314 128),Z521,Z521⟩,⟨(R u7 Z1124 7),Z4047,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,Z2433⟩,⟨⟨(R u70 Z667 70),Z3582,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1334,Z4126,Z1334,Z1334⟩,Z1905,Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z876,Z3929,Z876,Z876⟩,(R Z1502 u32 32),Z2183⟩,⟨⟨(R u1 Z382 1),(R u128 Z3096 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1001,Z3997,Z1001,Z1001⟩,(R u128 Z1632 128),(R u42 Z2348 42)⟩,⟨⟨Z557,Z3359,Z557,Z557⟩,⟨Z1158,(R Z4064 u32 32),Z1158,Z1158⟩,Z1800,Z2483⟩,⟨⟨(R u7 Z701 7),Z3641,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1375,Z4142,Z1375,Z1375⟩,(R u70 Z1947 70),Z2678⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2835,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z905,Z3945,Z905,Z905⟩,Z1526,(R Z2221 u123 123)⟩,⟨⟨Z442,Z3231,Z442,Z442⟩,⟨Z1043,Z4013,Z1043,Z1043⟩,(R (R Z1687 u105 105) u113 113),Z2387⟩,⟨⟨Z580,Z3417,Z580,Z580⟩,⟨(R u57 Z1223 57),Z4082,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1833,Z2553⟩,⟨⟨Z746,Z3757,Z746,Z746⟩,⟨Z1405,(R Z4158 u56 56),Z1405,Z1405⟩,(R u71 Z1991 71),Z2697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2747 u113 113) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z798 1),Z3899,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1430,Z2048⟩,⟨⟨(R u7 Z296 7),(R u128 Z2890 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z947,Z3967,Z947,Z947⟩,Z1567,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z496,(R u128 Z3301 128),Z496,Z496⟩,⟨(R u70 Z1093 70),Z4034,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1745 u106 106),Z2418⟩,⟨⟨(R u6 Z635 6),Z3517,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4104,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1880,(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2781,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z850,Z3915,Z850,Z850⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 (R u121 Z2976 121) 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z983,Z3983,Z983,Z983⟩,Z1614,Z2332⟩,⟨⟨Z527,Z3318,Z527,Z527⟩,⟨(R u7 Z1130 7),Z4051,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z674 70),Z3598,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4130,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u6 Z1918 6),Z2655⟩⟩,⟨⟨⟨Z162,Z2817,Z162,Z162⟩,⟨Z884,Z3933,Z884,Z884⟩,Z1510,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z399 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1017,Z4001,Z1017,Z1017⟩,(R u1 Z1644 1),Z2359⟩,⟨⟨Z561,Z3376,Z561,Z561⟩,⟨Z1191,Z4069,Z1191,Z1191⟩,Z1812,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z714 71),Z3651,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1383,Z4146,Z1383,Z1383⟩,Z1952,Z2682⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2839,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z913,Z3949,Z913,Z913⟩,Z1534,Z2256⟩,⟨⟨Z459,(R (R (R Z3236 u59 59) u64 64) u191 191),Z459,Z459⟩,⟨(R Z1053 u69 69),Z4017,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u42 Z1698 42),Z2392⟩,⟨⟨(R Z601 u5 5),Z3427,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1231 57),(R Z4086 u56 56),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1841,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z766,Z3811,Z766,Z766⟩,⟨Z1409,(R Z4162 u56 56),Z1409,Z1409⟩,(R u71 Z1999 71),Z2701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2752 u113 113) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z806 1),Z3903,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1439,Z2059⟩,⟨⟨(R u71 Z302 71),(R u128 Z2899 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z951,(R Z3971 u56 56),Z951,Z951⟩,Z1572,Z2304⟩,⟨⟨Z504,(R u128 Z3306 128),Z504,Z504⟩,⟨(R u70 Z1102 70),Z4039,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,Z2422⟩,⟨⟨(R u6 Z644 6),Z3524,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1312,Z4108,Z1312,Z1312⟩,Z1886,Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2785,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z860,Z3921,Z860,Z860⟩,Z1481,(R u42 Z2135 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 (R Z2998 u106 106) 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z988,Z3987,Z988,Z988⟩,(R u128 Z1620 128),Z2337⟩,⟨⟨Z538,Z3323,Z538,Z538⟩,⟨(R u71 Z1144 71),Z4056,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z682,Z3608,Z682,Z682⟩,⟨Z1354,Z4134,Z1354,Z1354⟩,(R u6 Z1924 6),Z2662⟩⟩,⟨⟨⟨Z188,Z2821,Z188,Z188⟩,⟨Z894,Z3937,Z894,Z894⟩,Z1516,Z2201⟩,⟨⟨Z424,(R (R (R Z3184 u58 58) u64 64) u190 190),Z424,Z424⟩,⟨(R Z1027 u5 5),Z4005,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1653 1),(R Z2378 u106 106)⟩,⟨⟨Z568,Z3384,Z568,Z568⟩,⟨Z1198,(R Z4073 u56 56),Z1198,Z1198⟩,(R (R Z1824 u44 44) u164 164),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z723 71),Z3689,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1390,Z4150,Z1390,Z1390⟩,(R u7 Z1968 7),Z2686⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2844,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z924,(R Z3953 u32 32),Z924,Z924⟩,Z1549,Z2267⟩,⟨⟨(R Z473 u106 106),Z3257,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1057,Z4022,Z1057,Z1057⟩,Z1705,Z2398⟩,⟨⟨Z612,Z3446,Z612,Z612⟩,⟨Z1237,(R Z4090 u32 32),Z1237,Z1237⟩,Z1848,Z2579⟩,⟨⟨Z775,Z3818,Z775,Z775⟩,⟨Z1413,Z4166,Z1413,Z1413⟩,(R u71 Z2004 71),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z821 65),Z3907,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1452 u61 61) u157 157),(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u71 Z310 71),Z2904,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z975 u148 148),Z3975,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1578,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z512,(R u128 Z3310 128),Z512,Z512⟩,⟨(R u7 Z1116 7),Z4043,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2429⟩,⟨⟨(R u6 Z651 6),Z3550,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1322,Z4112,Z1322,Z1322⟩,Z1895,(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2790,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z870,Z3925,Z870,Z870⟩,Z1490,(R (R (R u42 Z2142 42) u58 58) u170 170)⟩,⟨⟨(R u1 Z373 1),(R u128 (R u122 Z3091 122) 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z995,Z3991,Z995,Z995⟩,Z1627,(R u42 Z2342 42)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3351,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u71 Z1152 71),Z4060,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1796,(R u128 Z2473 128)⟩,⟨⟨(R u7 Z694 7),Z3613,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4138,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1940 70),Z2674⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2830 u56 56),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z898,Z3941,Z898,Z898⟩,Z1520,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z433,(R u128 Z3198 128),Z433,Z433⟩,⟨Z1035,Z4009,Z1035,Z1035⟩,(R Z1661 u161 161),Z2383⟩,⟨⟨Z576,Z3390,Z576,Z576⟩,⟨Z1207,(R Z4077 u32 32),Z1207,Z1207⟩,Z1828,Z2542⟩,⟨⟨(R u71 Z730 71),Z3749,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1400 u32 32),(R Z4154 u56 56),(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u7 Z1976 7),Z2692⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2849,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z929,Z3959,Z929,Z929⟩,(R Z1555 u32 32),(R Z2272 u106 106)⟩,⟨⟨Z480,(R u128 Z3293 128),Z480,Z480⟩,⟨(R u6 Z1069 6),Z4026,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1720,Z2409⟩,⟨⟨Z619,Z3473,Z619,Z619⟩,⟨Z1275,(R Z4095 u32 32),Z1275,Z1275⟩,Z1852,(R u122 Z2585 122)⟩,⟨⟨Z784,Z3825,Z784,Z784⟩,Z1420,Z2022,(R (R Z2722 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2730,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z791,Z3896,Z791,Z791⟩,Z1427,Z2042⟩,⟨⟨(R u7 Z293 7),Z2856,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z939,Z3964,Z939,Z939⟩,Z1564,Z2280⟩,⟨⟨Z490,(R u128 Z3298 128),Z490,Z490⟩,⟨(R u70 Z1086 70),Z4031,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1742,Z2414⟩,⟨⟨(R Z630 u69 69),Z3495,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1286,(R Z4100 u32 32),Z1286,Z1286⟩,(R Z1875 u5 5),Z2613⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2776 u56 56),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z846,Z3912,Z846,Z846⟩,Z1462,(R u57 Z2078 57)⟩,⟨⟨Z315,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z315,Z315⟩,⟨Z980,Z3980,Z980,Z980⟩,Z1584,Z2329⟩,⟨⟨Z522,(R u128 Z3315 128),Z522,Z522⟩,⟨(R u7 Z1126 7),Z4048,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1774,Z2435⟩,⟨⟨(R u70 Z668 70),Z3583,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1336,Z4127,Z1336,Z1336⟩,(R u6 Z1912 6),Z2649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2804,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z878,Z3930,Z878,Z878⟩,(R Z1505 u32 32),Z2185⟩,⟨⟨(R u1 Z383 1),(R u128 Z3097 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1002,Z3998,Z1002,Z1002⟩,(R u128 Z1633 128),Z2353⟩,⟨⟨Z558,Z3372,Z558,Z558⟩,⟨Z1163,Z4065,Z1163,Z1163⟩,Z1803,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z703 7),Z3642,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1377,(R Z4143 u56 56),Z1377,Z1377⟩,(R u70 Z1949 70),Z2679⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2836,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z907,Z3946,Z907,Z907⟩,Z1529,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z448,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z448,Z448⟩,⟨Z1045,Z4014,Z1045,Z1045⟩,Z1693,Z2388⟩,⟨⟨Z590,Z3422,Z590,Z590⟩,⟨(R u57 Z1225 57),Z4083,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1835,Z2554⟩,⟨⟨Z752,Z3773,Z752,Z752⟩,⟨Z1406,Z4159,Z1406,Z1406⟩,(R u71 Z1993 71),Z2698⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2748 u113 113) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z800 1),Z3900,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1431,Z2049⟩,⟨⟨(R u7 Z297 7),Z2892,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z948,Z3968,Z948,Z948⟩,Z1569,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z500,(R u128 Z3303 128),Z500,Z500⟩,⟨(R u70 Z1095 70),(R Z4035 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2419⟩,⟨⟨(R u6 Z638 6),Z3519,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4105,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1881,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2782,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z854,Z3916,Z854,Z854⟩,(R Z1478 u125 125),(R u42 Z2122 42)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u122 (R u121 Z2977 121) 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z984,Z3984,Z984,Z984⟩,Z1615,(R u42 Z2334 42)⟩,⟨⟨Z528,Z3319,Z528,Z528⟩,⟨(R Z1132 u151 151),Z4053,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1780,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z676 70),Z3602,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4131,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u6 Z1920 6),Z2656⟩⟩,⟨⟨⟨Z163,Z2818,Z163,Z163⟩,⟨Z886,Z3934,Z886,Z886⟩,Z1511,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1019,Z4002,Z1019,Z1019⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨Z563,Z3378,Z563,Z563⟩,⟨Z1193,Z4070,Z1193,Z1193⟩,Z1815,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z717 71),Z3661,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1384,Z4147,Z1384,Z1384⟩,Z1958,Z2683⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2840,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z916,Z3950,Z916,Z916⟩,Z1545,Z2257⟩,⟨⟨(R Z469 u106 106),(R u128 Z3245 128),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R Z1054 u69 69),Z4018,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1699,Z2394⟩,⟨⟨(R Z602 u5 5),Z3441,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1232 57),Z4087,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1842,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z768,Z3813,Z768,Z768⟩,⟨Z1410,(R Z4163 u56 56),Z1410,Z1410⟩,(R u71 Z2000 71),Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2753,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z808 1),Z3904,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1440,Z2060⟩,⟨⟨(R u71 Z303 71),(R u128 Z2900 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z954,(R Z3972 u56 56),Z954,Z954⟩,Z1573,Z2306⟩,⟨⟨Z506,(R u128 Z3307 128),Z506,Z506⟩,⟨(R u70 Z1103 70),Z4040,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,Z2424⟩,⟨⟨(R u6 Z647 6),Z3525,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u122 Z1314 122),(R Z4109 u56 56),(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1889,Z2630⟩⟩,⟨⟨⟨Z88,Z2786,Z88,Z88⟩,⟨Z863,Z3922,Z863,Z863⟩,Z1486,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3052,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z989,Z3988,Z989,Z989⟩,(R u128 Z1622 128),Z2339⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3325,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u71 Z1146 71),Z4057,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,(R u128 Z2464 128)⟩,⟨⟨Z686,Z3609,Z686,Z686⟩,⟨Z1356,Z4135,Z1356,Z1356⟩,(R u6 Z1925 6),Z2663⟩⟩,⟨⟨⟨Z189,Z2823,Z189,Z189⟩,⟨Z895,Z3938,Z895,Z895⟩,Z1517,Z2203⟩,⟨⟨(R u42 Z425 42),(R u128 (R u122 Z3195 122) 128),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R Z1028 u5 5),Z4006,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1655 1),(R Z2380 u106 106)⟩,⟨⟨Z569,Z3385,Z569,Z569⟩,⟨Z1200,Z4074,Z1200,Z1200⟩,(R (R Z1825 u44 44) u164 164),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z726 71),Z3690,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1391,Z4151,Z1391,Z1391⟩,(R u7 Z1971 7),Z2689⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2845,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z925,(R Z3954 u32 32),Z925,Z925⟩,Z1550,Z2268⟩,⟨⟨Z474,(R (R Z3263 u123 123) u125 125),Z474,Z474⟩,⟨(R u6 Z1063 6),Z4023,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u42 Z1707 42),Z2399⟩,⟨⟨Z613,Z3469,Z613,Z613⟩,⟨Z1269,(R Z4092 u32 32),Z1269,Z1269⟩,Z1849,(R u122 Z2581 122)⟩,⟨⟨Z777,Z3820,Z777,Z777⟩,⟨Z1415,Z4167,Z1415,Z1415⟩,Z2005,Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z824 65),Z3908,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1453 u61 61) u157 157),(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u71 Z311 71),Z2908,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z976 u148 148),Z3976,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1579,(R Z2324 u105 105)⟩,⟨⟨Z513,(R u128 Z3311 128),Z513,Z513⟩,⟨(R u7 Z1118 7),(R Z4044 u56 56),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,Z2430⟩,⟨⟨(R u6 Z653 6),Z3553,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1327,Z4123,Z1327,Z1327⟩,(R Z1900 u69 69),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2791,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z872,Z3926,Z872,Z872⟩,Z1491,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z376 1),(R u122 Z3092 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z998,Z3992,Z998,Z998⟩,(R u128 Z1628 128),Z2343⟩,⟨⟨Z554,Z3352,Z554,Z554⟩,⟨(R u71 Z1153 71),Z4061,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1797,Z2474⟩,⟨⟨(R u7 Z695 7),Z3632,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4139,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1941 70),Z2675⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2831 u56 56),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z900,Z3942,Z900,Z900⟩,Z1522,(R Z2218 u105 105)⟩,⟨⟨(R u42 Z434 42),(R u122 Z3201 122),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1037,Z4010,Z1037,Z1037⟩,(R u65 Z1670 65),Z2384⟩,⟨⟨Z577,Z3412,Z577,Z577⟩,⟨Z1210,Z4078,Z1210,Z1210⟩,Z1829,Z2547⟩,⟨⟨(R u71 Z732 71),Z3753,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1402,Z4155,Z1402,Z1402⟩,(R u7 Z1977 7),Z2693⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2850,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z931,Z3960,Z931,Z931⟩,(R Z1558 u32 32),(R Z2273 u106 106)⟩,⟨⟨Z481,(R u128 Z3294 128),Z481,Z481⟩,⟨(R u6 Z1073 6),Z4027,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1722,Z2410⟩,⟨⟨Z622,Z3475,Z622,Z622⟩,⟨Z1277,(R Z4096 u32 32),Z1277,Z1277⟩,Z1860,(R u122 Z2587 122)⟩,⟨⟨Z786,Z3854,Z786,Z786⟩,Z1421,(R Z2034 u56 56),(R (R Z2724 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2736,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z792,Z3897,Z792,Z792⟩,Z1428,Z2043⟩,⟨⟨(R u7 Z294 7),Z2857,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z942,Z3965,Z942,Z942⟩,Z1565,Z2283⟩,⟨⟨Z493,(R u128 Z3299 128),Z493,Z493⟩,⟨(R u70 Z1089 70),Z4032,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1743 u106 106),Z2415⟩,⟨⟨(R Z632 u69 69),Z3501,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1291 u58 58) u154 154),(R Z4101 u32 32),(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R Z1876 u5 5),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2777 u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z847,(R Z3913 u32 32),Z847,Z847⟩,Z1468,(R u57 Z2080 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 (R u121 Z2973 121) 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z981,Z3981,Z981,Z981⟩,Z1585,(R u42 Z2330 42)⟩,⟨⟨Z525,(R u128 Z3316 128),Z525,Z525⟩,⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,Z2437⟩,⟨⟨(R u70 Z670 70),Z3585,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1339,(R Z4128 u56 56),Z1339,Z1339⟩,(R u6 Z1914 6),Z2650⟩⟩,⟨⟨⟨Z141,Z2805,Z141,Z141⟩,⟨Z880,(R Z3931 u56 56),Z880,Z880⟩,Z1508,Z2188⟩,⟨⟨(R u1 Z386 1),Z3158,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1003,Z3999,Z1003,Z1003⟩,Z1634,Z2357⟩,⟨⟨Z559,Z3373,Z559,Z559⟩,⟨(R (R Z1187 u32 32) u56 56),Z4067,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1805,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z704 7),Z3644,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1378,Z4144,Z1378,Z1378⟩,(R u70 Z1950 70),Z2680⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2837,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z909,Z3947,Z909,Z909⟩,Z1530,Z2254⟩,⟨⟨Z450,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z450,Z450⟩,⟨Z1048,Z4015,Z1048,Z1048⟩,(R u42 Z1695 42),Z2389⟩,⟨⟨Z596,Z3424,Z596,Z596⟩,⟨(R u57 Z1226 57),Z4084,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1837,Z2560⟩,⟨⟨(R Z760 u32 32),Z3797,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1407,Z4160,Z1407,Z1407⟩,(R u71 Z1994 71),Z2699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2750 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z802 1),Z3901,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1433,Z2051⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z2893 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z949,Z3969,Z949,Z949⟩,Z1570,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z501,(R u128 Z3304 128),Z501,Z501⟩,⟨(R u70 Z1097 70),Z4036,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,Z2420⟩,⟨⟨(R u6 Z641 6),Z3521,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4106,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1883,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2783,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z856,Z3919,Z856,Z856⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2124 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u122 (R u121 Z2979 121) 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z986,Z3985,Z986,Z986⟩,Z1616,(R u42 Z2335 42)⟩,⟨⟨Z529,Z3320,Z529,Z529⟩,⟨(R u71 Z1139 71),Z4054,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z677 70),Z3603,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4132,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u6 Z1921 6),Z2657⟩⟩,⟨⟨⟨Z164,Z2819,Z164,Z164⟩,⟨Z889,Z3935,Z889,Z889⟩,Z1512,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1022,Z4003,Z1022,Z1022⟩,(R u1 Z1649 1),Z2365⟩,⟨⟨Z564,Z3380,Z564,Z564⟩,⟨Z1194,Z4071,Z1194,Z1194⟩,(R (R Z1820 u44 44) u164 164),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z720 71),Z3663,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1385,Z4148,Z1385,Z1385⟩,(R u7 Z1965 7),Z2684⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2841,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z919,Z3951,Z919,Z919⟩,Z1546,Z2258⟩,⟨⟨(R Z471 u106 106),(R u128 Z3246 128),(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R Z1055 u69 69),(R Z4019 u32 32),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u42 Z1701 42),Z2395⟩,⟨⟨Z609,Z3443,Z609,Z609⟩,⟨(R u57 Z1234 57),Z4088,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1846,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z771,Z3816,Z771,Z771⟩,⟨Z1411,(R Z4164 u56 56),Z1411,Z1411⟩,(R u71 Z2002 71),Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z811 1),Z3905,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1450 u61 61) u157 157),Z2061⟩,⟨⟨(R u71 Z308 71),(R u128 Z2902 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z972 u148 148),Z3973,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1575,Z2311⟩,⟨⟨Z507,(R u128 Z3308 128),Z507,Z507⟩,⟨Z1105,Z4041,Z1105,Z1105⟩,Z1754,Z2425⟩,⟨⟨(R u6 Z648 6),Z3545,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u122 Z1315 122),Z4110,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1890,Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z866,Z3923,Z866,Z866⟩,Z1487,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170)⟩,⟨⟨Z368,(R u128 (R u122 Z3089 122) 128),Z368,Z368⟩,⟨Z990,(R Z3989 u32 32),Z990,Z990⟩,(R u128 Z1623 128),(R u42 Z2340 42)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3327,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u71 Z1148 71),Z4058,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1794,(R u128 Z2469 128)⟩,⟨⟨(R u7 Z688 7),Z3610,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1365,(R Z4136 u56 56),Z1365,Z1365⟩,(R u70 Z1935 70),Z2667⟩⟩,⟨⟨⟨Z190,Z2824,Z190,Z190⟩,⟨Z896,Z3939,Z896,Z896⟩,Z1518,Z2205⟩,⟨⟨(R u42 Z428 42),(R u128 (R u122 Z3196 122) 128),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨Z1032,(R Z4007 u56 56),Z1032,Z1032⟩,(R u1 Z1656 1),(R Z2381 u106 106)⟩,⟨⟨Z574,Z3386,Z574,Z574⟩,⟨Z1202,Z4075,Z1202,Z1202⟩,Z1826,Z2511⟩,⟨⟨(R u71 Z727 71),Z3694,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1395,Z4152,Z1395,Z1395⟩,(R u7 Z1973 7),Z2690⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2846,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z926,Z3955,Z926,Z926⟩,Z1552,Z2269⟩,⟨⟨Z477,(R u128 Z3291 128),Z477,Z477⟩,⟨(R u6 Z1065 6),Z4024,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1710 42),Z2401⟩,⟨⟨Z616,Z3470,Z616,Z616⟩,⟨Z1272,(R Z4093 u32 32),Z1272,Z1272⟩,Z1850,(R u122 Z2582 122)⟩,⟨⟨Z778,Z3823,Z778,Z778⟩,Z1418,Z2011,Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z830 65),Z3909,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1454 u61 61) u157 157),(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u71 Z312 71),(R u57 Z2926 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z977 u148 148),Z3977,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1581,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z516,(R u128 Z3312 128),Z516,Z516⟩,⟨(R u7 Z1120 7),Z4045,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,Z2431⟩,⟨⟨(R u70 Z661 70),Z3555,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1328,Z4124,Z1328,Z1328⟩,(R Z1901 u69 69),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2792,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z873,Z3927,Z873,Z873⟩,Z1499,Z2170⟩,⟨⟨(R u1 Z377 1),(R u122 Z3093 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z999,Z3995,Z999,Z999⟩,(R u128 Z1629 128),Z2345⟩,⟨⟨Z555,Z3353,Z555,Z555⟩,⟨(R u71 Z1155 71),Z4062,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1798,(R u128 Z2475 128)⟩,⟨⟨(R u7 Z697 7),Z3633,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1373 u123 123),Z4140,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1944 70),Z2676⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2833,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z902,Z3943,Z902,Z902⟩,Z1523,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u42 Z437 42),(R u122 Z3203 122),(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1039,Z4011,Z1039,Z1039⟩,(R u65 Z1673 65),Z2385⟩,⟨⟨Z578,Z3413,Z578,Z578⟩,⟨Z1212,Z4080,Z1212,Z1212⟩,Z1830,Z2548⟩,⟨⟨Z735,Z3754,Z735,Z735⟩,⟨Z1403,Z4156,Z1403,Z1403⟩,(R u7 Z1978 7),Z2694⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2853,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z933,Z3961,Z933,Z933⟩,Z1561,(R Z2275 u106 106)⟩,⟨⟨Z484,(R u128 Z3295 128),Z484,Z484⟩,⟨(R u6 Z1074 6),(R Z4028 u56 56),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,Z2411⟩,⟨⟨Z625,Z3488,Z625,Z625⟩,⟨Z1280,(R Z4097 u32 32),Z1280,Z1280⟩,Z1866,(R Z2590 u113 113)⟩,⟨⟨Z787,Z3866,Z787,Z787⟩,Z1423,(R Z2035 u56 56),(R (R Z2725 u61 61) u181 181)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
