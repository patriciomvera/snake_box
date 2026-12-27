import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2156231 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 128654135607336) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 132506789404901)) (node (node (lf 9961593105864873607174) (lf 3473749) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 131955757547606) (lf 129205167022243) (lf 129205167022243)) (lf 128107668906181) (lf 1957999)) (node (node (lf 711652314142883974) (lf 3473791) (lf 711652314142883974) (lf 711652314142883974)) (lf 132504104607913) (lf 101553310987325458780586000) (lf 1892567)) (node (node (lf 2214846487) (lf 15435874311) (lf 2214846487) (lf 2214846487)) (lf 103916399665325) (lf 1843405) (lf 3416479))) (node (node (node (lf 172037) (lf 3359031) (lf 172037) (lf 172037)) (node (lf 6912548903) (lf 139650057355316) (lf 6912548903) (lf 6912548903)) (lf 55531042054213) (lf 136905372803273)) (node (node (lf 1187977) (lf 3490145) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 126459138850916) (lf 15906218155) (lf 15906218155)) (lf 120410416439491) (lf 110621361578709332567638062)) (node (node (lf 101715094462601) (lf 12483338298) (lf 101715094462601) (lf 101715094462601)) (lf 103366241058964) (lf 14295802005) (lf 136904835801273)) (node (node (lf 14966579351) (lf 12483436602) (lf 14966579351) (lf 14966579351)) (lf 69823350956091) (lf 123710025195735) (lf 3162383))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 14631305280) (lf 26940786663433) (lf 26940786663433)) (lf 1630279) (lf 130857723322570)) (node (node (lf 46731190509587) (lf 3506539) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 14027432133) (lf 9372026984762366017742)) (node (node (lf 17044376608787) (lf 15436128358) (lf 17044376608787) (lf 17044376608787)) (lf 136901614182553) (lf 123709622509769) (lf 17249067199)) (node (node (lf 123708011454623) (lf 15436226662) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117023) (lf 193520556818512) (lf 3375385))) (node (node (node (lf 1286289) (lf 3293511) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123428) (lf 136352864600136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118211393167559) (lf 132507057873125)) (node (node (lf 7822122132367603810436) (lf 3424633) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62125695688745) (lf 14966989007) (lf 141303419347177)) (node (node (lf 1286173) (lf 12080701492) (lf 1286173) (lf 1286173)) (lf 103366643761306) (lf 8265118743802991411352) (lf 17248952513)) (node (node (lf 93469629776035) (lf 123155503644696) (lf 93469629776035) (lf 93469629776035)) (lf 1441187618913386528) (lf 129757943210180) (lf 3359011)))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 102266661453876) (lf 125905692598437) (lf 125905692598437)) (lf 1450199766641705027) (lf 136905372803303)) (node (node (lf 1302663) (lf 3408215) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 15302606948) (lf 1417261) (lf 1417261)) (lf 7969930299079227113608) (lf 62129856929839)) (node (node (lf 1253401) (lf 1089543) (lf 1253401) (lf 1253401)) (lf 8855301943827497287824) (lf 123709085556937) (lf 3080313)) (node (node (lf 4228112411) (lf 16107044871) (lf 4228112411) (lf 4228112411)) (lf 12685107357) (lf 1008926177527169180) (lf 3547567))) (node (node (node (lf 1220741) (lf 3506487) (lf 1220741) (lf 1220741)) (node (lf 6912598055) (lf 117660227125306) (lf 6912598055) (lf 6912598055)) (lf 112713432342723) (lf 9150666052579048063176)) (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 139653278580836) (lf 12684992677) (lf 12684992677)) (lf 981897982156300482) (lf 132507192090831)) (node (node (lf 101715094446217) (lf 13422862408) (lf 101715094446217) (lf 101715094446217)) (lf 20804255766) (lf 188022797295686) (lf 876603)) (node (node (lf 53328528793629) (lf 13422960712) (lf 53328528793629) (lf 53328528793629)) (lf 69823350956079) (lf 140202699612375) (lf 3293455))) (node (node (node (lf 79791760605864921497911300) (lf 3391811) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333091880732508168) (lf 128655746220096) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 56630151028807) (lf 129758144315562)) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 15906480325) (lf 9372026984762097385646)) (node (node (lf 1270046982769180699) (lf 16107217008) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1116994424494424216) (lf 136903762043033) (lf 17114587327)) (node (node (lf 8264866511433774596240) (lf 16107315312) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1144019871287689390) (lf 193520556703776) (lf 3522841))) (node (node (node (lf 1417349) (lf 3424585) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034107016) (lf 123159530176596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466157489704943750) (lf 15906726117)) (node (node (lf 47830433718291) (lf 3539321) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446957) (lf 16040714443) (lf 141303419314353)) (node (node (lf 10478020867438799962132) (lf 12886007872) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 35738222026797) (lf 14967070923) (lf 141303419248833)) (node (node (lf 29140078338083) (lf 131951596797976) (lf 29140078338083) (lf 29140078338083)) (lf 141300197744801) (lf 1062977070777794724) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3260721) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 111063963566275) (lf 136904835915945)) (node (node (lf 1695903) (lf 3539287) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 16644784248) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443753096) (lf 69826572574799)) (node (node (lf 1261025489527685140) (lf 1187973) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 169328817643540) (lf 8855446076609772716176) (lf 17249018089)) (node (node (lf 86441664369572614550798358) (lf 17046683655) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953559213) (lf 53332690001951) (lf 3227913))) (node (node (node (lf 73735) (lf 3440955) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 126456320278586) (lf 127005338443943) (lf 127005338443943)) (lf 125908377182403) (lf 9150666052579047833768)) (node (node (lf 1234000593027235859) (lf 3359079) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1433647) (lf 139653412798566) (lf 1433647) (lf 1433647)) (lf 5167996997) (lf 132507192058031)) (node (node (lf 119309428007049) (lf 14362386518) (lf 119309428007049) (lf 119309428007049)) (lf 106115288703129) (lf 14564384919) (lf 1941693)) (node (node (lf 35736342732825) (lf 14362484822) (lf 35736342732825) (lf 35736342732825)) (lf 8523341883) (lf 9371954918371161194702) (lf 3522835))) (node (node (node (lf 7379454313395251101828) (lf 3195205) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222821) (lf 116561655005256) (lf 101716705222821) (lf 101716705222821)) (lf 56630687883331) (lf 62129722712141)) (node (node (lf 99516071190675) (lf 3408241) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 6376005711) (lf 62129856946225)) (node (node (lf 102815008776339) (lf 17046741118) (lf 102815008776339) (lf 102815008776339)) (lf 4094124075) (lf 136903762026697) (lf 17249067249)) (node (node (lf 1335331) (lf 17046839422) (lf 1335331) (lf 1335331)) (lf 1581121) (lf 59930162274341) (lf 3277083))) (node (node (node (lf 1679533) (lf 3195211) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 131955623329876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1477224663142154308) (lf 15906726061)) (node (node (lf 2080563219) (lf 3219847) (lf 2080563219) (lf 2080563219)) (lf 97318524526761) (lf 8781650092566125297862) (lf 9445818464107209818288)) (node (node (lf 1286299) (lf 14228185172) (lf 1286299) (lf 1286299)) (lf 35738221977645) (lf 15101288661) (lf 3195139)) (node (node (lf 55528357437477) (lf 102265856147496) (lf 55528357437477) (lf 55528357437477)) (lf 141300197695665) (lf 196819964190758) (lf 3162407)))) (node (node (node (node (lf 1597603) (lf 3424565) (lf 1597603) (lf 1597603)) (node (lf 2751782947) (lf 126455917625396) (lf 2751782947) (lf 2751782947)) (lf 55530505150531) (lf 132506789388457)) (node (node (lf 139273) (lf 3375457) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 128657893703776) (lf 7315365933) (lf 7315365933)) (lf 113813212455107) (lf 61030076833839)) (node (node (lf 88520954929301) (lf 11275378728) (lf 88520954929301) (lf 88520954929301)) (lf 101716973625493) (lf 186922681532436) (lf 16711884985)) (node (node (lf 10671579287) (lf 11275477032) (lf 10671579287) (lf 10671579287)) (lf 7084401006900703232156) (lf 69825364418591) (lf 3244301))) (node (node (node (lf 1122439) (lf 3277119) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 139650460008506) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7822338331541218279556) (lf 7449960491)) (node (node (lf 84672462880915) (lf 3506535) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449485359) (lf 136355548954736) (lf 7449485359) (lf 7449485359)) (lf 14027432139) (lf 131407411994831)) (node (node (lf 7969822186296669536392) (lf 15033475168) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 123709622509781) (lf 8523604031)) (node (node (lf 87045020344130017658339344) (lf 15033573472) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405487) (lf 9371954918370892693662) (lf 3277077))) (node (node (node (lf 368645) (lf 3162439) (lf 368645) (lf 368645)) (node (lf 128105521225897) (lf 125357748158536) (lf 128105521225897) (lf 128105521225897)) (lf 98531217821735768159698950) (lf 62129722662989)) (node (node (lf 117108525703317) (lf 3506545) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 7449731143) (lf 1657386792662171696)) (node (node (lf 837756402579759250) (lf 10201653272) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911211163) (lf 123709622395033) (lf 17249018097)) (node (node (lf 1306066984232058915) (lf 105563317338136) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738221944865) (lf 1603340847750348836) (lf 3178785))) (node (node (node (lf 647185) (lf 3342673) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 123159664394326) (lf 102815948431523) (lf 102815948431523)) (lf 1477224663142137864) (lf 16175177901)) (node (node (lf 84023517438318590189256710) (lf 3359103) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030849705) (lf 53331750395977) (lf 2040039)) (node (node (lf 1286293) (lf 1785991) (lf 1286293) (lf 1286293)) (lf 106115557187765) (lf 14698586269) (lf 3260675)) (node (node (lf 88255274378863047984037892) (lf 14631108648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9445602264933595545760) (lf 16040927463) (lf 3375401))))) (node (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 131952670539816) (lf 125905692565667) (lf 125905692565667)) (lf 4765294659) (lf 136904835916005)) (node (node (lf 1302673) (lf 3490133) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 136353804124246) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595131529) (lf 62129856929895)) (node (node (lf 963853893275631750) (lf 3506559) (lf 963853893275631750) (lf 963853893275631750)) (lf 7084346957107568115856) (lf 101553901283135817486237712) (lf 139654621610198)) (node (node (lf 4228128799) (lf 15436144742) (lf 4228128799) (lf 4228128799)) (lf 103916399665309) (lf 1843357) (lf 3449251))) (node (node (node (lf 303109) (lf 3408183) (lf 303109) (lf 303109)) (node (lf 3154436131) (lf 105565599039546) (lf 3154436131) (lf 3154436131)) (lf 55531042086981) (lf 136905372803241)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 128658162139236) (lf 11879686309) (lf 11879686309)) (lf 129206509461699) (lf 110621361574202983892762670)) (node (node (lf 88520954912905) (lf 12885426181) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163456660) (lf 118761551593620) (lf 1153058409375531192)) (node (node (lf 14966841503) (lf 12885426193) (lf 14966841503) (lf 14966841503)) (lf 4362592303) (lf 140202833862871) (lf 3211535))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 123158187999296) (lf 26940786647049) (lf 26940786647049)) (lf 47833655337027) (lf 130857723322538)) (node (node (lf 46732801122323) (lf 3309933) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 1712333) (lf 9372026984762366017710)) (node (node (lf 32437673631771) (lf 15704342533) (lf 32437673631771) (lf 32437673631771)) (lf 864792845361676440) (lf 123709622509721) (lf 141304358887615)) (node (node (lf 106113677893785) (lf 15704342545) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866543) (lf 193520556818464) (lf 3408153))) (node (node (node (lf 1417361) (lf 3342663) (lf 1417361) (lf 1417361)) (node (lf 8560081976655523119240) (lf 139651399532616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007486189767) (lf 16175177963)) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446959) (lf 16040730831) (lf 132507057856689)) (node (node (lf 2214830101) (lf 12482723847) (lf 2214830101) (lf 2214830101)) (lf 104466155389082) (lf 9150593986187843240088) (lf 17248821441)) (node (node (lf 1351717) (lf 125354526933016) (lf 1351717) (lf 1351717)) (lf 106115691421881) (lf 129757943210148) (lf 3391779)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 105565196386356) (lf 125906229469349) (lf 125906229469349)) (lf 13356277955) (lf 132506789404873)) (node (node (lf 1433735) (lf 3424599) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 15436824678) (lf 3288703019) (lf 3288703019)) (lf 8560226109437932765320) (lf 69826572574823)) (node (node (lf 18143619768341) (lf 1106053) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 132506252353737) (lf 3080313)) (node (node (lf 4228112407) (lf 16107233392) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 1826911) (lf 3383707))) (node (node (node (lf 1351813) (lf 3522871) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 14631256122) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111478853827) (lf 9150666052579048063144)) (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 128658296356966) (lf 15906218149) (lf 15906218149)) (lf 1053955576194228418) (lf 132507192090799)) (node (node (lf 119307280490633) (lf 14227767301) (lf 119307280490633) (lf 119307280490633)) (lf 20804059158) (lf 188022797295638) (lf 207816154234938)) (node (node (lf 35736342749209) (lf 14227767313) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956063) (lf 122610245099679) (lf 3326223))) (node (node (node (lf 110512261243017) (lf 3424579) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333091880732491784) (lf 131954281152576) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 56630687899719) (lf 130857655943338)) (node (node (lf 46732801187861) (lf 3309935) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 1941709) (lf 9372022478413690945710)) (node (node (lf 102815008792731) (lf 16643981317) (lf 102815008792731) (lf 102815008792731)) (lf 1116998273120665752) (lf 123709622493385) (lf 140203773386943)) (node (node (lf 8265006124671624773776) (lf 16643981329) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1144019871287689374) (lf 15101321433) (lf 3162395))) (node (node (node (lf 1679493) (lf 3457353) (lf 1679493) (lf 1679493)) (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (lf 1646665) (lf 130307900350669)) (node (node (lf 2080579607) (lf 3162491) (lf 2080579607) (lf 2080579607)) (lf 62126769446953) (lf 14966972615) (lf 9445818464107210014928)) (node (node (lf 10805813403) (lf 13422362631) (lf 10805813403) (lf 10805813403)) (lf 35738222026781) (lf 14967070875) (lf 9482770504547611443392)) (node (node (lf 55528357404707) (lf 136349643374616) (lf 55528357404707) (lf 55528357404707)) (lf 141300197728441) (lf 1892455) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 14631206964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1613893) (lf 128108608430249)) (node (node (lf 1695919) (lf 3277151) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 17047437438) (lf 7315267629) (lf 7315267629)) (lf 1663051) (lf 69826572574767)) (node (node (lf 1261021641035644936) (lf 10200743941) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 169328347742228) (lf 1744981) (lf 17249018073)) (node (node (lf 10805829787) (lf 17046757502) (lf 10805829787) (lf 10805829787)) (lf 12953559197) (lf 69825498701903) (lf 3260681))) (node (node (node (lf 188423) (lf 3178813) (lf 188423) (lf 188423)) (node (lf 783718705347707014) (lf 128655343566906) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907840344261) (lf 1925227)) (node (node (lf 10134659219) (lf 3408231) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 131957099724906) (lf 3288719403) (lf 3288719403)) (lf 5436448837) (lf 140203907735759)) (node (node (lf 6789122479188201341064) (lf 1785861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184565) (lf 14967038151) (lf 17181802684)) (node (node (lf 53328528777241) (lf 1785873) (lf 53328528777241) (lf 53328528777241)) (lf 8523341871) (lf 8265145767599913156766) (lf 3178773))) (node (node (node (lf 237585) (lf 3227973) (lf 237585) (lf 237585)) (node (lf 128104984289445) (lf 117661166649416) (lf 128104984289445) (lf 128104984289445)) (lf 56630687948871) (lf 62129722712109)) (node (node (lf 117108257235091) (lf 3441009) (lf 117108257235091) (lf 117108257235091)) (lf 16040452267) (lf 5302214727) (lf 62129856716849)) (node (node (lf 120407194820755) (lf 1187847) (lf 120407194820755) (lf 120407194820755)) (lf 4228341803) (lf 119311307448473) (lf 17249067233)) (node (node (lf 2617548835) (lf 92369177608216) (lf 2617548835) (lf 2617548835)) (lf 35738356260913) (lf 195720318328900) (lf 3490077))) (node (node (node (lf 918828892453732484) (lf 3342667) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380318609451) (lf 136353669906516) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12101424440460528091144) (lf 16175177957)) (node (node (lf 47830836371475) (lf 3277179) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783085) (lf 1712209) (lf 9445818464106941382832)) (node (node (lf 10805813397) (lf 14362001415) (lf 10805813397) (lf 10805813397)) (lf 35738221977629) (lf 1843419) (lf 3219847)) (node (node (lf 55528894308389) (lf 105564391079976) (lf 55528894308389) (lf 55528894308389)) (lf 141300197630113) (lf 1612349146650951718) (lf 3211559)))) (node (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 128654940913716) (lf 56627600613411) (lf 56627600613411)) (lf 55531042021443) (lf 136904835899593)) (node (node (lf 270353) (lf 3408225) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 131956428636256) (lf 11879686315) (lf 11879686315)) (lf 129206509478091) (lf 69826438291535)) (node (node (lf 84122774184073) (lf 12080021509) (lf 84122774184073) (lf 84122774184073)) (lf 103366442524836) (lf 186922681532436) (lf 141303956185305)) (node (node (lf 12819095707) (lf 12080021521) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 12913153249393488019486) (lf 3260685))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 109964048269376) (lf 1384489) (lf 1384489)) (lf 8412634141899923931268) (lf 13355938164705535279146)) (node (node (lf 1220629) (lf 3539303) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 139654083887216) (lf 3154468903) (lf 3154468903)) (lf 13758980293) (lf 131407411994799)) (node (node (lf 7969822190145161576584) (lf 15301640197) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288604825) (lf 119311441764553) (lf 69826438225983)) (node (node (lf 87046200935750735069642768) (lf 15301640209) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691405471) (lf 9371950412022486253726) (lf 3211543))) (node (node (node (lf 368669) (lf 3211591) (lf 368669) (lf 368669)) (node (lf 128104984289417) (lf 126457259802696) (lf 128104984289417) (lf 128104984289417)) (lf 113812943986883) (lf 62129722662957)) (node (node (lf 117110136316053) (lf 3252619) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715651750) (lf 7449862223) (lf 1657386792661942320)) (node (node (lf 981871590655615122) (lf 11274616839) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637226) (lf 136904298930329) (lf 17249018081)) (node (node (lf 11208532131) (lf 116558433779736) (lf 11208532131) (lf 11208532131)) (lf 1441187619047702576) (lf 130307766132933) (lf 3211553))) (node (node (node (lf 385055) (lf 3375445) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 125358687682646) (lf 129204227498147) (lf 129204227498147)) (lf 128106595147973) (lf 15906676941)) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766697) (lf 62127843418185) (lf 2040023)) (node (node (lf 1548445) (lf 15033491552) (lf 1548445) (lf 1548445)) (lf 106115557187757) (lf 1794253) (lf 3285391)) (node (node (lf 95119098552483) (lf 123156577386536) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933595480224) (lf 128108608413863) (lf 3424553))))) (node (node (node (node (node (lf 548899) (lf 3244331) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 136350717116456) (lf 125906229436579) (lf 125906229436579)) (lf 5033730115) (lf 128108608659657)) (node (node (lf 1433745) (lf 3539285) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 139652339056726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668971721) (lf 69826572574827)) (node (node (lf 963857191877664902) (lf 3539327) (lf 963857191877664902) (lf 963857191877664902)) (lf 8855234388183685070992) (lf 114912858317001) (lf 2039929)) (node (node (lf 6375612447) (lf 15704342535) (lf 6375612447) (lf 6375612447)) (lf 12685107381) (lf 1745101) (lf 3482023))) (node (node (node (lf 565253) (lf 3424567) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 109963645616186) (lf 56628003266595) (lf 56628003266595)) (lf 97926090784102505085681668) (lf 132506789159081)) (node (node (lf 1450129) (lf 3375461) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 131956697071716) (lf 12685025453) (lf 12685025453)) (lf 129207314800843) (lf 132507192090855)) (node (node (lf 101715631349909) (lf 12885991488) (lf 101715631349909) (lf 101715631349909)) (lf 4228177943) (lf 1761367) (lf 1040491)) (node (node (lf 8191210140627843104918) (lf 12886089792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592287) (lf 140202833862815) (lf 3244303))) (node (node (node (lf 79790579942186610048679940) (lf 3522881) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1333091880732508196) (lf 125357211287616) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 56629748359235) (lf 1071986469458493610)) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943850287122169894) (lf 15906513101) (lf 8855513644349823500462)) (node (node (lf 32437539397651) (lf 15704563818) (lf 32437539397651) (lf 32437539397651)) (lf 1116998273120764072) (lf 136903762043081) (lf 17114718431)) (node (node (lf 123708011454621) (lf 15704662122) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866527) (lf 1585320401457250336) (lf 3424537))) (node (node (node (lf 1679505) (lf 3375433) (lf 1679505) (lf 1679505)) (node (lf 8560118005452542083208) (lf 117661971955796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023060679) (lf 132507057873101)) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 13893198023) (lf 141303419347153)) (node (node (lf 4093911069) (lf 12483354682) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 9150593986187843141784) (lf 141303956250849)) (node (node (lf 29139809902627) (lf 126454038577176) (lf 29139809902627) (lf 29139809902627)) (lf 141300197744825) (lf 127558718357668) (lf 3522851)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (lf 13624713411) (lf 132506789404841)) (node (node (lf 1695879) (lf 3473751) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 15705260138) (lf 3020251173) (lf 3020251173)) (lf 8560262138234951729288) (lf 62129856897103)) (node (node (lf 18143619768329) (lf 1187845) (lf 18143619768329) (lf 18143619768329)) (lf 33538661720085) (lf 8265082710607389065360) (lf 3080313)) (node (node (lf 6375596055) (lf 16643981319) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 53332690001999) (lf 3178761))) (node (node (node (lf 1613957) (lf 3359035) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 123157785346106) (lf 96218610196643) (lf 96218610196643)) (lf 125907571876035) (lf 8855486620552901755048)) (node (node (lf 1812111379) (lf 3506533) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 131956831289446) (lf 15906349229) (lf 15906349229)) (lf 1053962173398221003) (lf 140203907735783)) (node (node (lf 119309428007061) (lf 14228168788) (lf 119309428007061) (lf 119309428007061)) (lf 170428463366166) (lf 188022327394326) (lf 2105581)) (node (node (lf 53328528793625) (lf 14228267092) (lf 53328528793625) (lf 53328528793625)) (lf 4228341807) (lf 140202699612367) (lf 3391763))) (node (node (node (lf 6198790635083801870468) (lf 3490115) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 136352327729216) (lf 128104447402149) (lf 128104447402149)) (lf 47834057990211) (lf 1941613)) (node (node (lf 83417800140907063963435012) (lf 3342703) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040468655) (lf 1695823) (lf 1974385)) (node (node (lf 102814874558611) (lf 16644087928) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 136904298930389) (lf 1153061708313116862)) (node (node (lf 8265006124671624741008) (lf 16644186232) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1144019871287591070) (lf 15101272273) (lf 3195163))) (node (node (node (lf 1417373) (lf 3490121) (lf 1417373) (lf 1417373)) (node (lf 25841543503907) (lf 126458065109076) (lf 25841543503907) (lf 25841543503907)) (lf 44535120453701) (lf 130307900350637)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (lf 91880723694654925561987088) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 10537361557) (lf 13422878792) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 14698504347) (lf 3162371)) (node (node (lf 55528894275619) (lf 139648178307096) (lf 55528894275619) (lf 55528894275619)) (lf 106115557105825) (lf 61029808136231) (lf 3309861)))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (lf 55530236715075) (lf 136905372803301)) (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 125359358771296) (lf 4094009381) (lf 4094009381)) (lf 1486230763086635074) (lf 69826438324327)) (node (node (lf 1261025489527685128) (lf 10201636888) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136010772) (lf 22817710148) (lf 17249018041)) (node (node (lf 10805829783) (lf 10201735192) (lf 10805829783) (lf 10805829783)) (lf 12685058221) (lf 69825498701855) (lf 3178765))) (node (node (node (lf 319495) (lf 3277117) (lf 319495) (lf 319495)) (node (lf 1035920284480454790) (lf 131953878499386) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125908377215173) (lf 7449976939)) (node (node (lf 10403094675) (lf 3424615) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 136355146301546) (lf 3288719399) (lf 3288719399)) (lf 7315529805) (lf 140203907735727)) (node (node (lf 7969714099905612644488) (lf 1785989) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 14430036119) (lf 2089087)) (node (node (lf 53330676293661) (lf 1786001) (lf 53330676293661) (lf 53330676293661)) (lf 8523341855) (lf 9371954918371161194654) (lf 3195157))) (node (node (node (lf 368657) (lf 3293509) (lf 368657) (lf 368657)) (node (lf 128105521160357) (lf 14631370824) (lf 128105521160357) (lf 128105521160357)) (lf 98530627489893313900199942) (lf 59930565189709)) (node (node (lf 117110136283283) (lf 3457393) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 6375989323) (lf 62129722499121)) (node (node (lf 120409073901723) (lf 1105937) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455803985946) (lf 136903762026649) (lf 17249067201)) (node (node (lf 2885984291) (lf 98966247473176) (lf 2885984291) (lf 2885984291)) (lf 35738356260897) (lf 195720318328868) (lf 3359007))) (node (node (node (lf 253969) (lf 3178833) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 139652204838996) (lf 102816082665643) (lf 102816082665643)) (lf 1477220814650114056) (lf 132507057823917)) (node (node (lf 5838659603) (lf 3309947) (lf 5838659603) (lf 5838659603)) (lf 132503030849709) (lf 53331750412361) (lf 9445818463007429755056)) (node (node (lf 1319069) (lf 14362402902) (lf 1319069) (lf 1319069)) (lf 11658630518499585654812) (lf 14698586317) (lf 3227907)) (node (node (lf 55528894341157) (lf 116559507521576) (lf 55528894341157) (lf 55528894341157)) (lf 7121298999747529801888) (lf 196819494158374) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 131953475846196) (lf 3154452519) (lf 3154452519)) (lf 46734412161093) (lf 136904835899561)) (node (node (lf 401425) (lf 3440993) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 136354475212896) (lf 11611234469) (lf 11611234469)) (lf 129206375243971) (lf 69826438291503)) (node (node (lf 119307280507029) (lf 12080685108) (lf 119307280507029) (lf 119307280507029)) (lf 103366442524820) (lf 14564368581) (lf 141303956185273)) (node (node (lf 14966579355) (lf 12080783412) (lf 14966579355) (lf 14966579355)) (lf 4362592315) (lf 12913288357932668928030) (lf 3293453))) (node (node (node (lf 1368199) (lf 3375425) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 116561118134336) (lf 26940786663461) (lf 26940786663461)) (lf 8412670172895966150788) (lf 131407546245323)) (node (node (lf 29138736029715) (lf 3391851) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 139654620758136) (lf 4228243499) (lf 4228243499)) (lf 1679563) (lf 140203773485263)) (node (node (lf 7969822190145161560200) (lf 15301910628) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184553) (lf 136903762043093) (lf 1720444884026638398)) (node (node (lf 87046201075363972919820304) (lf 15302008932) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200686117051) (lf 1843297) (lf 3227927))) (node (node (node (lf 630829) (lf 3227975) (lf 630829) (lf 630829)) (node (lf 128105521160329) (lf 128656283091016) (lf 128105521160329) (lf 128105521160329)) (lf 118210990497987) (lf 13429734148749316948012)) (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 14027448523) (lf 1657386792527724592)) (node (node (lf 981886983952629915) (lf 11275395112) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466222637210) (lf 136903761928345) (lf 17249018049)) (node (node (lf 11476967587) (lf 117657945423896) (lf 11476967587) (lf 11476967587)) (lf 1441187619047702560) (lf 130307766132901) (lf 3244321))) (node (node (node (lf 647199) (lf 3391829) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 126458199326806) (lf 129205167038635) (lf 129205167038635)) (lf 128107668906183) (lf 15906676909)) (node (node (lf 118207768879251) (lf 3408255) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833321) (lf 62128917192781) (lf 2089191)) (node (node (lf 1302559) (lf 15301640199) (lf 1302559) (lf 1302559)) (lf 106115557187741) (lf 1794205) (lf 3326211)) (node (node (lf 99517145063587) (lf 125355600674856) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933327044768) (lf 15503777959) (lf 3457321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 139649252048936) (lf 99517413531813) (lf 99517413531813)) (lf 5033746499) (lf 128108608659625)) (node (node (lf 1695889) (lf 3359063) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 15034171488) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560262142083443769540) (lf 62129856929871)) (node (node (lf 963857191810515078) (lf 1105925) (lf 963857191810515078) (lf 963857191810515078)) (lf 8855301943827497320592) (lf 132506252353743) (lf 3080313)) (node (node (lf 2080595991) (lf 15704580202) (lf 2080595991) (lf 2080595991)) (lf 12685107373) (lf 1745053) (lf 3514795))) (node (node (node (lf 1122437) (lf 3473719) (lf 1122437) (lf 1122437)) (node (lf 6912532515) (lf 116560715481146) (lf 6912532515) (lf 6912532515)) (lf 97926681079912863791333380) (lf 136904835670185)) (node (node (lf 1712273) (lf 3391845) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 136354743648356) (lf 15906250925) (lf 15906250925)) (lf 129207314768067) (lf 140203907735787)) (node (node (lf 119307817394325) (lf 13422362629) (lf 119307817394325) (lf 119307817394325)) (lf 20804255782) (lf 52232641372183) (lf 1040443)) (node (node (lf 1318945) (lf 13422362641) (lf 1318945) (lf 1318945)) (lf 8523358271) (lf 122610245099727) (lf 3260687))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333088032240467976) (lf 126456722931776) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 47834058006599) (lf 1071986469458493610)) (node (node (lf 46731190542357) (lf 3211631) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 1679557) (lf 9372026984762365821102)) (node (node (lf 1270031589472165906) (lf 16107044869) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1116998273120764056) (lf 119311441666201) (lf 17114718399)) (node (node (lf 123708011454617) (lf 16107044881) (lf 123708011454617) (lf 123708011454617)) (lf 864796144299262110) (lf 1585320401457250336) (lf 3490073))) (node (node (node (lf 1286277) (lf 3408201) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123400) (lf 14631469140) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211393151171) (lf 132507057873069)) (node (node (lf 1677910035) (lf 3506553) (lf 1677910035) (lf 1677910035)) (lf 62125695672361) (lf 14966972619) (lf 141303419314385)) (node (node (lf 4093878293) (lf 12885426183) (lf 4093878293) (lf 4093878293)) (lf 35738222026805) (lf 9150593986187708924056) (lf 141303956250817)) (node (node (lf 55528088969251) (lf 128653061865496) (lf 55528088969251) (lf 55528088969251)) (lf 106115691323553) (lf 129757741613220) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624729795) (lf 136904835915977)) (node (node (lf 1433759) (lf 3490135) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 16107913328) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769480) (lf 62129856897071)) (node (node (lf 18143619751945) (lf 1089553) (lf 18143619751945) (lf 18143619751945)) (lf 169328817643556) (lf 8855446076609906966672) (lf 3080313)) (node (node (lf 6375858207) (lf 16644104312) (lf 6375858207) (lf 6375858207)) (lf 12953559221) (lf 69825498701911) (lf 3211529))) (node (node (node (lf 1105927) (lf 3391803) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 125356808634426) (lf 127004935774371) (lf 127004935774371)) (lf 125907840311491) (lf 9150634525732254580904)) (node (node (lf 1812127763) (lf 3539301) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 136354877866086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1679437) (lf 132507192058063)) (node (node (lf 101715631349897) (lf 14362001413) (lf 101715631349897) (lf 101715631349897)) (lf 106115288703145) (lf 1540282755446259734) (lf 2105533)) (node (node (lf 53330676293663) (lf 14362001425) (lf 53330676293663) (lf 53330676293663)) (lf 4228341791) (lf 140202699612319) (lf 3490067))) (node (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 139650862661696) (lf 128104984289447) (lf 128104984289447)) (lf 56630151012419) (lf 62129722712165)) (node (node (lf 83418980732527781374738436) (lf 3375473) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745452199) (lf 5436465223) (lf 62129856946257)) (node (node (lf 120409073885339) (lf 17046683653) (lf 120409073885339) (lf 120409073885339)) (lf 4228358203) (lf 123709622493337) (lf 17249067257)) (node (node (lf 8265006124671490523280) (lf 17046683665) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1144019321196232862) (lf 1876069) (lf 3244315))) (node (node (node (lf 1679517) (lf 3162443) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 128657088397396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 40136939708425) (lf 15906726093)) (node (node (lf 5838675991) (lf 3195259) (lf 5838675991) (lf 5838675991)) (lf 91882494582086001678942224) (lf 16040845519) (lf 8892402629997261095088)) (node (node (lf 12684861595) (lf 14227767303) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 122060489179290) (lf 3187075)) (node (node (lf 29140078370853) (lf 98967321215016) (lf 29140078370853) (lf 29140078370853)) (lf 141300197728433) (lf 196819964190790) (lf 3326245)))) (node (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 25841275035683) (lf 125356405981236) (lf 25841275035683) (lf 25841275035683)) (lf 46734412128323) (lf 132506789388489)) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 126458870415456) (lf 7315234853) (lf 7315234853)) (lf 1486246156383649867) (lf 61030076833871)) (node (node (lf 1261025489527668744) (lf 11274616837) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136010772) (lf 22817710100) (lf 16712016057)) (node (node (lf 12819112095) (lf 11274616849) (lf 12819112095) (lf 12819112095)) (lf 12685058205) (lf 69825364418639) (lf 3195149))) (node (node (node (lf 581639) (lf 3309885) (lf 581639) (lf 581639)) (node (lf 1035923583082487942) (lf 136351925076026) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125908377247941) (lf 7449960523)) (node (node (lf 10403111059) (lf 3457383) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 139653681234026) (lf 4228259887) (lf 4228259887)) (lf 7315497029) (lf 140203773485287)) (node (node (lf 7969822190145161576596) (lf 15033171973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280873) (lf 999917878962077846) (lf 8523735135)) (node (node (lf 53330676293657) (lf 15033171985) (lf 53330676293657) (lf 53330676293657)) (lf 96114251527134608856825886) (lf 9371954918371161129118) (lf 3227925))) (node (node (node (lf 630801) (lf 3342661) (lf 630801) (lf 630801)) (node (lf 128104447385737) (lf 123158724870216) (lf 128104447385737) (lf 128104447385737)) (lf 98531217785703672605851654) (lf 59930565189677)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 6375989319) (lf 1657386792662171728)) (node (node (lf 120409073868947) (lf 1187975) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559979) (lf 136904298930377) (lf 141304358772929)) (node (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (lf 35738356162593) (lf 195719848296484) (lf 3490079))) (node (node (node (lf 385041) (lf 3211601) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 14631485526) (lf 129204361732267) (lf 129204361732267)) (lf 1477224663142154248) (lf 16175177933)) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (lf 106114751783081) (lf 62128917192783) (lf 2089209)) (node (node (lf 12684861589) (lf 1785863) (lf 12684861589) (lf 12684861589)) (lf 11658617006051033448476) (lf 1794261) (lf 3252619)) (node (node (lf 88253503491431971867082756) (lf 117659019165736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9445602264933595545776) (lf 1612349146650951718) (lf 3309863)))) (node (node (node (node (lf 73733) (lf 3522869) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 136351522422836) (lf 56628003282983) (lf 56628003282983)) (lf 55530505183301) (lf 128108474212521)) (node (node (lf 663569) (lf 3473761) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 139653010145376) (lf 12684992683) (lf 12684992683)) (lf 129207314784459) (lf 110620845065368920025317422)) (node (node (lf 119307817394327) (lf 12482723845) (lf 119307817394327) (lf 119307817394327)) (lf 101167217803412) (lf 14564368533) (lf 141303956054201)) (node (node (lf 12819095703) (lf 12482723857) (lf 12819095703) (lf 12819095703)) (lf 35738356244511) (lf 12913288357382309134366) (lf 3326221))) (node (node (node (lf 1630343) (lf 3408193) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 117660629778496) (lf 22542605918217) (lf 22542605918217)) (lf 8412670172896167501956) (lf 131407411765419)) (node (node (lf 46730922074131) (lf 3441003) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 15906480331) (lf 140203773485231)) (node (node (lf 1269787) (lf 15435874309) (lf 1269787) (lf 1269787)) (lf 136902151184537) (lf 119311441764505) (lf 17249067247)) (node (node (lf 106113677910169) (lf 15435874321) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117039) (lf 53332689952801) (lf 3277079))) (node (node (node (lf 9887797121271134814212) (lf 3260743) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 131954818023496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007083520195) (lf 13429720636300764741676)) (node (node (lf 6641530511650192507012) (lf 3408249) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416622121) (lf 14027448519) (lf 141303419363561)) (node (node (lf 981886983818403986) (lf 12080021511) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844155546) (lf 9150593986187843240136) (lf 17248952545)) (node (node (lf 11476983971) (lf 14630977560) (lf 11476983971) (lf 11476983971)) (lf 1441187619047604256) (lf 128108474179749) (lf 3277089))) (node (node (node (lf 647215) (lf 3424597) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 128657222615126) (lf 129205167055019) (lf 129205167055019)) (lf 128107132035269) (lf 8855504637150434525356)) (node (node (lf 118208171548823) (lf 3441023) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607917) (lf 62128917192777) (lf 2089175)) (node (node (lf 2214846491) (lf 15301927012) (lf 2214846491) (lf 2214846491)) (lf 12953559227) (lf 1843413) (lf 3350935)) (node (node (lf 125905424130211) (lf 126455112319016) (lf 125905424130211) (lf 125905424130211)) (lf 9445602263833815416992) (lf 1071984270166769830) (lf 3522857))))))
set_option maxRecDepth 524288 in
private def p2156231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc3c28827065530862f580a7014a0284043808512ae1894379826309161a0410a84410be622c43c588dd0e1a27342a28c1f847200642344c1d8ae626d260dc367061d1ab605380a50ea21ab260cc64f1819305e2d489b4982b1e5402f4c13877a0fea608c55d132a303e0648516981b10842e94c0b96a2174a5b5cb6b0ba52b9e3b78ae68b4316844da4c09889614a2603c707180b0324600cc0111cd300e37a89c898032db428b4bff81920c425fec48b135121be476886e97f7103425d843c97f31d845fb858516e12fde399858717352dc61c98b7097eb131426085e097e716045c087330b062dc25f8c4bd09512fbe2658bed8b0601ca5f5c4c708712fa6263843c97cf2f845f2c67d15f52f8e5f0867915f52f86399839115f52f7e1c7831c979b05d45cd4bad86020fda116c22d04c92dfe5bf892a90d7235c4354b8585720f7a5bfc70b17162cae5b088de91570aa4039471392962f04489802300421c4c37d86f90dee24bc49f894f0e4e1c9448f89431656246c1898815103620743c587850f0e22c44558883175a2dfc3918bcd17b2251c493868b17912dfe19f834112462dfc48b4b2b921a007419c83850e660c740bc8ac88e27252c5e08913004a008c010875d12461d6c49b86fb0df21bdc3898715125e24fc4a783a70b1e1d644a3868b0e7a23e43c5881510f60c4c48d8b2b17092f765b0851a97b71e2c443852897b3186c5de4b7f84420e9c5bf4bad8aaa2eb25ebc8fb11492ce659c852897ab238c4454bd395e614a25e8c8fb110d2cae486801d01b62cac18e82a9063d2f3e59688a4979b18545de4bcb8f4e232441c47ab872e0e543d54bc9889617ba5e0cbc11296009401089330e16237c3c0887d0a3215dc4954bc7804600845b747ab8cee01ca3bfc37906351dee040877f0f55166e3d3877b1126166a5e0c0ef17812f1636985c6978722c447d886497831bec4974bbf8b16170a5decbb512752eee43e88f711352ee627f858b0b8d1ffe3c487fe8ff7238c3fd4bb78b261cf25dac0250046175a5d9c4350bc12e6e33b8b9a97631a2c2f74baf889617d25d6cb8b12552eae34585f097532d6c44c4ba785aa02525d2c78311392e8e22085ee97432e7c41f483390660dd25cfc8f7102d2e7647b88a6973719e40394b9991ce2e5e45187c6907b208447d883c972b1e0c47047cb91da1f2a5c9c36507b92e464208b8f8f06238438447cd91e21f325c6c38506b92e2e01280210a312e264728b87963217c25c2c51912551ff63c287fc9707169c252856e970319f40394b7f80460084189832716fb2b5c40a4b7b914e17c43c088b2967f2cfc1234b7995a620825bbcb33061d207e3c4881e96eb146443e8b738f02237c3854b71872201ca5b7c70d11be23dc40b831296db1e1c4414b6b8a322da645588d711012d9e189888316cb228c40e4b6390ce2d8647b887c96bf2c1440d4b5d865e082c1304b5b91f623e25acc70f0bde2d5e59688dc96ab00940118b538bae2d46590870c969f23845a6c8e311a52d2e22485ee969321ac46b88e4968f2b4c47c4b458f1620b259fcb3f0ff92d0e011802106252d0621a849090db1e1c4364b3f8f0a23943874b3d8cd21cca59dc4530a52136c2f74b399116238c47f4b378f4a2cd646d885c8d5b1ab43794b338e1a2c7e58f881696630e3c1ff4b2f871e1cca596c8fb11612cae291831d02f62ca62638072964f10842eb4b258bca178c264867500e51fe645888fb0ff12c2613a835e95e3104c28a4ac795e22a64543857b137224e42be8073070e15dc3928a9f12f62c24563835b06ba0a8413c815700361ccc3a7875115362a7453486fd152e1c1c34188dd11be1e2c3c088b110fa17bc591c5150882104c2084ac796122bc454c8a870af626e449c857d00e60e1c2bb8a690e4a2a7c4bd83c50786025457c87470dee1bf43a08a9d152e1ccc326867d0cf22a5454d870d0d06237446f88e10f161e043c188b1114e234c5634b21914e2c7e47b88de963b03dc07a8b169637209c58cc8d7116d2c5e113822915872b0c0034b158f420202589c3590add2c265788a99150e15ec4dc89390afa01cc1c38725153e15b41b082a116112c4605d8516961f078c2f34b0d87460202585c0bb06252c26399874106b92c1e1dd835c960b1e144554b0381de0ca2580c4210a292bfe110832695e72bcc4434afd8e7e1cca578caf104fa2a1c4dc893915f715ec2be807295f316bc2d6809495ef1e0440b831095e71e2c43d4ae1800e07d45704af195e226e449c8a8715ee0d841c48af295ef192457ac57d15912bc64dc893915e205bc5798ac90c9112fe321864b055a12fc0394af195e224e44bd89b906b6066c57a86430c9612fc57b801b150e053c2528073012a0aac16a81e095ef129c5434af5833626e44bd893905b202542748649150e053c5644af3937224e45438387093e01ca578c157150d2bbe3d18aed80be2bae3b9879695d31a0c2f84ae78eda001a572c4a70c912b8e0038ae180be1db456fc8ed0f292b763868adb864e2b6646e8ad791f62082567cacf0f412b564438ad38f162b4646e8706959f23b443a4acd8f16112c565c8b10bdd2b26338866f00e52b1e2e986d709e613c4563842114ad2b1e22084630bde2a5a562c45b09421042561c0810ee223c43d14ac18f46020255fc40d0c81) (ReplayFast.packedGroup 6 0x78c190853d139a090c23689990e1a239c3c387c711ba1e2c410823e9807107c2e94bbf882a110c23a471f8a8a14f44e6824308da26640f9899d03c61c7c4ca870d11ba239c3c5878710421f1c5df8323047f02ec077832b047e044a5dfc545048614f44e6846d1332078c0f9899d0e3e265438688dd0f1620841c78385134a26845a6c0ef15bf0e74194471f81b60c7a2a2c46d133207cc4ce887d03c626b42a28b11063d15164e2887d08da26640f881e703e6267445389ad03c615344ca86550a8a14522a6c12d0a99090e453887d1362090c29f871f135a2b662e885148487078c453846d133207cc0f881e70a7a26c41218adf135a26544e6887d138a021c032806112222b640708017015202d42558bbf169a26e25dfc65512a6243404b870d11c21e0c44e85150836001c3b6876f0f2a017c0d989b5177e15ba5a6c541160226a256cc9b108da26640f9899d0a7a090c0f18ad895bf26741a5838f18512b66190838f06951f1611085f48e3f151c29f89a9181a26b2121c46d133214f44e681f3133a21f40f18243132a151c29f89a9135a108438f87c18176146238fc0a3014204cc19180e5071e0e144d289a1073a1ab63868ad90651090e23689990a7a27340f9899d10fa078c121853913720c6c1b2838f070a26944d081b70e1e23843c1839d10820f72121c1f3133a078c4d6831b06ca0e3c4d286ad0485195632a85618846174a121c243137215044d484210a35090e0db870f11c2239c3c1878710821f1c1f08243022d14f6236899903e62674453887d03c614f42b0871f185d1c8641088fb0f811c7e28c86ad81760c7a2b0c9c50e3e1c842e980a7014a19343278c028a7b11b44cc81e703e221f429e89a90aa215744d689950846151620d85450a2d15362b083208a8b254c4868097017e031c571453d8a7a26c4236899903e626740f18421135a15342aa89b9132a010c2a289c90f8a1c8419989a501de06dc08a87c10f162084195832904420e9c4e086ad13a11f162f989c48a8b11b44cc8421135a15544ca80430a9a26e429e89b10ba207cc4ce81e3138a13fc2a285f3863615861c285608a8b0ccc2a281b71349158639489a08a8b0ccc4d280ef05d6045436e8b4d0f8911b60f189c5014a02842f989c108da2734308826304d208541a08c3b1392193c56f84130a7a15844d8453d8a8a14f44d48421135915864ca80a701421494077832b10521e1c4da888f0a5a15cc2bb84410916158256fc8a70ba511b62f989c108da27144538adf188230e44e44c458ec21bd2620c64f0ba52b7e30685d30c9e2722236c5f3138a31044e489c10e0211b23fac0070fe61fc647887708fab13fc2e0446d88da26e438388e10f06234c46e878b0faa174438289c10476078c4a9890d014a028404b89b115be08540e9826304be184c4d48565083e105427f833b0dba1b5c4d2828f05721a1c11587f10fe61fd43b787730eee1e543b887a500be001c04081b501ea05042c883a503212b7e4d881e30ba21c1c46e878b10420cac077899501ca23843c188d30e0a205c1938adf067626941d38c438dfa274261ac1b515df2bbc0404adf873626e405280a3014209a40998613017626a42af84ff01b61b744ce831106ca0f4c1fa89a488db1c1c47387870f8e23843c188d311ba1e2c44388210ba2270411d88a7186a184c4d48c0d083e26b42a78539132a26c4077832b01de254c486809703a614b4236846f0dba1b5c0898115051e0ae40b1822b00be2b7c3f84c358826078c05380a50142098c10a8c34988317cc4e0860d187530d661a8421135215642a0848b132a26c461fc441187b03bc2964c3b938a30e63568c32986f0a5414783e0986b26b42a78539132a26c460fc0ef065517ce4e285f31392193c3418c1e97872f0c2384c1f914e078c2e98c1f139a1c1c46e88e10f161e0c45888d30be21b640e9828f1869307e20985eb183e26a421089ad0a7a15344d889b9089613fc36b88cf159723ec5654c1f814e02940508087010a255c2a2862704c6307c2454c35847621f44a9890d012e1c1c46e88e10f161e0c41088b111a617c42f786d70db2100c259846d099e30d43b987710f2e2144003805f084a030428b4c35856a254c04b87a3101a216c04082ed08aa30b61d280f7065117ce4e28c2d0be530ce39289d0985b1c946164c31835e0e941ef4c2d8ea227422f9c5f30ba230b2617cc2b135930b643e8c23185715dc4da4c25818a0c42611c5151359308606485188be7229c2f985d295a72b4c45845f3938a078c2098c21135210844d685f3139a0294050870d11ba1e2c4588c2304be08542f885f50d2a112c61589d0984727140f18413184226a421089ad0be6273438688e70f0e1f1c46e878b1162221c410841518461a544e88c250bea112c615c6ff1361309e1b383dc984b1a5c0f18c2b0736309c19d8995184a0ca2615c5ed0d2a274434b868112a6243404b874d0dfe162c4d88b1d0a5d309e042808307360f1c613899d070a30a628f8320984f254c486809706160d1c194853f163a26c2611c5ef0be2112c2378449136214e429f89b9132a309408a8c23036e267419789a4984b254c486809701ce03ac58b4c2392a6243404b8329022a044c0c180bd162d17ce05380a5014214f42aa862313622654379826308961a0410a85f3116e)) (q (ReplayFast.packedGroup 6 0x15cc4dc8577135a1c2c47088e311fe239446b88b711be23dc43e89c112a6025c4868761048631c663886ad0e7a16542c985ef0be2145c28a840301562c5a415c847105532be4da85770d9a26d44a98097010a243404389ad0ae626e438086ff13821b244e887070d16237c47288e111ba23dc46b88e311f621f445b88ff10421c944e28caf0e7a16542c985ef0be2145428b8403162e02ac1944caf936a0e6c1d883a713422694121837f0e5a32ba658c33b07e932be320856d06b932b605b835c88db11b44d04cab8d062712654c1b70b91329e0f98312994b14a42f78b191119328e05380a112ae021c2478491085611a2638c0a7014a1a0434a86f10cc627122ddc0a7014a02140438c710b761bd2121c0a50146090a5a0c0a701422d02650c8d711a9327e27f8470993b1c1c64dcb2b0a2931ee63d8528993319cc05380a50eb2185437a4b6591062d941884c9781de311c1d38c6506512cc605280a306662cc264ac0ef0192145c1948ad710f5324e30385e099230ca458e83268f4b1e940404c8f81de112c2964c8d8c021782645c6730f112ea65d485c2990f1724450c8a3114130a600b815718511e2e24489a888db1d3c23647818826174a236c751139a1cbc05380a1010e02144ab806313921bfc37e835b136227044da8c87138a0a14341801903ba11a43968577135a1c1c46e88df0f161e04458887d114e2f2428a89a90826179c24489bd08da322632785d4990f1cbc1ae873f136a15b4642c72d0c81320e2fa8b1d0a59320607283288f0b22343c288b70be931f632685e298f72f4444c4c77916e1e144138326982f08841954105982e041404380830aee15fc2d948cf91f6233a60bcc17020a021c04185770afe16da58ac6830bdd1dbe3b78229162930ce1b288448f0702ec3c14bd786960c7a3c1c4130a45168e0f985d48b432f5c410410580ca018408285a10b4616a42c445a1820a26b42c5806500c227442d085890ad21e0c4e48c3318ee198c05380a518f61bc43408c7d134a31fc47c878b114a237438389cd0c42188c30a8733135226644de838f0842317c4ce4c7f814a028c121873c98fb029405386630de21a0463e878b11f231ca63ec8dd0e0e31ba63dcc7718f3198c36f864098ef198c05380a518e21a0437a87590ec227344d28c75968e31ce1d3873c98e3029c05286f30e5a1bba3c1c5a1020a26e44e889ad0b161e0c637c6fb13992c3605380a100ca2444244848f08262c3430d88b1137a10f43c58abf114a31b632685d298d71454596887a8f071c1c5d2852512a6025c46e88df11c21e2c3c08783116223e443e889d0a2a170427b870113821a2c39e85f10bde0afc1da840308aa2cde59b8080974b1f545d2870698b70ce41998c5b13292c8e0648312961b189c2a689988b43168408248b591c620923bbc8ff0ee3238c45a46cb83e60c3c5af8b268b77198c3654105810e020c08285bb0b7104164d689b10b16021c0418957122216ec4dc85b3020a15a42b586f70dfa1d244e6855f0ac627043b8870b11ba237c591878b0f02221c43e852b0a2e039405d87770172074400d4777861604244a9890d11ba237c470878b0f021e0c443887d113a14ac29485150a2e02ac20180070eda1dbc3d980cd0ee7058c2e14771821227342c58953121a028c050809712ae244438588dd11be2c8c3c587811042221c43e852b0a52145428b80e5015603dc2018453017604cc58b80b9064e006c0e88777000e26843b8835d0ee60dfc3d18b0d13492c8e46e88df0f161e04443887d164614a2416c2270be11dde4ce8953121a029c050809711ba237c470878b0f021e0c410882d110e21f4420889d0a5614a428a8517015603dc22084030826032c003848b0eda1dd43b787770fb21f3c402814718d60f440dc85c298d726744d28345073a0d9c3128613064e0f6c1aa89c9138208a439482e904e131a622584ff0a52221c3c588990b81319e6238b4d18cb223c451882895e721f43c0889b0b85172e22584210a522bcc28a45bb8b9604164d689b10b762734082858b18ca2654624c70b18922372632c0a3014204d4631c0bb180131860db870b0b862e965d288e08b77021c04186f70b7215cc2dd4bd397a6145a62fc1f30bad317607781b70a56221c3c588990b8531560648c550a2d316e4d28787836e170a082c58b0106255c62d89cd020a03944d880a30142020c4ab8107016604f41a0899918ba20a43c3888f0a55317619582210df2270262dc0e51362316656a852a98af2f4446e4c55989221ea626cc4d0621314e05380a50d4e198c3784c518dee30ca627c2eb0db131365e88814989711042454c498f16221c623c0ef0a552d465a88b26980330043834c3b8f0221f428b4c398e1e2c842ea4c3398662712614c4ab0add211632687328f131d4439945f38f1221122a2c6950bdd08fe4e281e3047e1e04459846d139a30a42a2899903e617cc4ce4c2988da1c644e64b73870a0c8238fc0ef1329184637886810a9b08842f84545814a028412f8269042a188c30889c915d2270229ec4ff0db911b65b9823e84870e6c1d883fb06fe268211fc46d133207cc4ce823f04860e3c4d24243938a11b44cc853d0e3e090c1e8834a848707cc4ce81e30a9908fe23689990a8a07cc4ce81e3047e265406d8320847f11b44cc81f3133a) (q (ReplayFast.packedGroup 6 0x336e37f8a6499b31c1c66bc8df11ca23dc46b88a711aa22dc2ea86d90be2078c16e8cd5842a097a669c6fb14c933460c9816b0391333e02581c70ab204ea666c6d903c60b7412f4ccb8dae233e46788b09993128c2084cc791ba23ec4438cc58b1e14aa661c42d091912fe21985e082df0d8c1ad816f097d33061bc83f4997f0204369878c99730bb404086d31015320e22a8c7f901621664768858879708f42ea406f80de01b433f43c98796023c1e44c7b8b0e16140394bed8b022fb2638c58d0b8e314e267852898a301bc0388398987f1c24608cb570be92e9e18f831b02ee0382262c4c50a192d7e1ce8326961b07fc2f14ad5807a2e9a43ec029005a148a42ec97901291f762928c6e8f571ca453f461183e618442d147a3931e02523cbc6f70dfe2a0a3cac729144d1dbe546876d8e5228aa369c8ed0f4118465af830e8b771034255446d8e5228ba136c93d0f56285a082c9bd020a01944e689b50ae631bc2bb89ad0a4a029c0508707193a09b446e8413084226542b188fb135212244438c3e84db270463789b50aee26b40328573137227343838c9d11be238446e84130846108420d88f711c623ec43e8817113a221c28b826d0b1e310a136c9a9021227044a980a70142025c48685290a5617042e184410156133c0c081630916115c309885b10ba266447888db0f2e1ed43ee805f019a06e4121c1ef047f0dc4187410598de26d42bb89ad00ca27344de8953012e24340828707193a239446e841b11ae23ec2dd410580ca273456a8c6f088226d42bb80650a4a15cc4e689b9161a157c2b189bd135a029c05280a1048626943838c9d11be2394209842311ee235c24588a710fa22dc28b826d13a204143a88c530c4a08fc4cc85d50c9a1842082cc6f00ca26d42b989b90aee14944d689cd161a158c2af8441048626944de8c9d08460284053841309161c1c46f88f710fa145c13689d111ba23ec41088e111c6227447288d7116e229c22884530bd6272431581050a56164423685f10da61db44a98097121a0cd44ce80c3162d1db610a8953014a028404b890d04be078c2ea865b00be1dbc3ca46d392a6025c48680c1162d11b638388e111c6227442088e511ae235446f88f7114e254c04b890d0d1e02043d188f10f2e11b42e486cf0da6175461b805f02ce0f82236c097121a16fc0da805f0cb60ba436e4105936a15cc4dc8c6f08a2114c0828953012e243429380ab0b8606bc58b85f1064e1a041cd839d08da1d32136c9cd137a1c1c47088e3113a239446b88b711be23dc3f1845108a604244a98097121a163c29585c10b8602ac0d781b504da27243458b1d0be109b62358953012e243436686250a06266443a887711da23c43b687a10f2e1ed4003808100be033410d81ed04da0762121c9b50aee019463785250ae627344dc8b0d0abe158c2f589ad014e028c0508c1113a2163c3838c9d0a56237c20980e511ee122c43e8517017604cc19d82430c5530464de89cd0bd6029c05280a301421d5438688df11ba23dc47d88a710fa205c41085171822145405d8413091618ac19d83fd190204ca608c75518a608fc2ea864d0f120d941c7830f13392ff628a8b690bad2c364de89ad12a6025c4868707193a239446e84130836235c47d878b0b7722dc4438b3b190501962dd89c90df227045fe89bd00ca31bc4da8577135a15cc4dc8085010e1bdc4e886c90b1e1a2c2e58ca5135211043928b0d13892ff603285bb18de26d42b989b90df2270429280a70142255c0438cb91352112c37b89d118e2163c63d40658dee01925b1cc770bed222e210847116c6145243fc65b0ba91c6e0db83dc80cb31bc37c89b50ae626e42bb89ad0b7631444e480851222021c03289d10d92163c608872d0eba1c6c4d28c7f11fe23e45fe88e311f6104c55f843910fe222c44c851b0aba14ac2e1810b132931fe37c89c10b76272434589b50ae626e46378c5b8b1e31ca608c6f9138216ec4e489d10d1626d42b989b918de163c2bb89ad18b626945988c7f1822267262dcc6f136a15dc4d68573137216ec62d899d197e304647f88f911c623ec43f8899182231c44d44cbf98de1be44e089b50ae626e42dd89d10b1e272465ec68b18e5316e63786f9138226d42bb89ad13a216ec2b989b90b1e27243458c730146028447f88f911c623ec43f888b1132145c29585c318b602ec08580e50266265264cc10b0a2d16ee37b89b50aee26b464c89bd0eb231bc2b989b90df227044e885bb0b1e18842e589a899770bac36e478b814e0284220844b0f1532e630d8491091e10b42344bfd814e028447f88f911c623ec44588990a521f542208bfc996f238c43f4c71939227442c787d49153238c45448838bc2178c20981e30a2a220c451881d061d31be4d88c7118dd32d639289c490d3238c4344c8187363202659c6950a9931c64d886ff13a232bc4e489b5010a020c2b98577137226b438089c10e16237c47088dd11ee238c47d887d11fe208412189a5079a0e9c39289c50cc631c43978329136a32cc34086410ada0d7439389a09967254c04b891112ae243439e87270b2a164c28b8327134202ac1ae835b162e055c1408401003531c64e88243134a0e9c4da8573137215dc4d6870b11c2238c47f88e511ae22dc46f88f710fa27044a98097121a31c2121c9d1136a) (ReplayFast.packedGroup 6 0x2fca57ccbb1175633d411485d308062be2641c37f173607141fd4c7d84760f44235816b067a29cc19d89db065e283c5758b8914ea336434086950d1629bc53883010c4a2f2e33186ec97130d344d5892b12de1cd44438cdb01de1c3447288dd11ce235c47d88a3116e20843e3832b06520afc37e8a6d105a17bc22984511712060c5e54b89822a044402480bd0f1e1fc63f8800696fb33941fd4af987a226ac4958cf50baa174c0fa86d90dae0bb42598813084a215644a8854910f1a043a686ff0dfa162c5328a6d01de1c3446e88fb1042221c19585ed0a5d2bae0b5833d0676276c678816b07d6299437f835b19be29d2429cb890e111e06176805f15d62032372c8db10a50b5e5d5822905ae2ec22feca67135a24b43278a6f19ba0d6a2abc2b7056a0c9a16bc5d50ba61b6436b81f508060bb427b8c8282d726b449686e50bfa187c6698a0f15f2155c17d878114e61c3446f88f7102e05ac1b2837d061e01cc0f184330bc905ae16b8af913b603bc2fe86e50c3e155c17d878114e61c3446e88fb10420cac10a82f7135a24b41fc835d06b6069c0b58c7d00e6099421981ff0bc219ac1424781935a1e022abc5fd19a6283c57c89db05ae03bc30f86e5135a24b41fb83fd06ca0df41bd81a700e610cc5be8c7d14e61c8c2ab85e10bca33440e4866b03fe0d8c047828498fb1c345cc8ce095f317f46698a0f0c3e1b944d6892d00963354539870d11be23dc40b8af905ee0bec63e8073086617842f2866b03c607fc142830f06ca0d6a63ec37d03860fe257cc3f719c609a22fec6e505ae17f44ed80ef18fa29cc38688df11ee205c46e88fb1042239c45187c7195a0c045388cf505ee0b7444388e511ae235436c8af914ea14ac39d832890a323c44284cad87ee0ff41b28379034e32b45074c7d8bfa1b944d686270f031c8c2ab837f19ca0fe22feca6b0dca012c66a8a7318fa0b7418082f714e233d467e870719ae237c47288f711ae229c46a86dd09e617540f182650bfa1e042454cd794da25c44d6892d0e0e335c46f86810d0623dc53788a702de175414081e30472099267ec2d70a4a1b9466a8c7d060229c467a82f705ba29cc30987030e1a239446b88d50db22be64b889ad0d022be43a64cf58c9a33b61bf873298fb1b9466a8a7300960b5c1e8834d135625bc1fb836506f231f45074cd58c4e15743914cad861e0cac67081e319a931f638388df11ca237447b88d711f6205c45b8821061e078c134825f0c26189410a8a6d14e20cac5d5832701ee33b2407cc7d0db11b9640783f305ae1d7465686e5199e33d267dc1dd0425333e02581328dcb203c1f7835b06ba0bec17b82d70eba14944b889ad125a02d40b680e300e61dfc0fe82850dca10a424e841108be1d54381480f901e0b5c3ae8a73195a1c1c47088e3113a333c534875514ea163c534837f07ea33e60d385c299ef077c1ad4cf593b633c60778cf0987f26b44968c3e8dcb1b9400d4cf38096157409d4ce781de339a57ccaf914cd2df6134826703c608541878b7d06553386020804b13b603bc08a4cad85ae14944b88cf307de32b4670810699e725c416b852506fe0fd46568195020d33c66738ce98eaa29d2673c76314e629a42c78c5885af299416b8cd98e0229b2322c21506550b5e53282d70c8a1bec5398ce7135a24b466c861f19a6283c37d8a730e12237c47b881719d2203a677c72514dd33b62f88ceb8d1a1a3c5e5c08117960eda674c547009604e409d80bb07e60c4c0f182688c8b299432286fb14e6339e37f8a7519ce29c4180837f07ed339e345870911ca235c46a837f07ee0b7442286d899cb33441ae46458c8a3392567c503159e0202672c9ad125a3364407c9ad06fe1d8c4074cd985f630fe57d8a6696170a041ad480f86ba33441fa464594d60b5c5328547009604ec0df86450a8e012c09d83f30df629cc407862504ce09a410a81e30e1230fc46f844111ee123445384130bad203e2a3804b02761bec53983f307a226ac4958a710eaa29d4384868b08d608ec46f88e519ae23dc46b86590cb6229c46a88b717562ec410a82290882097c0f185d70826100c212848910a613cc46d86db101e0bb2372c0b506b90b5e5328971135a24b407282d70df629cc372870911ba23ec410832b042a2c2c66c4ce386ca330e0f1830e9617187c07f8547009603f4133826505ee07fc04a801b08c2330a372c61f0df629cc6698a0f01ca2c2c38488df11ba23dc47d881710420cac10a86e512e232b40808ce183320d72585ccd3141e187c2a3804b0df629cc38488df11ba23dc47d881710420cac10a826704ca0fcc0f18b0b02791b961b283ef0dc9334e105877e85af25c416b8cd319b30dfc1fc8cad032a0402669c2d714ca03fc322c04b0a8e25c44d6892d06fe0fdc1fc82f705f6070c04a807308c21414244842917d10b5e66d82d70c8922c63b08a708dcb0c3c0f182608c8b29d41bf8cad12e204040cc8cdf06bd0b5e5358cdb14ea17ac5328971125a151c02580fd19a629c4180862504d2099c0f1821503b6006c11c845d059e0b5c246848f08262fec37285d70c8a229453788fb0d2a22c42f84cd394ca03f402580ff14d6334c5398cdb14ea26b4496837f06b60d7466c864f14de05c413e8afb02b533663458cd899bf26b4496872514de299c66ec27d15f5)))) (q (q (ReplayFast.packedGroup 6 0x228c0c84169914605a23cfc8a30f3d1f8e451888e858b235c162472b91e61caa3f0c8ef0e551f5e475872a8fa723d43954409909210223d8c84b08111ebe4268408858b202416241d98fc607623d6c7e503b11ea63f081d883231f5c0c841698fa605a2058c7ad01611e9e3d880b08f3f1ebc05840818f5202023cdc7a70101017e3cf805e8f331e6402f477d8f36017a003c77d000d1de63bc80068eeb1dd40034be98d1633aa58ec03316392c5e01a8b1684a3028c1284be38ec22f8a136c67304d92f363418bc897130d0466a4b7d868233ca07cc03301f10bbe04e82ee8373026c0dc41bb813606ea067c021019d0bb604e82ec83ef008c0fb41f9804607e2115c0350455115601b845488b300dc22c4457806e115a213c025084d109601284248a03027c2804047803e011a022c01f0089140e04f85028093007c02440cd80420332598c29d19f52bd63ae8cec91f30ccc3bf42d7814a0b5a470c32f19a523563ae8b30898b029c26248b7805a2faa234c02d17d100fe01f846880a300e40284511814e1442286c0a70a19143e053850e81bf00a406f40e180520382071c02901c50c160528304860702941814309814a0c220e6c0a30399013601c804c839f028c0e7404f8072013a0e4c0a30391040601d8100820700ec0814237807a08da119c03d0465041e01d8106887300b421c41cb8146072a11ac03d046908e601e8238887b00b421e443b805a10ea21fc02d087d084e0158212842300ac108420f8056083a453c0a319a116ee25d85ba904b00b45fd430783fa081c14242d785360c1a062c0c5135a24b416b882507ca3372412c2d7060226b4496876119ad2086025813a85af209453980c5077a29d44b889ad07720eec04a839b05ae235419d83e313b61ccc32688210e02299407786ac904329c426689ab125625bc5368bcd0d161c2453588df11ca238446e88f711ae238c47d88a7116e23fc41085d317622eac39e83290806337a46ac2d7104a29cc06283bd14ea25c44d683b9077602541bf873315ea19345388a6d0d1632b216bcb89018a0ef453a8971135a0ee41dd809515ea03141de882514e629c453a8971135a0ee41dd8095099a0e6c1e8823b135625bc536870319061a2c2928a6b16fa23e4507870911be239447b88d7114e235445b82d70e4a193461f8a6f14ce09f465cc4a50c9123e606283e50efe081c61f48bd8a0a1222412c9ad125a0cf441283010ece335a412c825197229a2412ca710eba03141de8a7507361be4536868b0df629942c7873d11f223ec44c88ff11c6209419e87d514a2335445e4af5935a24b43928a6f14ce1ae42528af50c81337e0c680e7162d33765f18a6699b3198c3994cd786fe09441ff4cc38dda138c37a4cb98ae6299a656cb8f135a24b446986d90e4a0b7453783ff02ea2b22641c0c5077a29d44b889ad07720eec5e6809498fb085456e4c65894a1ae43204bcd935a24b43928a6f14ce19a42528cdd0c912e263b18a6896fb1a2c27f870711ca238446b88e311aa22dc47f86db0dae2eac39e829304522be62ca8cb8917b2c0c4ed4819809604f2407c8e310311e8610485e28ccb23dc45e43eb833a0d72062c0c514e20c041f589ad125a0dfc1fd8251979a1cca0b5c6650cce01ca062c16b14e60314528870b11ca235c46a825107d626b4496880f06fe1e84534872514de160c443cac90e65205e13e835a901f09441f589ad125a1a14537837f0e660d740b88ac88da71b4c040464585420a12128ca7507d605ac53980c514a2191419d89db0e16239444388d7116e1bfc53286fd04a11e8627f8cf50dad19161f5816b14e603144078a0f0e12237c46e88f711f6205c41087a114d21bfc532864505f626b44968bec95d7131c2f3464592e226b449683f707fa0d940e3830f13b6013c0f180ef0c8a097a3d0c16b14e60fac0628a5106fe1e82458c4f30b8d1e861fb83f905ba0c040d387a114e1203e0b58a7307d603145288971135a24b41bc8cd307ee0fe453582dd06020bdc0d38a710f4229a40e3804f0dfa33d43148cd68f4313fc38388e511c2235c47188d5113a1b6c2e386810b161d321f5c3eb116117f62f6832687e30b0c160832687d705ac407833b13b633a41f58ce714c90fae674816b018a294440783eb07e21d8c539870b11ca235c46a89ad125a29a427f87a10dae299c32685fd14d62bec10482af04fa33ba44fccc30bd1166e2cd8080901f05ac53980c514a21d5453a837f0ec629a427f870711ca238446b88e311aa227440786db05ba0fd40d385c8901f05ac53980c514a21e8453287c78b1e2e923d0c68b19b11e7602f88950f3914be5c788d284a32f2453641c591aa235c44f416b925a26b419e875d02d506f6077832b18ca14ba0b5c37f0e660fdc1fc82a7099605d403940c582d60cf4539833b13b60cbc5078aeb04760f442358b8914ea0714077870d11ba23ec410832912de24ac4d588e711461f1c1d983b518b2163c2cb80810f4e1e8446488ed0fbe1e340248113022a03140de41c594ca3364532816b06762bac0e28a71060218944d6892d06fe2df42858c830de9071663e823b07a211ac0b5833d14e60cec4ed832f141e2bac5c48a75135a1c2446f88e511ee235c45388d5116e0dfc57c8a6b0c3e09441fd81c516f9094616e8251101d07164d6892d038a) (ReplayFast.packedGroup 6 0x36265e888649b0f13fc36d4d8586ce33a26c1c6610bc136062f389070c9135fe06585169afb13f42e04d7b83020ca25f9c5c30b8206040dc84fd17e535e61d08cd786ce1c6a356c0e50d5913ee27d86510dad25ae0dc879b0fbd037e0b680b501bd00c601b803119ae25aa612c6690bcd0dbe1b78c249aef1c2c58f8d1c9a0b261c6824d7584422b726b9c4b90a1926764ce800f002600444514d719a0617c20c3ca6d0d1629c2057c187015e051a27ac4f5088e11da6b7c18f0b1a2b026b6c8e90e1535ae59983109ad300444304d678022238a6b2c0ab0a552f0627a85c6803f008400f8bc10225358e21a85e89ac32ccc1b64d5f837231c26aec0c30629356e06185169ab3136429446cb8d96355e3938a209aab28743458a189aa7286c3428a1c9aa313cc2e04be597ca1cca6a7c6d31582300428a84230836305406087f09a9b108464e4d4b831a0ca26a4c81d16da2c026a3c6d30f4a1dd420b8c149a7f077c1414d1981ea2b9a365cd1919061c9c3948a07156e1b2c4f680c91a7e20745b68c0e9a7f0c44189836503e62cf455446cb8e4e1ca455b8a071a7e2af44a889d1195a293c1b38109139e26444a7834d0d9611ac37c8ab118a22aa40f9895d1036207458287fd16da175c57d842308360a2428b8d458196030c60a879915ce1e4410d8d43808e091a628cb3d0cd2186c2f182a915f51b2e4a889d1195a144c53186cb15522cf43348c5115f60a7c1548ae50872179a69fc7270e522adc503870b11be2e7c69f8a4f12ba306c55481e30cd2179c6a0c413193934fe3938a070e16237c5cf836d1a3a2e7446e89d1139e26444a7895117ce2aa40f98d0d0bae0c4c1a884230836030c60a8ae704321ea25d0c367174134f630a8603157620f45584d3b96ca145a69cc099013a092a69bc2b905820912699c70b11be2d846994d358da63054211851a9a671b4c3d28c15082e1dd4698c0c31801105e20b8514987f0ca41f88c3f01f134be06185189a5b226c3ea4d2b8d16291a694c93d0cd219cc4a286851291349e37d89309a4b1b6436b82e1130d2e86064871b17420c42691c27b0c8534861b38d1f835e0f7268ec36f1a37032c1884d1999061c9c68bc57714e900f6009800f0079345633685e69a27010c23c4d118cb213f436b4d0f8cd232d2686c1f316ed342e0f985d8995b15ec2be8cac99c719a459e8ce30bcd2d9e0648b67181d3426326853c918b197402f88c49a0f26fc4c08aee8f072e745cf85d70f060c4a682c1b90b91340e10f821b158534061b3831099ff078c60d4cfd8e0e2a4267dc4f90b8133d633986ea86db0db40f7830e97e32fc463d4cf385d61b6a678cab309fe29725f8c67d0e660aa414f85e70c86192421884e917e12f6e5ed88dc99db19a439985e1098e05ec2c44ceb88963292674c2eb07b5339e2258a5499cb19a42f04ce18ca62bb266fc2e10db53376599895c99af13fc23b4cd5873a293a669c09f0136171a668c5870b0a32b65648b710e6521764da885c907b0bac41e4007884e001c42b4c838e4e2a4a61fc7bd0f492fee0dc8bf38efa1f7a5f5c4230a292e1e4728221170d2cc64c98a9292bb0d9c4ae49938e4e28aa4c7ca93150e163c53b498b84ee191a275c4e109d6123a0b7c28102dd261e27e84f715dd260e29580ef13cd037606e838d063905ae140816b0c8525fe0b5864089cf024c273864b12aa0a0a4bdc4eb09ce10424bcc4eb007d25d650387c5156116d604785b88b6316d404885b0834306840834051814201424b8c0ef13bd25b60bc852292cb00544b249698c86179c483c1dd120d259606a8961863e0c74154821092bb07cc1874959873a0f6a4abc4a70821255632082a10c95242e0db83e0920f0a74107483d873a0884193883d07b523ee1108249188e011a47bc1f10ba923d63b18bf28037252400d48f1926223c2477c92d11dd23b649288ec91d724e447548e3929a238a46dc95111b5235e4a288d6919324a446448a3923a228a44ac9151129223e4a0888e90e324f443848619232218242fc92110bd213649a884c812b244404a484b9222212a424c90f109100e60138038805f2424017483b803a20ea479c02b16610b5e16382d680a3009c028404d804e0132027c027009d011e04c8046808b0264022404981320122023c031008d01160188044809300c4024409592160252009c013012900460088094801f003c04a401b9316006a478c975003523be4b8801a91db25a400d48eb92f6006a471c98f0035236e4c9801a91af261c00d48c992da006a451c961003522564ac801a911f260c00d487192fe006a430c95d0035217e4b2801a909b25e400d484b92ae006a424c9550035022e045801a8113022400d403d807a006a01cc039003500be017801a9077241c00d408d811a006a01dc03b0035017e41d805e800f20ec00347ef90761fba040c8950101211e44a88608f3723243cd477d91921df23bcc8c90ef120be464885e90232324408479391921e4a3bac8db0ee91fae46d87ea8f7b236c3de47b791b61eda3c8c8db0f211f8647887e0901323c4438480391e2200a3f4c8f10fd11ed647887b48faf23b43eb480191da20023d8c8e30f61102647b840883b323dc0ec40b191ee02c23f2c8f7105d1ea647d87a88f5b211c3d647a7908e1e9a3e4c8470f911ebe45187ae8323)) (q (ReplayFast.packedGroup 6 0xb341824d21873e34825dbc691176d385619d89189c271a442cb873c9c2300a401381c70ab204d2707c3df02ca0f6a706cc071145382e25985149c13381c1ee81630a2d381e0b385169c0b239c45088e519421b6c1eb85c89c070b8c1f886d8847f07d411f4e0184fe190a6ffc3a7064d37f62e8851a9bf706cc2e44df99bba23ba6fbc725128937be013802b1bdd37d638388e29be707cc61c419d834606741af4df181ca069c0994def860209a26f6c1b71bd72e441ee4dd7801a002c0048dd69b1336244a84d4983e635241894de984420912626c0c9189a311a6f3c57310993796331864095e706dc5798c0e9a5b003400580090b9610844a085150c122d84696801a9bc710840f98bfc9bc3172c49e4ddf8012002c0068ddd8aee21326ebc5af1099373e006800b001216b44264dcd9ab607d40f68dcb8196371e211841b15c5362639389209a5300340058009127a34a43018ceb111d35160cd83c68cdb07d42ea466b8cda19ac0394c5181b60c72594c36506411e163c2852c8e2f11442298ac287ab0e541cb807285771ccc1ca83971651037e37c8ab10df62a1438b871513a2254406f841307aa27b41a08a070442364415d8aa91a8a298c2198c51156e22ac33d8a9317ca1ca41c48a3891571ccc2f1817b115531466288669167a33b42f182a917d9351653a8413089631ac2fa4cd596c214521eac0df0df62a1466a8a4f01de104c6c88a7501920e4c28c887b110a2b5c3e4832907aa044266ac6fb150a037c20986f90e2a27444a8833d05762aa45f38a92872703245b285188687102c01f42bb9562273c4c88a07044207cc2eb88a5115e2cb456b87ff12ea17c419582470896114c1f880f701de362206fc6f915621bec54287170e2a1c646e38a070442373c06f8a39057619341a18393155218442d18367114a293c56b833f065603bc4f6439393a225445f28a928687193411089d112a20d941878611102a2aa456b867b064e0e4c66a42bb940e373c55882210e660d94187881b0ffa2c641238dcd12e9037e38b8dc7140e373c37c8ab104420c2c37d8a850e2a27444e7899112a2253c06f873315ea17841b283870712293c1a18aa9061e2bec5f68c7b00e6042440d881d131e29d425787fd16da14542e582450a2e106c1728d4481bf371c50389d112a2193406f83650712184433d8aa881bf371c38c871706161be4558871513a225446e58dd714ea2aa44b68bf701be221c55d82bb156d371e37c8ab10df62a1438b87150e320cf41a08dc7149d372e326830b156227444a88a070442373c6eb8aa90b46229445688af165a2db43ff89751602091c2208dca9baf179433d89071ba705c41b04dcf83c607cc6e94dc793da03bc6e38dd7147237743e188230652373c08883d5062137764f68dc7061627444a88b61173e0c441b2873301be376e6078a7481bf148c63d80df1bb30a841b04dd7873a0d9c6eac32915ef2bdc4114dd38bca2aa26e8ca4f073a28e26e7c815103a2f445cb852d02263736220844b1b9701042468a629b930d7414f83629b8f02ec064852314e92dee29786d685771a0c19c83411442281c43a822116f5075e15d81d704dd37161ae836105a219126e1c20b0bc537066278dbf973a23426dec3291b5e0e943694dbb958e28b26dcc9b90022003c4754ae183da2b826dbc03715da36ca6dac3310efd04060cc81009b67135c6d8c18f158136be19482bf065536b6221852c9b57187c025848c9b530044009803a9b4f071c09e49358ae626d449a8bec9b4b03246b5428d83aa0a341384da38f922242057c7cb015d2f6e5ed8708887711ec205843a991315cc49a487583e63222280c8750a01366e2c18d9a8f83104c3e04d8b83e6091a5c0c09f1b1519ee33d8b809a7334e40f989ba9b3f10742384d619ac219a46cec02b005a179a6cdc88707222fb26c9c037006614b26c4c6d30f1a011a6bbc05f10f1342e21186591a15358659e839311e934f617386dc99332f5465b8c990a55085e10b8d569a4b06dc1ef495d8cb61b624acc21b0be11b2e3028bb2842f1c9c50386cb042e1d743ac8a4f15760d9c175895d140e1d74527875915760bac1b38959140e1d745278367061e078c3948ab70cd234f42f1495d955225644ae4d058f221e624accb9f107e25623efcd8908e1085e3938a07139e26444a78a9f0d962af46c98a750e12237c47288dd11ce35846bb8b9d173e1ff44508d25155207cc686895d06260d4452780c901862c9c2ea85d70ec212dc20d8abb0f321df43c887750fbe011c3d4824b042e1b546828d4b8b8206142e44d258e4e2af46c9870911be2e7c3658d9f1a492bae5758d9c9a4b1c9c6c98d9b0b9e2a7c5038abd0e12237456b88e51942237c5b08a751aee35844e889cf1322253c4a886cb15761cb43948c830a2a2adc57d84131a2a078c4838b770c860d3c3408da10f3a230c32f8d4b1a49368627e84b70dad366e3938abd0e12237c5cf86cb1b36367e3b08673149e306c0f1872919062adc2bd8d9d8bce178c36f8617157e10e26cdca9f140e2af453a870911ba239c4508c0715ae35dc6b0876b15760f444e7894f17e6170c2e084fd0efa1f7c0dc8183065136663948ab69b2f110c2944d95836a170a6c9c7271b2315dc5494d8f815603e26c6c5e30bce186c21c4d8b813a1b6a4c3c09f130d) (q (ReplayFast.packedGroup 6 0xdc409a813308e6151c1a283d9125208ec2e1859508b12eb66828044905f14fc43e44738e0a14946448939049e24540358925061600a4013870b11be239446e88e711d22d844358ad7114217cc194832707be03940d781350266151c1a28929047634c422cc90f1212007407c87bb0f7e2bb43c9882f09f233ec20e8417008a1fc4239822709ae11625b2c4d70bdd25e612789150052009c006800b001225e419480e5026a1524471870b11d217cc4a24979801a002c004882b11d21bec6fa4945991224e4035892507ba06bc1ed8525049e24541858029004e0034005800901ca04d409985490a8e14fc1a288e3125224b411d870b1a62237c46e80f9173e2b5c3dd830f064e1fa414781d31a9a07e247cc2d90799228e13f83c306c522661b98d1a8b4b242400e832503a616922cbc597088e14a241cc1a7026920d61ce8c268f3f14940358925001a002c00480e5020e0664194819f073a1d9e1ae885e832b065408345a59b5a1fc2127c009001600342d2824f11c51696006800b00121d9c6448939001a002c0048df901de01ac49281b7019204442b2c7c3080b2d8460743b786e236da05ec0c916ca303a035c00d001600246f383b70012002c006806b129a00ac47c88a3017a254401680290aca101444a8523127200340058009125a16943b3c6fb11e1159649c85651a4d17ee0648d488acb0dfc3ae800b0012003401588f9114617ec48a85550aba24b42b289288bf7003400580090b4a37e20dec44b037916962c78c548a632b5c44c43f38ece1884391406b876e00a4015806b123a0de4190406b876e02f44a8806b001a002c004886107e624f46ce893d0cd237da1f9c34d06fe07cc38488df173e0c4c1878df302ce0f44487801d0c9a0a641ba88370f3a19644a483e78ec21cca1f1cc570a590b1e016802b0c3217a2035c00d001600240358895049f0024005800d180e37e208fc375012b1df441a406b8e120034005800906760b1c00d80bd12a20f8c49c83b706fe1c14487806900ce00a4013801d0056239446e88e719422c6456b8bd11142047c0998139034e06fc03582dd07ce0bdc1f9835d06b60a1404a8b3d02b61334252824f04ca14c444786290d162eac2f785471262163c2288543963a14aa298c6130d7224a46848640849f0b740168027001a002c004824f04721ae4320864d0dba13cc27f88c908c6122a035c00d00160024163801b12720edc1bf806900ce009c035802b04be09a410a832707360d741ad815b059e0a1404a8239094a184c35c85fb125214445dc84f0858f0edc1bf8027001600ac1808def058e097c30683b904710b1e3b08bac823f239c45088dd15ae0cec1f18939076e0dfc0168027001a002c004802b01ca0ca4195839b042a0d741ad825f03320b1c1808107012a006c29881a7023e172427984ff1192118424445318052009c298813c87c70edc1bf8029004e00243b181c707c60fe409985430776041a221c443158515962c7802d001a002c004802b0e66159437c85e51bc2223a2b2c58f1a5a34a2202c029004e002419f86fb027a04e40df810687c700a40138da6876f02f46c44353863e0f8c19041a1880a125205ec009001a002c37b88e30016002400680bd0dfe24c42c581a1189222520d0c00b0012003470d88a3017a162c39a85650dfa1bfc44789791262068438688e511ba2c646e78dd7012a0ac45e883d1121e24240168027001a002c00e806b001214ac2948c0901ee03d4192845311921c5c3cd80811c2220b441c88cb076e1ca41a986a10f521b340f281ed0a1e246449e861f091515962c5890f12120034005801d00121bf437f888f12621c3446e8ad717a20c9c1948229044e03dc07a87170a5102f605e8029004e0034005800900561d543a6839b077e0f0437b86ff11c61bf44988107111e08e438688dd15ae0c9c194822101de246448a833b04be0f9c099454b88a617ba0e0c0f70a5502f605e891d001a002c00486f711c61bfc4988029001a002c004802b0dfa0c7c447832f0662218444a870b044203bc46e8ad7065502f6006800b001202f437f88f0817b25140e0800b001a002437b88e3078205f4340890f1212019c00e806b0e1a237c47288dd16c22c6456b8bd1017a24b42c48c071ab616bc48a81bf0dfa223c416854b1c4206922a5c82d037e05f448789090052009c006800b003a00240cc81550266248419d8861044217dc19383ad0e2d02f637b817d011e002c340806910fa02f44a086b71c3102f6006800b0012238c38688e5163220b405e89150aa62f2449440bd91ce2e5c46e8bd115ae149449c890f1212007408480ef188e15946d7832b0a5a163423582210e2e1b4c05e878d0092044a0e0c945001a002c00486f711c60f0434085a50dfa223c38688dd17a20704477887d0a9e152c44a8c8f1251070638688e5163220b446e8bd115ae239c0e0852502fa243c484800d001600740048e231c2a225408180ef019206946d7852d027e1e7c38b4e158052009c2ac8929089614b42fb80e5044238540994e238e1a23745e88ad711be2d8448789090052009c00e8c071ab6245409a8e2181ca36bc38b852c9c3b055442649459c3a0b4c35f89449c3f08844294e1d80d2002c04a86bd1c330a144a2c9451c320ef41bf835a9c3700a4015838f0641386639489209c2f) (ReplayFast.packedGroup 6 0x1f8c420852b01ca11cc09a425988b224c4644893904e625442c7806b124a0e9c1278915121e24240148027003a09642a4870b129a15542ae892d1252110c4118829116a2d845cf87e31142210447f8e090a56165c67d87a90e7a039407b8aed02662b040d38b8488873224127891500d6249412c827312a201a41d380670052009c19480e50266069c0e58193088624142f98766888701ac644806704b200a41278915004e1164498892504e625441d3832901ca04cc0e58193034e03d41938c2d12721524385894d0aba24a4034858f121e2424006800b003a0024393873d10be0fc41ae876706ca21044078bd5061e165c29481d308851526034806b124a09cc4a883a71912093c48a80670052009c46e88e915ae17cc19480e5026611ce0d385490395096622c8931191224e413989510b1e01ac49283a706160034005800910721c6447183450e1623745ad8ad717a21cf419386810a5211cc22085ed0b4a250412c85fe919722a42eb483984e625440358925074e0854193882b11d21c2c38c894c80d301ac492827312a20e9c12789150052009c006800b0012232c047819f032e04cc034821504660c9c1a0882b1ada238a034c8cb032e093c48a80270052067c099808f00d624946448459126209cc4a883a71272163c034800d0016002441c830306820964471870b11ba2d6c56b8bd10e7a0c9c29486810bda11042ff89409073232c0cb824f122a009c014819f026a20e409948cb80d6322422c8273049e24540338029004e00240e58107079a04d409982cb05aa20e62d2871908e7116464484728b4b11644988c89127209cc4a8858f00d624941d3824f122a0c2c013800d00160024015855d11c60d14385826311ba184c5ad8ad717a2223c39e83270bda14a2239cddf0abd09ce37b8272876f0bac6c34273801200340058df900120034005847300d62494644893911c61164498870b11ba2b5c47485f304e61e4c41c8bd111be2e7c5b0890f1212007444c88cb065614ac29689211ade145c06185150b4a10741db830e919711644988009001a002c644893911c61c2c46e8ad711d217cc139879311ce228412789150052009c0728325026a25e467c47939912093c48a806b00ce00a4013832901ca1e4c09a4839849e245403589250052009c1d185571b5e0f7c072883884e711644988c8912720034005800911c601ac492870b11ce228446e8bd115ae093c48a830b1bbe24b4139823b068a232c4a283a3043a0c9a4a2c06b124a11644988c8912721c2c46f8b9f0486226446e8ad7185a239c4508b61121e242400e8ac11a662bb410c8e0b065625e42e048cb8052009c2c68c711be214aa139c00d00160024471806b124a1c2c46e8ad704e60e8c1938229128909ce48c806b124a11644988c8912720034005800911c61c2c46f8b9f1bbe24b444c88dd15ae30b447485f304e60ca419380f50f52232c113894491971c2c46e8bd1121e242400e8d330b1a14a438b87f5889a1fd411547a986e20c3c350c28f07b509ce22c8c891bbe157c235806b124a24c4006800b0012238c385892d11ba2b5c6168bd111ca2c6447484730e6a243c484802d003a00ac49080f5064a25e429486fd111e1c5c2298ac10102200c46585f10d42006c341827303da24f430f85e484e72ddc3d6837104e51a86016802b0d9a189435085e50c7224f40f687a892f31c2c4728b190a4e17d44a2c6fd12812486035892508b224c464489390e16237c5cf889911ba2b5c61688e917a22d844878909003a0cac295852d1ade16343e687a502922cd43cf851508062c5c22b479f81861e9a3c9c1a70396065c2a4c1930ecd11ce22c8931191224e4127891500d624944878909001a002c004839d06ce11cc47785490aaa154c47189290e1637ac46f88e511ba23a40da81af173e21ac56b85f3061e0c44193832907b602ac11e8557019e1ecc3dc86d30f26011427a447388e615262a4806b061601a4033834d073224941b3839d08b224c412789150052009c3858deb11ba069c56b879f026911ce239870b0a931bdc4a644738dee01ac492836711be2e7c187845912620e7446e8ad7064e074c10a8c2d113223a42f98bd1191224e4289890f1212009c006800b003a002401588e30abe0f6c16e828f0aae08f469989190b1a098c294861308a6223a22cc24f122a01ac492800d001600245c9854911c61c2c47485f308b224841ce8367106a069c4bc4459801a002c00484731c3a01ac492824f122a322423980ff105e24b4006800b00122e4c2a488e312721c2c46f8b9f113223a42f988e71142237456b88e510d62d842a3892902fa14941858029004e309c1cd819706520c9c0998345047634c44a2837108b1309e035892506ba0d9461383a70dfe2542613c24f122a0034005800917261524471870b11d217cc46e8ad70ece0ca40d389448ecf01ac492800d001600241ee883506ca1d9a5c9c24f122a11cc07f806b004e00a409a8193032e069c492800d0016002437f86fb12a2238c1d387270e16217c474835d0be62e4a5dcc53f0a4511ce1278915001a002c0048473105e23ba239c6fb00d6249437f8951074e322449c8067039614941278915061600a4013800d001600244718d3118021c2c06588df11ca237447388e916c221ac56b88a10be60ca4193894501ca))))) (q (q (q (ReplayFast.packedGroup 6 0x9424a4c00918f525160048bec928300245d3493d80122fda49cc00917dd24c60048b9a925b00245fc492980122f9a47ac00911e924960048b70924300245f1491d80122bea48cc009164901ce0048072922b0024564491187460e74487c0810fa524266e68516919f2b4c5e648b18d0633aa43ec44b17862c52421c553026920e625d84a88ecf0a1c157451f82f21624290851f0911169614e82828a9316942a4875d11c60e3c18e80bb109a15dc60088ee8b4b15243aa88db071e0cc41f2872710be00245c68089109616940b8815b06b62bec14e83208b4b05e46ee80e08a9300243b3838f011616942a4832f060a0a9c3994549801216943b3838f0116212c3998549054e132c18280730cfe05e410583228b4b00241c7884b1086221c46b88390e66169446d83bd0e52217a41cc38f07ee0fec1988839108715f44264839801202246f381c8905f05d40e4479382e2056a3b3c00910962f8c426471989a236c22d2c3cb0a93002442586710a91153e18e8321066e08422a4cafb109913d62c78c9684b3002412c44438e4e217a1e5c72511ad0d2e2cc83ab0e790cb62c785c085bf108c20d8ae084e72cec22884970f5d0906127824104da09ca163c52d09ae14aa120c5d511ee0902139cd03158209141498aec84db087c69b85f081db03b42958185022109663b18d9a849f07c4120c1e715c506c60778110821b1aec700406b86e207d418b406991621222033c1b7022100b65738045088a11d2015c2e3130d00a62778640804f0f6c2f98884803b233c36d400b857e002a006c1d3061d002e15a83da80132444014802b00ce24741398949003a24f41908009123209b41634009801a00240058027111e093c2218d7511c5009e00e893d04e62524016802b0c02179200ec00d0016002422188e304e625241278067123a01ac492802700561c2c46e88e915ae17cc2a483db07ba0b7408688c90a9e24c400e8625036209a410a833504b100760358925049e003400580090886238c034870b11d217cc2a483dd021a23242a7893111ba2b5c27a83db06960a4c47388a117a2237c5b0890f12120074430824105be24b41e5832d122a156449c81af0b4a1e943cc858d096a17022d2c00d0016002422188e30e16237c5b088dd15ae2f440358925049e23a42f9854907ba0d2c1ed8293021a232427a854f1262218416f8241125a0f2c19688e50ffa019c484801d0f221edc02380cd0a32174420d824704321dd2196c24f00d624944878909003a03bc0d58c47065a14b426b82191a8d153e034806b124a003400580090a8e150444a81b7127113d6127800d00160024034832901ce03d448a854711e10f2e006800b0012110c471870b11d217cc46f8b61049e01ac704892486970034004800b021a23240358925049e110c471870b11d217cc2a483db05ba237c5ce827312920d2c10a81b107962182120c44300d2019c48e806b005200ac2a98bd68363009c015862504c50436006800b0012110c471870b11be2e740868241180606c2120c00d0016002422188e30a9204340358925049e1c2c47485f307b6237c5ce828f0ba904360358925049e003400580090886238c38588e90be615241ed829307ba237456b88e510d6019c48e802900560d2c0d8841f096a11e41208919063e0cd444a810d065106c6006800b0012110c4718549069601ac492824f0e1623a42f983dd07b6239443585a5036223ba1a5c00d0016002422188e30e16237456b824f064d06c6487801d03622bb440680290056019c48e831f04e6110c034806b124a0ad4177823b0696153c27a81af127106c6034806b124a06d40d889390a9e245227ac0290056019c48e831f04e6110c035890f1212007460a8aed0da61f6c40682ef047609041a58109105e06ec27a89308b4b0034005800908863534471459796c22c022a4c067123a00a40158b288a731724268850284e701a4006800b0012110c471806b124a1c3c139893900ce247412788dd15ae0ca4014802b063e0c841b288e90be60f6c1758919066a225407788f10a7224b41ee810b001a002c00484431802238a139c00d0016002422188e300d624941278067123a00a4013802b0e1623744748ad70be609cc1b283db07ba0b7417581a7036e246448a83350266097c07282150659093e004800b001a093a239c5c908b31b541f0444380d200a40158067123a1c6418f42e599aa208a139c067123a00a4015832084b32254077832c80d30034005800900d2093e0358925073a217c033891d005200ac5b9406980ce247403589250052003400580090056093c4118827116a20ac5b08b19108223a4384894d063e0c8419b833906ca218444a83dd07b60b7c17582e5035606c44a480690df2223c12c893d04e621f44774273921e242400e85f50be213645608beb15d90966016802b0c2a1792127c00d001600241278841172a37d40348326849f0ca40728067123a01ac4928029004e0034005800900560c841b283dd034e04d444a81b7191224e2034c067123a00a4006800b001200ac18f833710c2088437c894080cf09641278915004e00a422c893100d624941398951074e019c19480e5026a069c64489390b1e1e4c42188a10b85019e12c806908b224c4644893904e625442c7806b124a0e9c127891500ce00a40138829116a) (ReplayFast.packedGroup 6 0x30ac3aa856306620ffa38fc4130e3d332e4e689b11886269460e89b90146028463d870b0ac6237419880d117a2388c0994cab87620c9a621c065139a310c61589ad0e16237c4728b6119422bc408289bd0bc2179467185dd041627244e289990e4a0bac4e88c351c51310e03289cd020a26f412a89a90c3e185c302870f133227244e088df11ca0bac1108b6119421ff41228c3503c6350c2f34c358c9a177465586d88f8304144de85e50f820c7a4a0c015040a2502608c44b08e22b2c432425580ca09544e64ad1835e30d24dac5dd19691c7e615870b193626b212acc2b135a3504637806504aa26d44e0846b185630744e685250abe1c7c62149b584aa04144de8c1d137217843268ce30bba27244e284ff0d06332c5e6425584aa1f1e03289cc84ab30743ee89b108d604144de870504aa18044e486fd13a231ec3e3855e84ab1f744d88105137a270460889c904aa2b445968bcd138a179c2eec1050cd226f212acc1d13721f744d889c1089630444e484ff020a26f4382846b0c62082c38388e510d611dc2ee81e3010e0214041899d0e0e239c45088df173e1c141898c1d137226d42bb85c904aa043c4ca4c118fba26c44e0844b020a26f430c89990e1e08846084ce3820a19cc4de4c4b802e05623c5c087010a020c4ce88df16c2356c46e8bd10e0a303c28a89950f1627246718c4b13a1338e20985250a26227408289bd183a26e44a98063121a0cb45c2858f09fe1c9415d89c5084e19a442785e704aa2b9c0e8820e9897021c0428083133a237c5b08c0f132a1e2c4e485150826234c67189a5189604144de8c1d13722664175853d0db226a47138669138a1a0c7144e278d0204144de85e10bce181448389c10c8632aa3c5c8df16c2307428a84130a4a144c3828105137a19cc2f086010c2e27042af878a9897237c5b085150826021c0428083133a303c4ca85250a261c1408289bd04aa19a433989c51896272212ac105137a30742f085e70c3e09542af8da89897239458c8e27189638a637e89c09897237c5b08c1d0a2a104c29288e51632144c38280a701421e2c58a8c4b0abd389e08289bd0c3e181c4d48bcd1381389639489c499c7237c5b0851508262e7c3aa8c13134204144de872919c62712609c75506fe304a711c0e51989076e13381db04713886105832f0635307e60f899486ef07741084095812a0dda5d1cba30911387622785ee98070ef46014e1b81760c8a70cc2810c8538563ce87d29c230cd42a980db103137de1ee83e1056e0bba6facc370ba92f960e985d48d472f943514df18c9e1b626f7c4f70d222dea08fc4b7023d215642a88129bcf163c6234de1884632726efc29305320f826eec4b50b91375e14882ee9b9f0f5c1224bc18b262f026e6c78f008d36fe32d8c149b6308842f888bb105637fa0edc0a5014209a40ed8266842709a413381db042504162e781049b5b1a4c36d42c185822b026d4c0a30142018409e813b0166038a57dc2e315f5225e06681bb030a35923c5c8dd17a2237c5b080a301421e2c28b852d0176039409a459d8ef6225c2ce4d5989b635626d3c4d109b61b5a6cec2eb07c1366e06489949b132b5c5814d778c9e30e26b8c1ad0b8535b614983da84e71e6460a877510de09ca6a4c70711ca23746528b1917a2114422985430be1308e2098c229a87104c21a8c229a5b25645734d298d06387a693c15706c1346e11c825e9a1f058c684cd770a0533e643b850299d708e41314cd189fe108436b8dbf0ba5304e05280a3182533065ce8888846733dc1194ca398f6310a647c0a30142020c64b4c7b8e3e31ec4e081050e1e237c5b08ca301ca028405180ef132a04d405d86011392323c4d487c70a2e26b2656c3b30d261cf238fc1051a1e328c38588df16c2178420980e50146028461589ad0a3202ec09a871e9947021404180870e0e23745e88cc510ba15cc4dc47c7936a15c43e389b8991f323c0824c97827604f40598106991f31ec4e080a7014218145a084911a8226b2644c8e70e1531ee4a980a70142025c4868c7b0e0e237c47288dd16c22c645ad8bd1020a323c4d48c89135a14ac294844108a2114c3c5848f0826187c30b8519133227246b2868b0e7a062c6b84c8f97a23022644c5eb0a4a328c30b843513921e2c3458aca98f7163c60e89b898af15cc42e4c49891e0d0c2484c27807e103c3204c03814a028c6604bf986021bb25fbc38506b52fc646e8ad7065603d407783270316239458c87fd0be2112c1f887170da6079c3c68d4297cf28e46598a3282ef0c7c18d817717cd2fbe18d838387020e0c0394bed863e0c6c2f185e502ee13245f3c2ad00e52f963bd88cc97c709fc1ad82d90c852f861ae836302f60a7c0394bd7899605ec0394bc38b0625144988bbb870e1cca5d3c76106021bd22ecc02500461762590c709164231025cdc0cb1b2a2eec28b4b93932a0044009800f11292e1627e832c96e31a0c50d4b2995fe29f2592c481116d2bee1748aee8577100c294400980120aea1eac00907a92b8e0048da88cf7002433d466b801219aa443c009110d2b860048cd0915700244554ac980122f924bfc009195925e60048be0807b002401e495180122fc20b5c00902d505be004816e81170024045494d801225fa044c009011100ee004803a811b002404642518012)) (q (ReplayFast.packedGroup 6 0xe0a48ec0d706620c72419c5c11b2a34223bbc061122a190a3a3c06112391d16030838712390fae03080131ad10f4e0d183ea84db08840f985d7114a22bc5968ad70ffe207c2f885f5064e0cac1368245061e0c4c26c818b05220f4c0b386d310650a0e39e87770be1040e03089c5020619343348731122a19c40b8817905060d84190828103c6153c5448c3915210a0e4bb89c51455040e0308733072a0f541c284bd0206057e324864105a60a0a081c0610e8e25dc3998385138a264c51c83d5097a0e544a2817b071e00540af86490c820b4c35e89c9139a073c37f8745020606924e6c06112ee1ccc1c28395138a264c51c83d5097a1904340864905a6021c4a48a270dfa28c44e6831f0176145c5b088df0e0e1bdc51b474780c225dc3998385138a264c51c83d5097a1d1a4e6c339066a28dc70f89f092bb0ba44ae49c980c20044007801310bd25de03089c513920e3c1ca83d50e6229044a484bd14ce27344bb8a908e8f1d1c32049778c82320c37e8a8b12ee24cc4d986810e0e239446e8c9d16322b5c5e885ef08061bfc53b8ad5967627461ce8c90939b271437b8c82939301844e288870b062a1c2c38a670e66198c547817902c22cf4544864d1906272437b8a90939325dc49989b318721c1c64e81e311be239446e88e90836108c1918b9d16c2328456b85f30a2e27244fc832f066a29044ef839d1c0631840db80bf064e0ca46d38c3717ca06346a349c992ee26cc641824f015602fc194832b13be0e7411083310dfa291a4e2c0610af615f41ea8886938301843ae897e937b22e43f1858f18111396272840f09511e9e00c84a30509051657687f1018205143d348d5833223524dcc14f06c126d659d8c90936313dc36b49ad8442089c0fb49a9982a380c36949a58096158a4d0c6250de90bd617a86f093330bfc1ff4995996e14524b5c4dd1ae508be117826492d31a546d84953881611a24a0ca2f03e627c2486c19f078d23b62b7817102b1235605b81589087108464f47df80c2003c57147c7943a2dc450c47c189ba12e4287478b8192019a0e6c1cb039a05cc02581388e3f112c21084ff0fbe302238cc0ef019206dc581872102211c5e57b8b028d9700fc361c48d091e130421e46c183e62d9a330c413091917760258268807b018401e45a58cae19b229ac06102da01ca273c6c101261b0a1feccd317e5093e011824e85bf008c16f4255806e1c5a0edc66115d5041601a8d028203026c4b540df927e341a053c4ef09cd029604f8718814700dc6d940a18dee037a04bc2cf1a7d021e0ee85a4810b02dc080408380c200440078013111d01960308011001e004c476406380c22b5201ec0110079018604b8255135204144de80610c36187c30b8605139a26644e489c105d61c244728ca10ffa30d4110824503c6179c209843509020ff2030c065139a1c2c46f8b61185626b4578806300ca2734030870b04aa26a461589ad0106151c4d88b95020a26f42f0864d0f15020e0318065132a021c0428083133a273438588df173e04144de80c91646078c2f2841317b9018603289cd04aa26a405380a1091e01842328ca3136101860328105137a09544d48b41014e0284248841307fa025c04380850106018c4ce89cd0e16237c5cf848f07a2029405180610686076c1a38535026a02ec0718313002a078c67543fd812e021c042808300c626744e689ad0e16237c1e8834517ba36a46cd434982221f2444240978f8e30bc4d28097133204144de82551352187c04380850106018c4ce80a501421c2c46f88dd16c22b5c1a481e304d2179419d8413184226521a4cb9f010e02140418063133a09544d480a501460d24189830f132a02ec1b2833b199e32041fa436d882617a20edc105137a09544d4861f014a028404281da86932e7c04380850106018c591899c812f025c4d2836d13920d244d083fd0bba38921fec105137a1c7c2f0436d814e02946718c448693269460989d1012e1c2446f8b610f8232d408289bd04aa26a42ee85e10d96308a04bc087010a08ec12a89a9020a26f430b8605012e27443648c6f020a26f412a89a900c61c9463d89c5090217744b4409787fa04144de82551352021c042808300c6267430289c1183a26e438488dd17a22b5c46f8b9f04761c144d28953014a028c0508097121a0d24110832b064e03941cd818b0eaa304c1fd89a106ca0db41d68b770622079405d80ab026a210c2a389ad1362032c69987171097163429443fd934a212c08289bd04aa26a430289c10e12237456b80a501460884193839b0eaa0ff2425c105137a09544d48617139218143e0c84b1381018e62189a511aa04144de8255135227343e08617139232bc61589b116561a0462189a50f82273408289bd04aa26a430b89c90e1e23744da860513821a0c4e285dd0c862b5c30f89990442018c1988c1e80c704144de8255135202140318c03050608144a085e70902323a595c7c1139a04144de8255135218144e0861f1c3e26624dac105137a09544d486050c2e187c4cc89cd13822724425c9d10fbb1a2c70f47c1939a310c4d28255135204144de8c1d0fba26c46a189d118f626d421a842d135a332c2b1884b06621c2c1028b2b0f8126d608289bd136a17826a1c9cd0fba310c4d282551352307405380a50146028438f8491071e) (q (ReplayFast.packedGroup 6 0x2ad45028aaf1d1f25a45264e4b9c9638c273ec4f100251ace1e183c5002616b435984f0832f15dc0cb4b1394fe163c54c4749879a16ee0d185ba8a3b2aac234cd751401065e28e80a708d222dc23d86050c2e065c3a4490d9c8609f43218649094a1b223a4c4130e911d2e04686c88e9315c47218b250e92129458986488e93390c3818537033e1f7a2b8cd9f06a732746b441bd8e8e0e1c5644197814e11a43a383870e822b22053c4c71cfa177c3a48e430e96029c28e890d0c06187430d8d8d00a215c429083c9079e067c0cb86fb06a604d410b8a2d13e228e45128a311452275c110858f0379029e00c8e7f014e068c009490d8e961d24721890d03460f3a64dc4131d3a32747394b258ad2190427786c88a3b1474592490d8e961d2473e8e430aee22dc592847b0c0a0f3c0cf85370e051d2e3a48e7d0bbe131c3a58e7f121a15dc6c6474b8ad21d2c320490d8ae61d2473f85770e9239f445b8b250906181430f86171d2a24325d0cc9d11dd24367218e910736104c1a283c7121a065c09d8e8f10822e8451389f514e228f46c28a0e97433a3c4208ba119361c2451b8e9f14093a563a089c49cff005c2538e7e9d131d7449447499ca21d2474a80171d113a9e3928a749d4b29cc4f58393143d3a8e0bc817b06413a562bb8e7d0bbe22dc302861f0c2e3a52750cc9d144d3a7e5268d85143d3a765138e9b8e4e29d274ac4c71b1a104c74a8e99946e3a5e3948ab49d2b1c1c64e88e514de29c453689f51d272c6472a4e918eaa24a2740c4ef002539f673e8e810ad239e40d1857708d200640538012997309ec65c80109d0315dc7404e8f916a2e543848a0515fe2aba746cc1f06393a2e29b88d50add39f62bb8e7c9d13103473f45bb8122066c2dd856e9cfb209423480171cfa15bc3a48e508de30bfc3784e8794d632745534e85915a2c145b68e8391ca1c1c28a8a729d03209423480171cff15bc73ec1710336056273dc383064139e616c86409cef1c2455e4be794622f9c4f84e758a2213c26a9cd53144112ee25d840d087139ce51b8e718e4e2af2594cb2913ed39be60f83209cdb1c9c5144e6b803e244a734ca29188e275a733ca3f1476291c5e68a4a9ccb085c51c4e638e4a2922730c093078d25064a08a089cbf28bc72ec7271551396e19a831c9cb311fc260850c9caf2f443928e3d94ba38f45554e5584422ba2378c7610de139467288e538e4e1c945194e519b3228e2727caa9156e310455d4e4d88fe130421f4e4b96a637da724caa9156e2c8455d4e478e4a2aca722ca6f147a29c453689f50d0a36c2721c2d905a2190a720ca07156235d455e4baf950a2ac45d78a6290fb13fc43e4e3f827204ec0b980e2974328d45258a1d15362e844f44e3d981229fa71dcaa314f62a8452c844b0a8938e650d8e3783e6280271ac33118a138ce3928ab49c5f38bc5104e3196a62aa2717cabd140e2aa40f98b5297e70cdc5f94e2d866e0c6a141c221050535ce6b98a7a9c572a5c2c78a7c9c532aec540858f153522c64588a849c4f2ac4712c7251555388e556844b14bd22c65318abb156e22c45584df78e4a2a8a6e1c23703c136ce541858f153936a617d82ae9b3f2ad46cdc725157935ce2c78a949adb0c6c190833501c135a66778a749acf29ec5408c4114fd358658b8326937301cc24f894c83330e0c4dc40b7833202dc0834d4384160cbc19148f58b0623d269fc21f1a4b1a642f84c8f8022323a5f8c3950cf21cca59bc22111ca2c642f884d911ba2b5c5f8832b064e0fc422a818b166d08be0fe822e9a13131c60f4d0785d6332a681c207064533ae0da81b71759338e06d8bb8999714bc29e4cb5904a122a5f7c75117dd21d643a864f1b8132be0aa80829947204c6fb47838f06237a64fcb350f31323e007801311b5320605f824e98f71fac3cc4c6f8026003c00888f0988b1b4c621c78d00912e665c88c028227010c3878b9902252cfe0218b3e985f132c3ae8c2f07f605d40398c3585420d6a617c4cb054e01cc615c17106b9308e19e83f707f20bec0ba80728dd3382c6cf43e387c61c1a370c6e90dc20aba60fc38d071601ca40bc387102d2fbe49e8bef0e6616141ea467f871e0c6c39982ab099619fa60ecc31130d304e3ae8ae098070bac6924bf383fa0c6a5f7c67707a92fb61b0819b02b50df61be837b00e52f861c4838700e52f761c384c896831d7c5a04bd7853235b2350c2950d412f0e50d8725144101860308bd696e301845f04b6780c22fba5a0c06117852cae0308bec84b3018412c400980c200221eac06107a919ee030867a8cd70184335488780c2221a570c06115c12bde0308d60915701844554ac980c22b224bfc06112fd25e6030897892a301844a8416b80c205aa0b7c06102dd2536030894c80230184008400f80c2003a009c061002524f6030893c9273018449c493180c224c2496c061125924a6030892891eb018447a492580c22492490c061124124660308918809b0184026404f80c2013a039c06100e5245603089148f270d841ad819b0f252bae0fa85d505320c3a2bcc6630c8d15d603085790aea01ca0a1c79902861e92571c06107aa1ccc4e6c2ab064125de03080131acd1e8e03085ad0b5e1e8a4a4c24315d91326030894882ef01841058dc30bca13240bb494595760e9c525438380c2) (ReplayFast.packedGroup 6 0x96c18480170ade05c4143c1590122372212dc47f0e8e09e4770825b157e2b9414f8afc84b711fc13c8ee1085a029c01485770afa15cc206856f11aa005c0ac81930dfe3a4430786310abe023c04887470032177c20982870d8a1d343978d6d055e038c12d813510fa29cc3cb8a37149a27ac50f8a9d073a1c62307c42d0abe005c20986190ea21e24028874d00120d9434080e3026a3a9438488e5163211ec64e8b2514d911fe38184c70bbe09e47708019081a10b43a380170afa00a42b781590122023c3b3819311aa15cc20585771d16159c23f80e30c1d1d9e49089250c623bbc17d87668c1f183c30c8dc99dde3942370c3b11ba1183e0288ec088ff0f54096447b93ee153453e42798c1e1bdc0538747102e029c3a38dc90ada183c370857708fe11ec3a383870052131c0538afd06b613c413a82788dc31d1c30785730dc215dc01484c7014e12ec21c8511081615bc0aa8e269cb32ae464e8a709c4f0e1c57e86038c060d6a307c5770052131c307861b097615bc0b88073070e1c445644c2987063b92307c6e10bbe15dc01484c7014e1d1c2be8573070e2b243b58ed31c4e11ec23f887509ce183c13cc42d082630a413c4e27897610e42888e4b0816139c2b784f102aa004a307c60f09e109e65d0815504f202225d0c97700222e82370c5df0aee00a42638617097610e4205856f02e20554039838715921b9c36f86030dc12f9e11089f4964b2c944598b1916c23a0a592cbc914c2327452848b19cf60a7478148759c96183e2b68dc88c0709d473e43638c06183c21f43098c2a188421f42e5853e1922014c0290df60b9217ac37d06bd0b9601486f705ea00a42b584c7014e104c3a385730aee0d8c2da8019116210fc313860f164a2f9c1438e39061221d41ea82af03c6389c72c8a75149e281c1728a389cb337dc5fe8e4490eb21d47324e398eba25e25f3c34d171a2bd47138ef51bee39143928e3917f922c617a80290c06162c30d85730b6a2c9445887251df90d8e2b580a71b922f9a17ac029098e18543108577087d00a601482f50b52029c2b587471e120d8a17ac57705ea00a42098ea905ea15cc2bb802906c6162c209842d1cb21bf443e8a9d15062abc55c8c6914c121f664e8a7114de29445348a6510fa29b2747ce8f14093c267848b091ca13c3e0d78ac096130e1c58442f585ea39663a380290ad6029c78742f58ae61d1c1b185ad0b5e1d4472c80130d6a0bd2787cdc91ca100a61b1856915ca00a475880130b5e15dc7858c9a9b13362443d4f0d98f21cca785c27d0e8d0d8e2b584c7014e2dc45f3427984f20d8a784c5a70b56004a363c4ef0d8d399e7338a489e0f29745008a1b14de17ec4f3442f8bbe10bc769c37d1da601ca782ca0f03e627d2781c38306b53c061bd8ed384ea3b4a77fc3a7149908d6009823505b5093613a824d055d38ee53d8a59155238ec4de8a949dfb2aac55b8a5d14fe2a640cb8efb937a2f2277cc54d13f921864478e1f10c13bde1d38a489a1b2ad45518a1b1a1a280277ac9cf13222aa4503826d14413bce3928a1a849b093416d434981de0d22778c3791c6904b6190812d06353bbe3208eb10d912f9e770835890eb085c5f38eab145e27c45048a230d0a21d22dac0930b693bb63458db09dc315dc770861b116d3bae51c8ab11576281c41e8a4e9dd315344f74ee7873a291a772c32106360ce40704ee19dca39cc2bb84131dc13b961ac8577116e187c30284131d223b9451b8aaf140a29cc52682e585ca3b7a772ce910aee3a8464e8a6d13ea3acc6ba4ee3993a28f2770cc9d1d393b7e1108b5e9dbb27c470f8a309db73aac38488e90be61c9c4f88a23074e33a25abc21716ae1c2276cc72714592d263838b491a2534a655d8abd156e2ac46948a0697cf1c9c5194b5796ae2f9a765ca33144a28c47658a349b6736cc55e4ed78e4e289a76ac2771da70bcc1574029894a00a2768ca2d0b1e28a2695cd2b14953b3e51a8ecd8e522aca765cbcd14513b2653e8c4713c9260e4c18a7e9d8f1b6c14986d69d8b29a450a8c2113c136765238d9d13fd3b0e5a1891a9d830d140994ebf945228fc1ce8b289d7b03245ba4ebb99a626da418cebb146e2a0c52689eb073a0d5458188b510613aee750870711be1f941aa8c9d1d653ae65a985d30cb631ee63d81f69d6f0e745254eb5988e27b2059c0b300753ace1ce8a3c863f0cbc18f4eb18c820b4c3244eaf8e4e28ba756ce9f0d163aae3938a349d3f1c9c518498b8d7e262a740c08f0d91259635f82770c851d0e103831a8d670e9c5114695944a28a46048a308b771c9c51b4195827a25940ca8138832f065c34586851555065e55686951565029e05381970ae31d1c1c387110e650d6626385770879065e05384c70826065c206840b06b216ec35985df085a10c43a38573070e2b2474080131d5614442b88e9f0e8613c2755c197014e0d642dd86b30bbe1d1c1c38e8112421e241e64e8185a20b2c15746b3814e065c1ac85770d650d6620686491c862afc1ac856f03463a02359c6b308263aa67428ea914d629c46208a6e9d533a147438c9d156a310455c4e9f878616b400946b38aee065c20680a70e8e1acc725c27d0c911ace0538747098e10fc312860b1c9a065c205840d082616ec49083870d660f3416882cb055e078c7258abd1d2b)))) (q (q (ReplayFast.packedGroup 6 0x3a7c331874704fa0e1c14d8be3195e0d82149c2930e321c9c4f847198cc61d1c13e83871a4e0a6c5f1836102aa0faa149c70905261c64562c92114791c661d38d748743239c45088df173a06dc6ee85c90966174a149c8e7114215cc149809f013617244db429391ca2c6449488d511be2e742b9846b0e3207c42eb841b05262b142c785930b2a1e9459a84550e6e17ba149c8df173a23dc4728b1911aa2ed447485f30ffa2d845eb829307411c662b98718958b2484521471988d61c644fec7271b750e861cd83a1145a25de40b87468e33239458c892911aa237c5ce8bb516c2163c2c985950ece1c643d24929843e1a742f8424984420922485c27d00e5235601b80350be921d60828353154227f438388dd15ae218451789211dbe2912430c6630e8e09f41c38ae51a4e21c4585829b06120d840cd80108e332cd410d4353820a1c6439288750aee0d4a053c41318da029a1a9ca0115562a8c4a1898513860c2c537870711be237447388e9173a2d6c45085f30ae6248454c8a490e4e365477b873d0d361a741a9886110f90d4e211835290fb2bb404a8d1f15810dde14e837690eb1c945008aab020a2a8c4a18985138618bc235870711ca239c47487fd16322c145b685f30ae6248454c8a490b2616542bb8a6f05261cdc2f88959043e353c430cbd711ed0a4e2ca85930e760ea44ac87670f4a23dc0f8829305321e44125890b008d20c607285368ecf16546a7421b800a086c22a85f48e3706d42e444d589aa0682203c40709291c6608286cd0e4a270c4a18aa3143628046f981f30e12237c5ce8b9f0bae15dc25b8a6f0c1e0a243a3460f8cba230c3ce831781960c4a107c0cb06e60c5a082c20f0a221c6449487630c1e19a408285e7079609347324719841e2af42888a4f0c1e19a408285e71472078c1e58a210c071c2c58f8c1a8ae315ec1ea420f8ae216ec288860f0cd2179c12685110c1e19a42f3820f0ae2180c1e582590cd2241c32186810e0e239410b8b19146215344f846038c060d9476d46e78e4e2822307c5711ca1180e56485db8ae61daa2b8c1050a8b15f433d44a194021534555420f8a2219cc10783cb0bcd083e2b98673020a186428884a10ce6179c1078ac905521d1a250cb57094114763268b0e8a23176c05344a1955e2ad45028a37196608841d88c7686f70dec61a447f9dfe2af2082c029020a179c1e581bd041e0dbe3a38235921a21d2107c6190dbe241c32141058052179c126820f020a34a2107c0290bce093410780290bce0f2c08284e70c62241c2b987470552080c5648d270ed608d4471420f8052179c107824d84121d1a107c0290bce0414318847f0bce0f2c483819709ce083c1548ac91a4e15cc3b58861046b241c10782a91a4e10bc11a83bb0772004a082c0290bce093423f8b41157a186401485e70796288438488dd17a2239458c861714c62a7c5038ab1120e083c1548ac91a4e15dc37386df11b629d4698836f12f604121b7c907041e0aa469388db06de08d2082c401129e273c26684a109e2110423385f5150a04142c88c08849b248430c824d1d2912067478ab4849b00a42f3824d08ff080c3a3425b9cae1c94589424d8c3200a42f383cb120e083c1548d2704b615ac23f824c879708343a3425b8052179c4908619041e0aa456486e70dbe0f2c38488e51632096c11a847f87361c9428e4235841e0a8c483824d02aa08d212dc4a109e2110471285451dee096a21fc4a7082219042768eee887b1174208442f958a02321c9c0290bcd0dbe1cd8e40849b241c126820e86c7003c4bb43098d56380214dc4a50d52190213ccab104f22af2143c35d06c20b441424279940e298c4f68221167d096e3928468849b0aa41af4029898e029c014857706c500a605386fd0051064e00981550add00a62bb8c9b0aee1d1c05384c7082600a4412843f1c96182c75440298e8e0e1c2bb85730afa029c01484c70c0218145648511097610e43b5856f081610bc0aa80130bf213c209aca63153e361c55d40a7814e1bdc05380290aee131c12d843d061220942b7857d002e04d414341599bee2aa209ac571014f15dc12d8825098e10f4014856f027e1d1c14485730afa006400b843f0906120420980a70dfe093446a8159011e064c13c862b1d522afc572826b053e0a6c14e87330eaa1a0411d8e59026a0c2c11c825f066a0dbc5398a4d150627ac51b839d1b1214521b7ce871cb23a143408ea10e123b8c21d88e5176a174c4298ca10bae19640e98b811d720dac41841359d0e3a14071813506de29cc5268a1f13d628dc1b3839286df3a84771870711be23944748b61173e328458c85f31d8a2e04688843b176a17bc2f88c9d141e276c1b38c610e360dbc0058db6887732745364279887e104c3a88625001211fa126c3871c961e2475440a78aee096c41284c7087a00a42b7857d002e104c0538159012209347778ea8849b15dc12d8825098e10f405387471ca22b9414f8f0c814f15dc12d8825098e10f4014856f0e8e393421d80a7070e392c0aa82790c56139c278801305e2093213cc57704b62094263843d005215bc0aa8747070e393421d80a704f21cca136c98d13962abc502826d154d11fe742847f1d0e327478285d688ff28145538c5f143d09e636f860284b7096c37b84c7005215dc13c8ee1081a) (ReplayFast.packedGroup 6 0x170c2e484230b2a2b3a284c5db1c66176c712802d0a123034082862b0c5211fc2ed804b032e391c393857b0e8a2f843278a328a13176c7128105005a18a42ac8c0d0c56176c723804b18da193c38588df11ca2e7458c8ba30e4e14245f08a32981b176c712802d020a18ac314847f0bb615cc3b587330c9a391c0cb804b0e8b15dc3a382891de61d144b389a3124628f452487071aee303446f47458e1623744738c3510a630e45ad88a10a8e00d40118744981b33545b089088e8b1c9454c8a7f0b1e0cb41a58d950e7a0ea44c345db8bb630343a285ba98ef15f448a4c6d820a00b431485590c56012c62fc707186b1a2c46f88e5173a328458c86d709e62e8e34580a71745176e23f802d0aee1d1c2b98289181a0e1c755870911be239446e8b61173e328458c8b5b1d863ab42ed4c0d805a15cc3b5857d110d176e5c0872712c628c45168a23144e17c41d3882d18e608a42ed48778ce20b5c17887770c921d9e27486c88bb72edc3b3447f820a00b43158597005a11fc71985db138911fe082802d0c56165c23f462f820a00b43158597865e0e3c3a1874688ff15cc2bb802d0ed627143928a6f0af61d1c60080bb15c509b61cd8bf68483081c039421b99c6342471a41938e4e275a0b4c14f1ad900b6490857704da293c10d862514c608ec0c9858b020a2aa45588abd1322253c4e78a75084215cc54f8b510e0e237c47288e7173a21ac4508c0d1b2a33ec14b8c150f321e440b48a2103da2dd406180c9005905a6082826d1552086c3128a63157a29d40c98573153e1c1c46f8b9d181a1b342c588e7114233ec5a88297129e273c5278d950f3a230c32e863302d2394210dc9210aee086c1368105157a18bc3848a7508d605a41208a2082d3064c1c287470ad205a433c8e4a832724840c942419552281c0f98ab111be2e742eb841b11ca2c644c8894f139e2cdc4ba4199842207740cc419384da0414554819308fe2af42bb857b07aa090223fc7450327064c10dc26d020a15dc10d424194ea28e45278a2106ce30d210dcabd14ea28e45278aa91562086c6a68a6284371c1c46e8ad70c4a3b7c503419384da064c0b4c26d156e293c0828aa915622af44c8894f139e1b342bb857b0e8e15f42b98a7505122a7c38388df11ca239c5ce8b9f0ffa2c64450865502d22884698859714c618945038e2f03e634fc20d847f041e3054576824110b22b9c43b85030b22086a0b4c26d14ea2af438388df16c205a41b0829d162239ea0b4c26d15620414554834d14ea0a2455e870711be2d845ce86550616317c09f815702d21204317416986161c1c47485f311ce22844728b1905120d344c8894f139e1b342358625140e34fc23f8c6d036a05a41ee80bb073622c2636cc1515da21f43698877031e140a23fc6970bde135c23f4c5f929e273c70380948327198c3a381930dbe1cca61aca210e12237c5b08b9f16020c3c53181f30c4a281a0c9c27d0326348c69388da96af0b441ae4b3f84ea0d6a592c0131b710a4e197820704bd09b61498e33020a09b431282930aee1c1c6fb88df16c22c7c3928b0114dd2c7e3928a5c90c3106c64e42938526218459285ba90c309b458f829384da041414988611d5e2c9633188f98e8e15a472548618c4a198c3a385770ad21c1c46f8b611c9623e2149c26d020a21842bb862505252c7e3a385bb05fa198c0c983870c1d21864308eae96270d9c1ed496994a6163c52b42938e0e237c5b0829311f31c9c464ca251602289a38cc09f01361722149c66303261d1c1c382fd04fa07ec1498d2711dd026604f8099135e112c23b437d86fa1c62419c2290be1183e13e8d2703f6238a240c2071ad90c260f18e1a83f707ec13d82ae85370cec0e383fe8333066424f86488327129c14d8309032506660cc807285270abc69381e303f62d44464426d84da198c1498a0509022484526448192d22aba23fcd950b822bb426788770a0509b64908293155e12042bb8921052616ec14981050c5e15ec3078a1f069a23e423586cd0ae62a745028aa7149a29cc55789cb129611fc13682211b620c9c211869b104620a45cf88a1048620ca307c3d50e661d1c36f827d1a462b9430748f9924215cc6d980290af216ec3a3838704fa349c4718b0b1a460d840aa88f892d325a455a454b8d36152a281cac10a062b160d785c48c1f349c4714579894e10f2149c577052512de5048df313e10d4e04d809d07bd0a4e1a98633020a1b3414989bf127e27fc5508a6d0af61c1c46f8b61173e1c9c5f58a310af228640f98df316ee0a643074293852604141a9862f08d61b3425b893b137629ac2b98a9512b71c1c47388a111ca2c6446f8b61193a17042598b13161d245e10b8a2e896f15ec2b984b713ea27ec38388df16c21c9c5f589f10af227bc48b892113e50fae00783ea922f1c1c47388a111be2e7c5ce899712b6245c31986cd1b2a2bac3ce88c30cba174c2ea88759a620b7a25bc5730af618cc23586cd0e4e2c7c4d5892b144e15e45078f05158a37cc38488df173a2e7c18782430bae0dcc25b88c48af30f5408187470dbe09f443a8578963f27f4366870711be23944738b9d16c22c644508bb517d63aec58785c116271a6c26785ee961f1d1c28b85c30b820a2468748758ada0d8238cc35d06b6053c4854293820a0d4c31788750526)) (q (ReplayFast.packedGroup 6 0x30e414786d897470cbc746434f883624245bb834f19212e0e17d83f495f33b7c5574ad98ea206f225bc4b70a2200b433987890e8e0aa42f34acf9dbe27ba2cec18d0b3926d625e856e934f2f9c193495b9c86190c04385e6896f00b446484b691ef1d1c33c8bba896f12dc0168e990dcf198c37341438fd6050a04cc9bf0132269a478c0f715dd23ae008801310e112de01684b711931d1c33c83870f11223e32b88f68fcf23ac52c44b791921894016888f0e0e239458c87e70e8e19e45f8878906ca34343948a31096e27c431a854c8d2b1a5471e48eb9542302453d46958e521a52464c5770e0e237c5b087e71191236e5368a6517922942464c8c90e522a8c5378b0114b923264648a2e912b06dc0d847e78cc61f9a0b7c3c302de022a25bc4b7145d1b9e3738746911f1d4401647e78e8e00b4373c06d0d4e1ddc14f87888c8f0f042d7874c83232c6456b8bd10283106c4da410581fa00ea034c563091100b60168069020a2ac4315823b02820f440c88d1715762adc3418aa90c9e2af44c8894f0e0e237c4728d77173a2d846508b190c1e393c36c8ae908360a3c17681d31016203457387e91ab607da0c8cc770321183e58c8ca10d1e17c415a86d8832315dc0c88141020a01a455e802d0c562aec558857b0e8e249414482fb03f60b3c3078a3887fb0ff4295462f8d1e1b3c6a58ac08c1f288453a870711be2d846ad8b9f173a2aa44c8894f139e347423f8659182a2b645108a750e0e237c5cf8aa91322253c718830f08360d44573822703b10b3e13e82cf0a132b9446d41918c5e05060348573153e04145548ab1005a2aec55e862908d618ac11d8a4f0ed6142455b864f0d060504510870b164230e45bd88df11ca237420981ed03ea13cc27b8b6119422c6456b86d9162a0b8c22081911a2d16ee61686d2832326444a789cf1a9e303c4f6804b0912151c6168a8482832aec55b86831552193c55e8991129e273c185857714ea1c1c46f88e511ce35dc5ce8ca11632393c32a86d90dae2c54574841b05c60ba427b81d303ee1f9c3f6885915ce1b4c3ce8455028206a41d2859101ee0642284ca4f18ee14222bcc0c305bd142668b8aa9138a288438588df173e2d844c889cf027a34c451c8d1d18360b7c28a4181830206ea034c10500d237dc0348105005a18ac55385730a121c1c46f8b610af2278c50b8577181e29aa2bcc9c50b2e1daa284c069020a00b43158629154e15cc54a8aa50a120f44084893b0aee15ec3a38a6b124a0a2433882fb03f61c1c01488df11ba239c5b08bd1114223ac53d857910e20b3c75745098ed61c9c517813b98ee04f2034c0691c6631dc09d447f8baa0b7c2e9413b80d200a401681050c5604ec2b9802d00d21dac09e85ba83271c2446f8b61173a30e430785d280d311fc03485090325183e6ad82de8a1315dc3a386710a11064e0c9806908fe15dc284cef30a12301c67745098e4a279a0c9c06908fe0414016862b0aee15ec3a3870711be2d840c9892512b614243938a090bb7303c4eb450984fa2b9428441938ae61c1c47485f311be15dc3b5813d03261b9c2028a69147a35e451344e38f82143c27186408a130bec0fd80c5059e383444a42cf84fa349a09ec57b17c21cca034c069027a38ca0efc2cf03be08e209ec0690a1231dc09e443f963a2eaa09ec105005a18ac014813b8e4e28dc1bf874705f610fc3074069820a00b431586290a1204f47128573152e2ab41e8810900d2151c3838a7d11be23744738b6117a2228432340a781ea0b7a034c573152e0cec02585db1c5629f438388df11ba239c5ce8bd11142029c29580e50a5204ec22081a700d1191e49f85770e8e29b414488ea8bb731dc02580290af20cec2bb857b0e8e29b449282fb0e0e07ec46f888f16c203f45888138827b176c09e868b020a00b431586290a1215cc19d804b0c8e1c1c46f88e511ba2e746508b1917a22ed45c08bab17620854478864f153229fc662854b0e8b114458e46478ae6012c2a386470d160f4411d857b0e8e0a2438388df11ca239c5ce8ca1163222845c088d517562e8c279850f0db6170426682b515f1191e54c864f18bd176e09e8105005a18ac31485090ae6012c23f86470aa6151c2ed870711ba239458c8bab042a237c5ce8bb511ce22845e8874491e31a2c6668c388e8b0cec1e881090e8e0a2433882fb03f6097c4798ae511e21d144adc0c51dad1d165b088eb0e8923c64788d271cd923ae2c78cc50a2e170c0b183fc8e8b23ac6938ed88c8f04f4082802d0c5618a428485730676012c23f857b0e8e19c417d870711be23945ce8b1917562e8c10a87c10a1e097c27188f30c8d04f6082802d0c5618a4284847f027a391a2edc57b124904f64a389c70ae6176c09e85470e0e38a454088e511ba3164565845108a62c6458e85f0827b176c2b98a9b0676012c3a2866f122a070c09e813b02da039438388df11ca23745ce8b1917a2029c2f78cc508822a042448b830a1d1d16014857b0e8e0bec38388e5163217c42f782150882097c24488f30f82143c27186468bb715cc54d8947138e11ac2ed85530a8e29c4714895a8bb71a7434d86810ae62a6c19d804b1312271c23585770e8e29c43388d230e0e00a446f88dd11ce2d845e888a10bb603946628a810af203f400d45db827204ec05d81a70a36) (q (ReplayFast.packedGroup 6 0x2e7458c88a110822f645d588d512ea15341a98aed09b218ba141ca4f147e27cc69583b10b1e0a0a635c7271575317e3ac8c2797e21d1a606ceab15752ff616a823897432a943458aa891e723cc13b82d71a352d160488e8091d729d405e89ec8bef065c3418ab6803b28a451689f1144a288c225822109fe0bac00e85f69017108453146478df6009a2cbc42118d62f222aac00f11d5075674f8ab0832b036c19c8555032906463938a24819f163c2e540af8d8a191a013c0cf004e3a62034c4ff155e1a0c4e5894b15062f2422588b90ee221b445088d308ee13ec7638ceb0b91009e0138511019e28dc25b8ab9155e00b43348e910bce29341e58a1f06ce075441e8a04804f033c74c8027028600b2013c0cf1d3201a40578027019e2abc2cb8a83146e293450f8367154e272c4c6894b0aee29cc1ce880a804f01a401380af828200b2013c0cf155e12dc55c8597150628dc5268a1f06ce2a9c32c865b0c66272c4c6894b0aee29cc1ce88e3032202bc2e882e3004e1452034c0cf146e01a474b4ad58a2e2b3e06585788fdf1fbc0fb4069805a050c03448e381ea030c6ea480b9a76030c56a46719d0a11fa057c39d1a76064406582df182a02bc400828c80d31d1c3388d23051215f40678a4d005a15dc5398aaf154e28dc25b8ab9139626344a5880b190a1ddc253826b11c61bfc054806915060e7450f83671a76032c56780af86ce0e7474285150ba621ec32c8ad7168a305456f80af06a92b5669d80cb08fe3a14567c2df032101a601685770ae618a4034862a83230c3c5fe881b0322205212ec7470e5a09724aaca1b18362922484c729140121165168a271412288c3c589d68e7f13a4255434f9556292476f8a00819f15cc1a785110e8e19f4067825d841a179a067c02d096e033c2b9834f0a221cfc3a3867d1d221c2460688e51632179c0f1825d1496291c4f98e5514911cfe3a3867d0a2208242f345978dfe00b21a7c4b70c56033c016873f0eaa15dc3a38ea90722165c38388df16c20d3c422870711be2d845ce87291436009455189c3130a29bc48485d491e328bc6bb8a348fd729f43418a808e7f12dc3a382890aee033c01686ff1d521cfc394870711ba2f4456b88e5163200945518aab138626145378a4914fe106c56a473f8e0e23745e888e51632237c5b08025145e258c5188a35133e28b45138a331452193c20d8683105a183c5748b3b1a9e2c742c8852a8e5729b44b789ab1922299221dc72914350d3e0128a2f12c628d44cf8a27146628244848d768567285c3e38df11439033e25b80cf0c5600b474886690a22179c0f183cb120e190c38488e516321ff434081f904ba291c2a689f284bb237456b88df173e306c5678a1883f328c451a89f114460bac62f40cf819e14440eacc350e8d033e2b9802d028600b40fc80cf02831cfc4e240cf8e8e19c42be8577005a07e435f86bd0d0212dc11d86330e6a097437f88870e0e0d9414f88df15ca1cac38388df173e3b0c46e8bd111ca2c645b082890c660d3c0be80cf142e28644cd895f141e28442f88b3b105a0502067c70711be2e7c76182b311ca2c6460d843b073a35ac38388e90be623745e88ad711ca2c6446f87e5173e2d845ce83dd019e07521a7c70711ba2f4456b88e51632237c5b08cb9069d033e0b180ce887700340f685f115410ace38388dd17a22b5c4728b1911be2d8464d425d83f21cfc01641f9805a09740a1c75512fd05061148d4e819f1c1c46f8b9f1d8623a42f988dd17a22b5c4728b1916c205041a983db0d42033c50b8a19143a257c5078a1103ee0b8c5f58b3b0285033e38388e90be61a841a98d6b015a051c3e787d10f6e1fac3be81f9019e260453685790875097612e870684e30e74032425d805a15dc25b862904e201a637f89c5005a1d1c2bd857d0e5a1cbc10380291a460acc048850f184e255c04483210636034412e80688567081c4b28955001e35b2138c8df005a15dc25b86330e6a1cac37f880b190a1294253827083ab0d9c58981d505660d52138c8df173e3b0c46e8bd115ae239458c8b610e8e1cb439789651a460d3c0be8089015223c41388a0a91e3237c5cf8ec311ba2f4456b88e516322d844788271873a09c2478ca45148e259c4d18c7714790d3e0078083133a31bc4388849005e23bc1a78ba090171d1c2be8887082f0a7c3bb42718512237c5cf8ec311d217cc46e8bd115ae239458c8ca116c20d4c0a081e304e2285c50c8a1d12be283c508851517d62cec70485d1135109c647485f306a60a2446f87e516c22c4c1b382dd07ba35ac157816304d60d540a387cf0fa21edc3be80cf15422fac53640cf91ba2b5c4728b1911be2d8446a80cf082e1de41138326819f29ac53483a1019d0756761835302821a840ea8a171432257c5078a1117d62cec70488f106510756350835316260d9c1ee8d6b06aa058c0ea8271100e2014400879d0fd6202c0fc82ef0cb2174c211841914da25bc56a8a64993729145238967134628f45058c77947e3b8c1a7cb3b069d05061a98c1b142e28644af8a0f142205045a9472b973e2d845ce8a2f123e267c5138a0914461cac5f58aeb11321df2362c091011e1b12636c0911cc1317e6f489f0986b082468a4c0d9dba28c451a8683146525562528954828b05145604bbb88a61d120a2c1450cb6) (ReplayFast.packedGroup 6 0x1d8c57b42ad881a20e2030c2ad00c1300e3948ab50e4e050c55e4b4395da3054560822515cd07062c881c091170cec2ee48839b42109a41fc6db0b7e0f7a40ec28f052e30dc2df86dc903734d43d281eb0ee90e7e1cf81af1bd51eae38388df173e306c0f188e90be634844728b19173a0d9c6b580cb018625cc4d7892f0ce2205453d85790f552056575847f03da19646998c150d1a387457345458a8a17a22bcc6690bc510ee21d80bd0ff229cc54e8a1f149a0d9c4458579019634ea3d8c591035e170a112c68f044a17c22bcc63306ce29cc2bc8669110515e655c836714e62a0c55789cb131a252c553857901860c4440d8815103a2e7c5828b1917a22db441f8b3b0a3234843d885d50cb619c469a47b183ea17443078d348af30d9c2bc881b102a20745cf8b0516322f445b6883f08fe2cec5f58d210cb6305436986718d1e002c2f8457986ce0c4418781f503da15e43d886590ce11ec61b38c1515da21bc57384510f6221046908497117217d42f7800b0f5f1a3456044978fc61ebc294858d092d1ec62288bd50ee21ec459d849695932ae44e5898d154e193c23f48f38f5234ca139c0c317d62bac0f6857904e510ee05e87f90d9a10ec373866311e628c451b8a27145a28a45118a0914721c2c2c788df11ba239c5ce8b61173e2d6c5e888a1198a14a46ca84530d3a258c4cf891f0c6607fc5178af10bc107fe0ff8aeb000203cc699469d87521a7439e48f3817a10ec37386630d9a1fe47388e9b11e6245e3938a4e91e7355c31983670e16237c5ce8b61173e306c5a183111a3a078c06185e30e4e26444e781ff155110ee05e87f90876247c4cf8a31146e289c4b18a29144628cc504870b11be239446e8b9d16c22e7c58c8ad717a21c9451c8751113230b446d8a2f0ce62b243a3851505520db246dcbeb15d62cec60a86d30d331a64419443b8e96343c21d888b06ce1c2c46f8b9f18360c4444c80c303c61fe43d5870b11be2e7c5a188dd17a22d845ce86cd1b261ca44e181ff154619cc57885e8911702f474b474b8e5229ba0ffcbeb02432bac462847e817b15cc37d81211a521bdc05e81ff0ff214246068e9f11b63aba284c6690bc233ac2f141ff9a52048437b8509138a07fc19c87470e5e1cb418e831b01a20a741008ae50c86022c3a5487797aa3b22284c0bd0dee34a44e081210ff207fc126891683ff02f437b8d291382222a05ec6f71a5204843fc80bd0c8e08dc3fc8d29017a191c4e286f708d607fc19c87470e5e1cb418e831b01a20a7410085088c8f19a41e585e283ff1bdc4f68d2902422aec54f8a75150a27045548a4f036e273c4a78a391ba22d340778823105222d45b08b9710822fac08a8e0907ba300c65c40bd8dee34a44e081210ff2399405e824d0c8e19a40ff46478dee04843fc8d291382399405e824d0c8e2ac2126c8770cd209342f14877868215740258b89138215ec2be87470e5e1cb443b81fb09c623cc24888250c91348e50a8de713a9330e54089e91c52311a475ca65147a2d344ed488b8e4e348a1acc9e50e8a17c205eca75017a28e211bca75046e2aea05ec9ed144202f4527423795522a145588a9f1116298a0f0ce4514e904a63278cd082431bdc3fc87591a52347c33187590e661d1c14f8ae50ae6352c37d82a5198600fc37686ab05520d644758b890aba08dc391848d024204a432481e10ada02e401c48eb8eb2198c3998c5f0ae61bec1b289211a46355c39388ea9a9715ec2be874712621ccc152850d8dea330c2864d298dee3942691ca2d1452288c51c84f513ad347e2bd86731155343e3948a489a1b2cac105826904ca0bdc11c4b2b840a2caa38bc0c90e2d156e2ad83410e45342632686d6817b0d9c05e41ff8bc2178c25d820903fe057a682c68f158133ae25d8ce39d62021c3244ccd81de08843c24cb980920da46824cb38c1e209a070c0b502da0382657ca9f18d71c9454c4c118996130c37a47f98aee0072388ca310e522aaa123ca4513e608840f982470ff21532013ca170c9e286a00ec0270dee0072067c57b0e8e0f541558732803b15cc01380cf0df63a2430a861d0c361c446068c6b1cca1a2c10b801c8e231c442b8425d84ba15c62b88ac8819f15cc01386fb019d245e10b89f1144631ac7768c0c819f009c06786270c460754323ccb318190a0e2f98834819f191c01380cf0c42245c6358e5113820a0a48bc9171559033e06781d491b71a2c46d8caf0322108427f8c111cd932be52b859714f1236e5288a6514d226f446d4c6b842e28c248bc027019e188460640cf8ae6191c067891697b328845318de3140d033e73282171452289c51280cf1459191e013857318d62f64313864703aa32e46574bd997b20752635cc6b004d32be6578e3a997331ac4e2875b1967397c657ccaf150a298c53a8a9f1117112c27f888a995f1a2c3938a29144a3bec5164c6b98be28d462f8c6a99371a2c51d8a3f1df6290a5ecc02718be2f646068c770ae61bec1414c7798be1d74199867e983b29fc6628a9897b3009c62f8647138a27043ad8c0d05070a0c51c89f11dda288a141c2830c5b2a7c4fd8eed14850a0e316828318ee2f6477682eb129e26447758edf06d20dac41388b51942183c4208c1d197531de3938a0697b3397432d865904423b7c41e839d1046209c41488b506d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24fc11d81c509fe0b0444e88d311fe2e142e381af059e1a4c34880df05d2196c29e42cf8e7a0f5c36d42c1884222a465b886917aa308428c84791b2e030c022878d15ce07b459341c5952e2ac42c78a5b0e4a2aac126861113c90266382801d158e11d44c586f70e0a00743c2809906b207142c7868b17360b3c44e8ebb08750716160846b03890d665c58b6917690b3e45487fb176a0b3c69c8996859f22d42c7868b15f232920e2c785069a253c4e78a0705d6071442088d306b218cc24a858d0b220b3c347890e8cc31c6c57642cf85d627ac36d864d0b7e0f841ef836507362c2c1678746892b0bac0e2889d03e61e145cd84950d1e1a3433085a31a1630343678aed1e1e171a330c8a5115e2f443ff85290bda091224acb9b05d6071446989eb1a22196c70a41c583e622a465b87fb101e329c61b824b0192373204cc98b08ea1e1437b81c501322274160858f0d162e6c38f8ebb124e10ea160c785129e273c531871f08e616342c8886710ca2e745b08b2d186e2ebc1608bc8813322a44348bd50ee22ed404c8b3b08e6298c6628bb10e8a2eaa239c44b108507164c584750f0a0b2437b8705003a0d3423581c5108222744698359049a11cc2c7868b17363aec21d8713092a244a239c23b0f0a253c4e789ed019206dc330858d0b2211cc3478ac10da61e3402481170f8615965ce8b61186d11ce2c681b70f0a3444202865b0aca0dcc2394565836e0324576878f0092159408b44058db20b8c202466193da184607784958f16368c295435991a61e142fb8b8106b2163c3928b9b128610ea1acc8d30bee2e0468888bf0f0a253c55b864f092907164548bd5176a184412686610b1e33143458bd50ee22cec2f7835919a607145c043598ee223dc1ac466191ee27b2308c7710bee17bc22086110b1e198439289c28cc32f5429587710bde11442f88b3b11522ed458e46119152189c55b88f70c9e27b42e9804b0aba198223ac98b0dee0b245568e2908ea280c0f98611181233045934611953638a45cd89c7128e2aec55687871082227447f8725128a1cf43088bd7118a12d4196461183e6168c30888a5115a22bc1b88bd116da1ffc40f852917d62c8c2f68aed1b9a362a3c3c1f3138e251c45488b50ee2175c2a5841b11f511d616486f713162a6c7148b9b155a271c4a38abb0476311444e872515661e1c7118a5f0a52108467d8889111a2e745b0886b0ba62c9c6108475052e2eb23c3c2c90dee38a454d824d0f0e27a2126c627049931164e38947179f22d45ea8b6b8a522be6229895c93170b2437b8a6514da29a44c58a7493d737042d1498b94e21a2c2c78a3d135624ac63988ff116a1dc45d8854b12bb114447dc3a715ed0d260db87b1130e031c1a48516880b06dc06484050b861f0c3c58117031a311247bccb7181d228e6598e02907b0b8c36c4785806e00cc01a8784892b1b6436b82e905c613dc4148591173632943ce805f08a2201c43984950c7609bc0eb80010be22f3c23f482989ee1a0c5608987100620240658b9b1afe2dac258887b0c762cb40eb8ae882df05bc0ab88a282df1afc13f816f094e192a390c5ef0a22114c2dd884e8a232f242f78d1108a2109221dcca508a6227446988ff170a1a741a586d312ba3052164c705003a1d6447b40bd959e0c3a00ec0bd146e39c400e80bd1ac228da00ec0bd146e007473842c58cd20f2c32385110bcd007605e843b143e00743fc8a370c8e3a5a034c06914c106c61348265059208e200ec0bd0876287c5398a37184e2a745418aa70e522ad4081801d0b1a16445268ab9146e2abc4c689cb129606c45028af9107a208c413836b06d22d8458c8beb0a9a2bb468241b1949a28dc1ce8ab9155e26344e5894b058a0cd44f581b7169a03bc0d88823104e20a445a80bf018e2d8458c87e310822fac29683df08a20ba45a142c58e8e1cbc3a141b1836e2d3439081b0803b02f45538a830876287c51b8c2715722a743948ab5149a0b1400e8a0486a315a43a3872d1315007651b8a73149a319c4f58335155e00746d942c5873a2abc4c689cb05d62be441e88fb0442209c1a8868f058936ce51b8a4d18ce27ac55c871f14c226344e5894b1b66012c05d851710f62d845968bd1113614ac2948b3b1b2a1ec42e080f50882114427984fd1686122c32d841316d536ce4e287470e5e340a613c751184d31de74489c118ed362644488b31af314ac65fcb1d15d123ee1758edf104e20a445a87fd16321f8c4208b3b11f630c465f4d618eaa1ca44bf8ab49aaf2b5c5e88c2d064e14a411382549a9f31344f646f38cd215e40438642898b1bcc26286ec9a971ca451843f3867e15741f94ced801e004c6764d2981ee243a094c6830251256e334895a99db00444774ceb8d0629ba65cc7590c2a347a601c2fb0412222a21dc5730875254e2478953092110ee05e8a37180610ea61bcbeb181a30be6bf8aec981b196c336491d8d1e20ca21dc0bd146e0c2c21d47318e622bd21c6c38d123917de36685f697e31d7c5f8893495ef0ca407b80f51ac126a62ec89a890fb0d4c43e48fb981223ea571c6f91b851cae495872a8e631cc4617495180e22b8a458c07111611bc64a88cec82df1afc0b7429385f60a4a2fbc5eb0bed1b8633c86f089ab0d3437044b1896213523d3c0930f4d068625881a09073) (ReplayFast.packedGroup 6 0x1d1c1e58ee516ce055c693871d171a09d43a485e8805319a41e585e70052178a00fc705003a01ac076801f150a01ac382801d1972026409ac72514fd026633481bd0e5e1d1c13e8e4b121a15b41af401f80d61c1400e8099003e28640768a470e0a007455881350d0232e40cb86691e16190a09aca97156232e4556858f173626fc4c0893f18b60e9c47f8903120a32dc40788b517aa22842f98c2d064e0ca42948b850f5203d43cc813504461dd40c4c4030a2904d649f8981130e170200fc705003a01ac00f8cb901da062455d8135032d06260768cb9026a17da00fc06b0e0a007400f8cb901da293c3928a49026b19a4076836e803f0adc382801d00d603b40c488ff041e01ac00f818911fe234c0f7813509fe3bec36d82eb140d07be00f818911fe0264035813511fe316c50382eb1322253c53188d3113a210462786db03de27b40db821f1bbe0d220f7c8d305d61b6c627864d108230c430d81090bc2104c3a381ef051216fc10f83e106e6261a0f7c8d305d61b6c27e8b8104422e6c28a887b11022cb456b87fd04ca20b41958d1903dd007e0358705003a03b400f421f87460b8c1ef401f803e062447f820f98b6288209accb901d32aec71489450e79007e03580990312234c00f8705003a03b4074404989fe0122074c0e9159a21ea074cd7f1df6112c2358bc9117222ec43687e310561ba46048c2d0b1a32e44e78991129e2aec57d8134803f0264035818911fe1c1400e801f01da03a443d8885165a2b5c5e8881f04ca316c5318c2d1132273c4a78d930e0a00741a68cb9049a2aec55b8ae916762c741148b170f361e7c0e6c7d1029103a6382801d00d602640c488ff003e03b462d861d14c6157465c82bc80932bec36d401f847603b40e680c9036e083c43d8885165a2f443e4881f04ca364c00f878b022e03a4024878d15ce17c40e98b22841f303c0e6cc5b13d906260358705003a22d45ea87710312290c4d1892301da293c2c78cc5181214a422081cd13e6256407b822101ea0c9c1d98254839b28ec30d80e501de276465c81cc831301ac0c4820f043e288436687711dd22f5450a858f1812283430d8529088233140728d23039b0d04025855d16fa36ac24781cd0866024428742bd95e2012c6d5849109be2fd4287421f843e0ade3828ac7003907be3c68c15008e07bc125421f8ee22f24035809903121dc44168bd51b2632dc5c585cf0a2a356c13282b70136087a15bcae7109e001c44184fd190e236208acc430229099622885ee843f1dc45ea88b5185a17bc2f88b3b08a22c5a0c4c099041e2f5445a8cb700d62e2c0c4420f8e0a0074076806a831332e44e38abb1c522daa04cc06b0e0a00745368099031223fc10f8a3d14d2316c107418980d602640c48705003a29b410fc68b041f03b453a418980d61c1400e80ed147a29d43b888b514da26ac495854b12ba17ba076c74f0379026665c8a7080d70b2437b806b1336257c48d8a19142228545058a17143a28846aa858f194a026444e8d950875026622884531236266c04c406b85921bdc0358aa9154229146b98ba101da23fc63940ed94f626ec49d8bcf154101ae4c582c90dee1c1400e834d00d6291c51f8a4f1486248c4b389a3149634ac2c780ed13e607cc132889d11a623fc5c2873d056e196c0c480cb1afe170c4428165041d06260f9858f194a11442298aed0f3a305441b837503122b04494821f057a22cc45d87ad173e3574573418983160624662888d11222c643cf8d2c856f168c36b86d9114a22b415b82e717a22db46628d7f0316261a132c58f194a114422988a9196e2f543b88c0d1a1630dc6bf8cc5125225643cc8ac101e61dd2076c06b147e291c1648a4b1316290c37b8a4f1a56163c652845108a6326c4d189230e0a00741a6823b01da227446988ff170a1c9439e8a49049a276406482c104ca1b6432d879d106e0dd46264265856e09943c042c18366170a132c1f5181a0a44457820f903e0c52076c9a3124602665ea8771087e3312035c98b05921bdc035892f135e25cc53e8a79150a2a04345809909fe334432c80ed113a234c36d81c50b2a164c38d8afa838b23fc469889d059e171a076c42113290266164806b150229f437b8a850d16262c04c8db113ed026653c8a8514a6026447f80ed0b2608ec469889d10822a0453e868b12e626bc0e281b506e61724279820f13ba1164202420f8c4e012c2ae8952838b29e454285930b2a2a0453e868b1a2225cc4d7892f15f61b6c36c85bf0cb6261c1d483de81db2a0453e8cbd1509026654089af125e22a43fd880f181a02644fb81f305d6342c125820f15da1e3c5918046813329f45428a810ee22eac10a8a530c4e0264025834104ca099c1518746813323dc4ee406b93160b2437b8475013224fc4c08a971562163c5cd81c513fe0bac03580ed113a234c1ac8b850a7a1a4c348849481db10840f988ca80d727fc17581f31562163c5cd89bf130224fc1608841113a2e141ac86930d2212542ea88a5115a22bc5e88b6d172e1ffc40f824b0c22011c06480ed00d634d2308c9bf130224fc3c6878f0da62bb40d783711b39125632d86cf158a037a1acc8ff11a60bac2c7834b0e7a1b6c62783a90cb6261a160c2eb03e622a43fd880f1a16329c12580c9008e25243c741c5952e2ac42c78b9b1302)) (q (ReplayFast.packedGroup 6 0x32942dd8b6109a6173c407852b111a22446508b1910562ba4410c45108a636f41138c2d109e09544418d2e901f173c5b08683194a114422989cb131a252c1588b1d01ee2ba4560877110a2234c44185148b771a0c652845108a6272c4a58d8889a72ae4553864f155e1a0c4e5894b173a199456485a50caa000402f879d10e6201c13784d283d316a437e858b0b762a6c5408ab314962874556870b11be239446e88e716322b5c5e888a10a5214ac2d48a8108a2114c2bb89471312271c53882b10b162c740ec86390be107662298b61173630b407a8255158207640f48aed0ff7382c2e045bb8b521e342dd87c38f1e29fa2ddc78d0dfa15dc2a1858b0e0e237c47288dd11ce2d8458c8bd111422e2c2948d931d762b5c2dd8a49155628cc3a5c45308a227422ddc58b17a214ac4108d4a8a871d2c513446d88a6150a159c7d30f620202139c821148d029e15880f31d9e1f0c38388e711423aec46e8bd111ca2c6446f8b9f16c22e740538a6f1286261453f8a4915462aac51989551afe0d9c1398d6a814f1c1c47388a11d76237456b88e5163232843fd846d0e0e237c5cf8b61173a23746bb8c41014e25cc5148a3f159e3402053cbd11b2614ac6bf80a681e71c1c47388a11d7623745e88ad711ca2c6446f8b61173a0ac40138a711312251c5408ab3149628745528aad1afe2fac59d85a50b763052013c70711ce228475d88dd17a2239458c8ca111be2e744078a1b12be246c50a87c7004e282c50c8a1714220acc2f88d1104ca2b2c6ca84530a560ba457d8be5182a03cc573480f869a1c1c47388a11d76237c5b08b9d0e6a203c5378943154635fc6068beb1c29203e38388e711423aec46e8bd115ae239458c8ca10ff6203c49d8a7b154214a4417c52b10432eec574480f8e0e239c45088e51632237c5ce864f1882169432a85d908361ffc53e8a790fd628fc58a861b1b2a13dc60a885908a91ffe6bb81ed0e0e237c5ce864f0bb219542d28c41069a23745e8866516c2364c294852b159e35fc16f8c1501e620044378d3504de1a1c26947fb92de29a45328a3d14d629b459086830e411f263948a348f87286c3948a088f1f1ca451446958aee16a42c5878d0dfa007438388dd17a21a52269c63b09a6174a3c6c3c309051e2e5328a7114a22f3453643f7952e295c6048a7883df07bc534412587f604941fb47878096098a3c2c06113990d1e1a382608ecb082413043038c0a0c0a3a4c33b10411d161e18b3e8e633244341826482ef05dc4f241ad835a261a269c4d303411c7e25985c08e3b1a0c57486d9051e26b238dc20d1a290ad627f8ec71b0e214c68885ef056a305422486d28e2b2f2453c47138eaa2b82134c2fd040e09a21b6c20d06d91b0652d8a97174a2ab2333c1af15f518b606d83228c37193c5bd4611837e32c22f4cab515322e9452e450f836a0f721c0ce7b07020a741b041cb8396325a178c5ad0b5e004a0e5c175039509c613889c885b709dc17882da89bf112c66644958a522a02241c56b16121d1a21fc43f14e111d613e86670c8511665278ce9140d10fe3428a6e885f398c52744058b1e2ce462d43838df20d021bac7650c46156a1b7cb0d06bf10bc216808c86b33c1c55140a1814228821a4ca75150a353c51043418ae6007a19bc17307fd0c5613e866b0c910c0e2f282ab0bc10b3e4a1898513862bba164c93b12fa26ec57742b78472099a13acb5706c1093637a86eb059a0c0a11bc57d126108d610a81e304c50846247848d0982143a107ca2d14d2290c4f08a1506ce2ffa0f7ca951536295c60c8a9883c31c9c5114199944a0edc4f8406b94ea2ac45548a9f1576298c0948ab6805315f43a3867b0f41007e37d8705003a007c0358029150a007c4e081348053007c490802918ee007a014c01f0e0a0074014806b877a1cc2014c06b195e01ac6b4801f0e0a007471c8747054e01ac014819914422aa411b81e1067a0cfc50386c113d907863ae8e390e8e0a9c1bf82a11a4e0aac1fb83ff07760ee4083882f191e15745c487231c7e2b8c241842e8333163c0f0833f0e620e6c107819910ee23fa0ccc33f067a163c107819911fe2f543b88c9903de330a0f0c75d06fe0fdc1ff839b034e06662c78ba9041d01ae4e0801e80533a2400fc6f700d62a1409a801f0e0a007462f8029046a00a462f819880d7007c62f806b04ea1c1400e801f03c20e143a7873300de1d1c06782a11a4e3b920f0c1e10e0a007400f8385002a15f43a382011dc9083e2c782bc83c31c1400e801f070a09d40f081571a4e0a1c6e2829d049a1cca0f0c705003a007c1c2827500d6083c0f082b702aa053c77281e306ee08445fb82ab07360f34399808b0ada0b3c38a896101760b2428b858f1c5221ec5588ab7140e2cb472a42cf952e18b454d42c98a2e2f4c43d888108822d6c582841108260af42eb8aa8857b065c39e42b7850e0d84038806d06ee30a2107c705003a0e141078e2c84eb007c62f801f04ea1d3c4e2427580d61c1400e801f04ea06661408015070a2fdc5f98361029e2454772890d033109d6382801d003e08d61c289c5046a093638a831a846b083c10882ab0469083e103874680d71c1400e806b003d07be4c181779caa274a076c61d066e05da04cc38316ce0c7410680d700e501ae2b8838501da00a4396857b0afa) (q (ReplayFast.packedGroup 6 0x36544e889c903d6155433488f883d703d4229845101ee2c5c38388e51632237c5b08beb03d61a3c2f841298252050c1a844958e0e23745e8852908a2239458c8b3b0a5607ac213447b88f629921a8c1290dce131437e8350872719a41c9857886a315dc2c5812902de16a400e870711ce228446e8bd111be0ac424a80370a86290c51f8a470a56311c07b845306a22d845058d7f0202170a2a1c4950e6a15dc2c585a9056204a4319816f003a1c1c46e8bd111ce228475d850315ae150c4a38a81155a3adc229845115ed150e01b87350aee162c2d482b1025218cc0b7801d0e0e23745e888e711423aec28188e90be62b5c4728b191942237c5cf8b9d0bca29f44978a791b2a0e7419383291d7e17b42ee854314a624bc1b3830f062234843d580ab102a187c53d45e5806e1cd42bb858b0b520ac4094863302de007438388dd17a2239c4508ebb0a062b5c46f8b61171614443a5870711ce22842c58d9511ba2f4429588df16c22e2c47485f315ae2e7c158839d064e03d407b800d06a228622afc4d916f5003601b83670f52361400687f51a65144601b874b152d125639a85770b1616a415881290c6605bc00e870711ba2f4447388a11d76140c47485f315ae239458c88df173e12542948a7d125e25cc53c8a3f073a0c9c6ca82270a22150e1a88a108a230e7469087a91a661a342f7450392c628c451485290a56114c69444c5825205bc2d485770dfa0074158858b14ca29b423dca2706b326ac4958eb30e1e237456b8bd1064e0ca411380f501ee0954294435186a2271217cc57d0eed04a609485a90aee1bf41ac82f900390d662d4835914fe04a417c878e86b304a4490812905f23b3c09486fd0b160ac411a8e910e0e23745e8852b11ce228475d85291b26237c5b08b8b11ca2c641ac8a9915562a8c59d8beb03d61dcc28b435982521bf417c834597a21ca451884510fdd0be61df8482846b0f442bb8a6914de29c45368e9103971a0c53587070c9e35dc46f88e5173a328458c8c410db22ba4288828f047a215417641298dee04a42d485770dfa12dc0e5878d003a0d142bb8a65145228fc53e8c2714220d9c385839d1b4a237c46e8d7513ba2e7c56b89090096306c19382f904690d1637e85a90aee1e3400e82b10b161c2c46e834517a2250c4e18a49155628cc295839d01ea355a1a2c5770b1604a435a86fd096e1e343a88c270a86072c23586cd11be237447388a11d76352c34a880f06b22f44294845108a6364c5b08b8b15ae2e74158834513a228221a2cd950e520d1451743599aa233d21a2c6550b4a017c57688790a05072e0948c270f1a04a437e84b70d6a16b43a884c505f2347c2bb847b0bca0d140e5872906b1072e02885a90aee157c2d781ca8bcb28dc5178a2512822d4223dca73147a289c5358a0f19ba27d21fbc6fd068107a64c38cba825315dc1c186fd025215dc2d4878d003904a62d486fd03d215dc2c5812907ee29f449789af12e6299453c8a7f15021fac51f870711ca239c6508b1911422c542ee8a530e0e239458c8a7f08f6082c30f866708261792333cb7501762dcc3c745dd9b2a13fc67d8d870892199a1fbc1e90252173c37e830b0aee0ac42c583f714de1c1c4c289c3153229242ee8aaa87ef04a42e786fd03d20c2c2bb82b10b160fdc53889c713122a6c5258aad0e0e177647288dd11ce2c645e888a1167614ac2948c091b2a1144213c70711ce228446e8bd1188e03dc07a8ac10f6a21440668b750e3e109a1fbc5a90dfa213c2c5870711ba2f4447388a11d76237c5b08b8b11ca2c64650812903d20ac41fb870711ba2f44294852b11be2d845c588e5163220dc235870711ce228446e8bd111ca32841858a97148e3b246ca886509ee1a1c67986db13fe0b74105861f066a1772432c70711ba2f4429580f501ee311c6c9852915821e943da8b35019a115c15d8b7487ef364c294852b1cce0fdc07b88371b2a296c67d84470a7a194c06f484f8dfa15dc2c58a6d0d062d6422984510e0e26ac49588e511ba2c645e88d78825316a437e85770b161c1c46f88e511ce2e746508b1911423aec4278a7d125e299453c8a7f15021fac51f8a7b1ace04a46ca8b150c363444327841b09ee1b6422a82e9193d213e2bb858b0dfa1c1c47388a11d7623745e888e51632237c5b081e906160ac43f38b8b0a5214ac6c9884f15662a645248aab1546365459d8beb03d7114407b80f51686095432d81eb1871213e37e85770b521c1c46e8bd10b1607a418587e711be2d845c586c108d6239c4508ebb11ca2c645ce884f15362ab45528b3b0caa2c3a427c6fd0aee1c1c46e8bd10b1607a418587e70a5614a446f8b611716239c4508ebb11ca2c644278aa1106f2cec41b484f8dfa15dc38388dd17a2162c0f4830b0fce14ac46f8b611716239c4508ebb11ca2c645ce8c4108361e3439487ef94622cec65f47e78e0e239458c8ca111be2e745348a6f147a29c45368a6b0c9e35dc620868315d2144462786d917ca215c17487ee8d831c1c47388a11d7623745e888e51632237c5ce87e70d8238f45da85290a562cec711883788a232fa407c729144514f627f84470a7a199e33385c68d2b1ca451641e98aee16a434a86fd03d22ad454e8a1f149a00741a68ab9155e1a0c2bb8a730b1616a45418b9b139626344a5846b0562) (ReplayFast.packedGroup 6 0x16442c6808102521f4a095c5770b521f0441284a7093e00fc1ea8543090e158c0958131063904a62c6839d13a2000c09444978836125a24ac735056215dc29286fd008a0074319870711ba2f446c988df16c22e2c56b8494888f1c1c46e8bd11b2623a42f98ad711ca328446f8b61137e28c45508beb073a2d345af832913ca085407b80f5025214a411284f7088e136467986db14b627fc16e804b066a099a112cb8b044a2b02178c70711ba2f446c988df16c22e2c56b88e516322a5c4db8a2d0a2214a41f18b3b0b39064e38388df16c22e2c47485f311ce228446e8bd115ae2e7c006819309a60bc404d899b106a267a178c58d0b221c1c46e8bd11b26237c5b08b8b01022b043e9850305e2285a281c70711d217cc46e8ad711ca328446f8b9f1a3a306c40e8d33044e2d7a269cd930a4a3aec24ac5290e96140a0c9c70711ba2f446c988df16c22e2c47485f315ae239458c8b9f136e28b454a8a150a2234741ce85ef03261b44589400d937e2a5c5188a19073a2d7c61683671a3a238c094800d0a51029e0798ecf0dfa15dc292804501e6007438388dd17a2364c4728b1910d6237c5b083d105621c4459d84d313862a645198aa317d611cc05384950b222b0446f8b6117160bc61ce82f0892b0c2c4e188dd17a2364c46f8b611716239c45082b11b2a1252053c5250e0e239458c88dd17a22cec6c988df16c22e2c5ce82b10c06029a269c0450aee149437e80f3003a1c1c4728b1911ba2f441e887111676364c46f8b6117162b5c65082b1162a1a0c5c084d30b760c2c2ee859101021fb43948a2f11e2193c38e45dd8e0e2394650868317022c6458a8ae911be2d845c588dd17a20da22ddc5250e0e2394650868317022c645e688dd17a22cec6c988df16c22e2c15880a70b222b043948a2f0aca2822269c511145903ce02286fd056205bc0798a9d156a16bc50f82d309a501a6014806889a72abc55c8683139626344a5834d154e193c26985910b1a2b042b288d11a221b5c36c82e915f620a46bf8b6d1181134e5578ab90d060d3465284d30b7516be1c284c489a72d846bf84d2878716443bd885711063272024c4fb009103ce07982d38b5e06f2079c045078605bc1e886fd0aee0ac438388df11ca23745ce8b6116322f445c58d930bba1a041698bf701e608dc59d846d0c07270c54c8ab31546286c2c88c37158111b638388e51632237c5ce8b61171623745e88d93046e17c45e485ef16762e7c56385910c06271c23646038b221c1c46e8bd11b2623946508b8101022b043f6870711ca32845c08527163223745e88d9311be2d845c58ad71caa20b42f28821142d179638388e90be6239465088df16c22e746bb8c37103a07da11bc9bf15562a8432a82368bbb0f0c090874d0b5f1cbc262446d954a28741a8cd7f11b508de5558a97154228642c8858d0b4a35fc57740f38a4a1b0423580f2808b1bf42bb82b114e629a45368045147a050c4908e9114de072c53840458dfa048423687f9008a1ad411ac75106a20b2c11b86ec808b15dc23686fd0ff229a411a858d14e601142d78577144e191c2bc8a0f03c6180a2d7c57714e229cc5138a6d12de26ac4958a6f0d0616b638788e511ba2c6456b826513a101162bb8a730dfa11b451381210ff20f4453482350b1a26ac158896f0b221e943c88a6d125614940498a6b0e0e0fdc47288dd0d7e21ac56b88eb1d663b7c5a689d1134e01142008bbf007e294402585430b520b4432545a9990a1d322a1c7c1196911b615885770dfa29b4539812102de0f0c1a8846d07ed13163a2874688db15dc0b78a6f07860d4453886830e0e233c4728a51163217c42bb8be70053187c01443f794da29bc538868314e629a44b789ab14d61c1c32788e511ba302c6508b1915ae1c8211ac57714e61bf415883f7147a050c490823487ef0fdc37e857714da29cc29282b107a211ea1fbc6fd0aee29b4539812107860d44538816f14de1a0c5ac83c306a229c44d5892b14e61c1c47288dd16322f44417436988a211b21a8c6b50ea21d32178c8df11d22d842f98beb044b382411241298b1a164438588df11ba23a45b087e515ae2f442f98b8b1b2638241a9879b15821b4c3e8814702520c9c1458b4d05663052145c36907b60a2c1aa42b38f361ee438588df173e2d8402e8c011a8e03340e98c1a844b0d4c57d8aed06d20f6a094c70b11d217cc4728ca111be2d8451a8a2f17d62bb440e865b187104862bb83f70241001e3838ba511be239446e88e7193a2d8458c8bd111420aec38f85170a5614a46238d650b8603dc2298163020207ac1128006824304a42d685af0dfa020c3d18b250aee16b42d78ced0b5231bc00882f1001e212441d802f0b160d4400d8c27133a1c2c46f88e511ba2e745b08b9f16322f446bf852b0a5203d407b845308a20acc0328e910aaa2fac46d8120856715dc6768c27133a1c2c46e8ad715ee03dc46f8b611afe239c4508bd111ca2c645cf8b9d0e6a0f444e883a304e22b6415988db0aa90d462bb85ad0b5e33b42d48c6f00220bc40078849107600bc2c5870711be23745b08bd10a5614a41a880651d2215242aa899d1afe07aa1a8c2f10b5e16b400780110aee33b438388e51632212441d85a918de162c46e8bd10a5603d4294845308a203dc58b8ae911ae239c4508ad7005e)))) (q (q (ReplayFast.packedGroup 6 0x70472a882d04520da45608029078500c65508d7703c60eba015c70711be2d845c588dd17a2239458c8ca1158e011409080310b3a1a0c58a8ae9167615545c083690a9a20b411484d31ade00a63f485e4804f1bf438588df11ca23745b08ca116322f4401385cf00562e2c01b8ac70052291c4d188cf0d0609945748b3b04522c7411b40318b3a020a014c6fd02421c2c4728b1911ba2b5c013802b158e2f4401b88df16c22e2c2e78ca1008a04c42668029170203040188a19119e2c541328ae90452064a018c70b11be2d8447485f311ca328426688dd17a22e7c7048b811716070402480310f52194457d805f0db60f7c42b85bf0a2a0aec44140c197022e2c0e081e91afe145c50c80c104ca2c5c57441e997022e2c0e083a3158200c43288ce080632e045c586d90dae382c57d40298242011437e870b11be2d844728ca11632237456b8bd1004e173c0158037158e04c42668b8b173e1b3434186890f8e26fc6168d7f0c6a07a44ff80310052296a018c70b11be2d846bf88dd15ae30b45c588e7114223944358ccb00622bec1948cfb0a4e1ba20f4c24303d100c62358ccb05d20f5c018413197161674008800f0026020c4ce8849119e1a0c58a826515d22cec11482c280571b342bb8a6d1caa1e2c01489f4804f15dc38588e516321b3437e83f7004e291c2b181ea804f15dc38588dd17a200dc5638b7f15ae239458c8ca111be2d845ce8045024200ac266859102622e040138aa1142e233c58a826515d20e8c161cb1d1041009e38588e51942237c5ce86cd0c9e306436c82e308da009a098c2c30d0604c22c8c70b11d217cc46e8ad711ca2c641a984d30e622a82269c70b11d217cc1a988df16c238245ce834d1aee195426986a100f616443ff887c805700ac2cec155078a26d45b8402b8aaa020c4ce81c10b4a1a0c6bf802a87ef1b345368a3d07ee158e34188328a8b261c36d452d8d12337a01bc037006614b44b945118da62b9c07a82c68a0735042f04225873a0fc46ac822489a71c2c47485f31aee1a8446f8b9d0c9e176432a835311ba2f444728ca116c238240158aed0d123564560402b8c9e186c01586d8898b00dc01983e312e5125e3508c38892b1a842ea43af98c62dca17cc42116a22dd40f180bb16e50b6e2108b7482df2dcc18d80bb066a22544ed40f3883a2bba018c70711be239447388e916c221ac45085f30062172410f84ff130e35fc50640458dee01143cb86ff01e605bc02286fd1452050c51f8a7d0e0e0e7446e8ad7064e08546ba89f705f20b6a1a7c8250f82150c4d2848685f30b4435f82f885b71afc16d874685a728b41ce8a4282df1bfc07980450f8503ce37f8121069e011437e80f3150216bc508816f14fe25cc4d7870b11be2e741698d6714f635dc2628acf06ca35aa1a7c577008a336a139c3e30bda0caa11ac6550b4a30ba0c9c3c306d1029e48c820900e5011609086fd01e6029c11a80451d22064c6878a22808b1bf411a812101e6029c0228a4b146a050c76640458aee149437e8045046a007409080f30e0e23745e88d9311be2d845c58ad711ca2c6443588e70ff2029c158809304e618cc35f8143148e288c52189a3148a11cc5f58b3b14760d14095839b069e16443bd88730652164429380f50bea125c58b434f91ba2f446c988df16c22e2c003434593462d845c58a0b0aca0d3a139c5250aee00740908273068a292455583bf0eaa1d3433f86811c3e0cbc50043458a4a15dc00e870711ba2f446c988df16c22e2c4728b1919420ac434a8d4b16761a0c4678b1515d22e0413281f707860d1429542738a4a15dc00e870711ba2f446c988df16c22e2c56b88e516320ac40908273138628cc5518aab1436159459d834f958203dc1d7832884e71c1c46e8bd11b26239465088df16c2203c1df87550e9a1a044bc8b810e5219345048a2f11e22b54605423582421bf407980a7008a0ac40b785af046a291c52189a312ce248c5268a4b149207ac3838683119e173c47288dd19422c645e88b3b162a09941398237878614aa11ac37f098907ae38388df11ca23745ce8b6116322f445c58d9302622cec563823513862a8c50d86031afe14ac0f58528846b1c1c46e8bd11b26237c5b08b8b15ae239458c8ca10d06233c5748265170207dc1e1852b064a2bda0fbc70711ca32845c088df16c22e746bb864f0caa074c36c823d051e0bb43c0880d1afe1fa40fb41318e0e23745e88d9311be2d845c58b9d137e2aac5508a19046e1ffa079c6b5096e08d2053c0f3014e064c0988ece832719a44b28746826315dc29286fd01e6007405381310ff20f44388870711be23745cf8ad703261ca424a81e312aa082c1a74495808a35042a241938aee149437e8045003a1c1c46e8bd11b26237c5b08b8b11ca2c6465085cf0562267c7658a3308d61a0c59d826507861fbc29541318a4a15dc00e87f9145a1c1c46f88e511ba2e7c58c8ad70262191c2bc8cff142904c654b8a9b145a26dc49b8a990a222c52053c0450dfa14942bb80f3003a0ac439a870711be23745b08ad717a22e2c6c982f1014e271c5568a3516be04a41b48528814f1cd415885770a4a1bf402280f3003a0bc438388e711421c6415885770a4a1bf402280f30ff20074053873505e218cc0c984470e0e23745e88d9311be2d845c58ad7092a) (ReplayFast.packedGroup 6 0x1cd42bb80af000604840a186fd0dce16a43fc84a7007e011400d817d0e9a00bc0e880cd0de61c1c46e8ad7098a237c4728bd111d217cc097800710d61ff4319814902520e741a941298e0e23745e8813111be2d845c58ad712220c9c2d682290bda04a429441498dce1bf42d484a7007e1fe40a18577146a28bc2398a2502560d3c4a081f8800f290c169800705e104be5b08b8b137e291c5188ee715422d8470487e517d604bc20d8514825f0ca407a8779006e1f440a3828a819b124c49589ab14d228f45368a27073a1c3c46f88dd15ae0c9c4d38329045203d423d82550b1a1cac204841319ca020e535834f082a2942017c17d0ff208e404480a902a615f439787770e0e021c16b88df11ba239c5b08b9f15ae2f445cb88a116fe00bc28b8515017602e419080e501f60f8c1638845041e0ca4201832b0e322c5c773402f947a29b4513839d11d6269c07d826104c604bc0d2401b84e22724676800f00222c940418065003620ec01788490e0e237c46e88e916c22b5c5e885f31c122d345af83290262070411480f50b5a0acc11240af800604ec3a38741102d01a63408b86806f1e6460a87750a2203d46d7400784520c9a001c00300d2001c4908ece800f000c03487c30aee011437e812100063a443aa86cd015e01a400e870711ca2c6401b84cd11ba2f4446f8b61173a0f4438888d5019a29bc4a189c3153207040a4839b1aea28044bc864d0e8e183c00385170556180c05d831e829313343a6868109d223b413285f101522c5a066c70711ca2c6446a869500621c1c4728b190d32072a034c755077a0dfc399837b0e8d00de637808319da2c94008800f0026235401888d6805715c43a3872d06da3272013c29d0509000e37e8577004e007400188c91571000e09080450dfa009c2bb801d005613345418aaf149a2ad454e89cb131a252c01b8823111222cc46881c11caa28140018a1f070a1a0c58a8699105a0994034825502c202a46b68af7060e09b2001cab5155e2a742bb8a7303820484022802b099a29344e5898d1296000c442881f113201a634180290d32261c56086d70ca22bb2001c4cd1afe070434181e9000500de2bb801d173a2d8401b80688163082c19a831a80d3287c2bb8a7300d22a9c28b80bb0e8e08345b940038d062bdc1938003000a09941148d470ee2234c01440698c9e17540f18b1116e500de5b08aaf0d062934541857714e6272c4a58037111a224458c882b162a1a644168c2d1ab6095201bca830aee29cc5b08a9d1afe1334557801d069a29344c681c1006e02c40348a048163088472a8b1b1afe1a0c57483270ee2234c0f44037973a1b344e5894b154e2b24606865501ea030c3be81cd016100ae2ce8362804f1bf42bb8027005629bc4a1898513862a6453f8a4915662aac61384b70e16286c46f88dd173a2d845cf8ad717a235fc09888c9146605245af8adf154608a40ff402b804e00ac54088c90f1d00ae01386fd019a1fe401586951a961c2c46f88e511ba2e745b08b9f16322f445c5803703821f246138729133e28240a4880f1132236c51741498ea2347a066c0450dfa009c0b7802b158e1c2c46e8bd1006e1c2c46e8bd10262070446f8b611716239458c8b9d0d32033452589a3184e2b645608a0b046a2912066c70b11ba2f4409881c111be2d845c588e915ae239458c8577019a17c4132854d11922d841a689c714062b0458e8b170f9a0ca4054839b029228741c28bf7171a0c1c0b441499afe05243cf40cd9192271c0c98a1d070a271c0c98a1d0e1623745e881310382237c5b08b8b11ce228456b88e5163223a413986390c6e03bc4f480cd044217b458e8a0308120cd420d831b04162a92066c0f501de1b4c3d98b8b0bea1144225852704aa36543d680cd1036109a0c9c70b11ba2f4409881c111be2d845c588e90be6239c4508ad711ca2c645cf8d7f04e618e40c98227064a23ca0c9cb61171617d429381d882df2324556402b8aee29c44648794804f1bf42bb802714de250c4c289c3153229fc5248aab0e16237c46e88e916c22b5c5e885f3038204c40158a33073a16b45a6832713a20fc4704822500060aca098c453109500ae1a6870b11ba2b5c5558a4915321cd401580c184520e8c193402b91ba2f440e089c3130a243a013c6fd0aee009c3c7802b098a1a546a580318e0e23946508683170223745e88b191676099457488cf11be2d845c581c104522c74560852b0fd20f0c3278d770aca1c72015c92b135625bc5348a6d144e28f434185ad00fe16341ac40278d9a1bf42bb80450242009c53287eb14fa1c1c46f88e51c3e2e746508b1913ee2ba41148031099a00ac50880c104160eba060cb150d9a29ec6b3864f1aee306420d871d08aa211c3f6402b947e1b343f58a7d14f215dc532870711ca32840148b19105a237c5cf8973135e24bc44c802b1a6500c62ce8c6e80571c1c47388a111ba2b5c0d783a5065206342e1402985d2194c36c4027804e1bf401485770e1e239458c88e7172e00ac38788df16c22bc412e402b870a29a45368a3d15d22f9c105816e8053009c18586cd0dfa15dc3f38707098a237c4728b6116322e2c0148a47148a1a0c574822903ed00a62bb830b0d9a1f9c01584cd0e0e237c5b08b8b11ba2f444728b1919422b1c01888cf0d062e045748265162a)) (q (ReplayFast.packedGroup 6 0x130c039410786762f7c0ec811d0676012c06d80d101ae04640ff80b303d2123422e810683ff00640fe8b2b045a004408384610d8507a60598429183e01cc17d81e883b3047419d804b0c2607dc0ff87df08c607640688701020d07fe309833b009608bc08e80fb033e06fc044881908be035c247848d098207e660f8b8300e507de11882f704cd07ae282848a823b04740c941e9856e018e049808f05ee099c03183f483b30cec0258819091e12340e184c103a3307c6818072839b35dc76741cb800616cc3a6419386762f7a0bec6050bc105be2de8a85131e31a20a9c58107a905162bb838282870e0c549414184561fcc3fb87f101021634226852882430d04515406b8cd6179c106820502be12f403940458aee28aa018c11b0a6d00ae0a0814300d6048447a857700d604842c58145008a0e3c015870711ba2b5c5e88e530e4a238452e8a0102a6065c70f8aaa805701142c581450006264455b8a9f14ea298c38388e5163205bc015802d1562387c2f88031140e08545428b5d0b56169c17b8c8e8057000c0158a7482df000c53185f7156200ae302802a808b01142c581450e0e23744738b5b15ae2f444508e530e4a3aec1bf894314ba054c0cb82bd15560e6c6a48a7f0b56169c241808282a7162c00186050e0216d453f86c70a5211042ff821507a60c9c2dc839b19ee0d740ab835e808b162c0a283d10006264455b8a9f14ea28845318e7711ca23744738b1915ae2f44450804515621a642e085c309ee301c0a9404580062adc2c586050e0216d454286c70a5211042ff8215064e0e6c3948a3906fe0f4c1ad835d046633dc2dc81570c8a01120b4c1c11509054e05e81010293032c0b28d6a828b000c23581450e4a17a20a2cba5153d02f60c18d7a80d7000c6cf8121000615cc0a280bd000605642bb8003005a0f442c5806b032e1c945378943130a270c54c812f15561c1c1bf8e1f1a92237c47288dd140229fc5ce8b6119422c645ad85ab0b4e24742f882bd010608541cd83b505ee052450d832f171a0fd41338bdf0246229a0a4cd11181a35fc3c0854480d7000c5588991156e2a7c0358a750bee387c327870708d62d640188d770c36237c47284f7173a32843078e4f0db2106c14782ed18fe11520a2c1210aee050c001870107a2162c38388df11ba239c5ce8b6116b62f444508ebb028a1c945378a99154629fc60e8cad188e03dc4c1814914360cc45888bde82932e144a18d7f0292196c57682cf0fb6357a0a4cdef059e07d461c414593222adc5548a75150a393c6bb852b1d6a078c07a8145144236d472841459afe0b7a0a1cab300061c9455d41418006367a090c573024204f60018e50825f394c55b4129835e2f14618412180061dac09e856b0e8e01846ec40cd94ea202c55440bd9c8e2aea057c20d0bc5020e009800f0022235a022c61f06dd000e2b98002805f1c2c46f88dd173a2d845cf8bd115d635fc5f5813103822bba00ecea31dc9000e37b8002803719d4377400d8826146a001c6ff015e15dc00186fd0039001e5b08b9f017a1452001c121000602bc00386bd0286129463685a8800f001c0578a29000600347488a3f0e16237c5cf86fd0ff20b142bc8cff142100360578007008a31bc2bb8a65000604843738a7b0e0e237456b86fd0ff200341cd83c11a8a39fc594803f1a9a294c1a7856e801b001c53d8121000602bc53c85770dce2a0438388e511ba2b5c37e8a7d0ff22c645148a65028628fc1ce8b29001a00fc6a68a530f560d3c50881410b51003625385a90d0217bc220800c800f000c37380af0aee011401786810d6e1fe40038e910cd215e428485e1010e104c1a1842d0e16192400d88df11ca05f45b08b190a2a29b441680cc800f000c0a180030dce00bc35b80af010613143fc86810c661cd4003400d9a82255a003c70711be2d845c588dd17a2239458c8ca111d2001c0e08149001a268c5258a47148a04c441682650be208a458e8beb0289003638388df16c22e2c003814911ba2f440e088e90be62b5c5cf839d16be0d4c094800d044604ba006caad088e00320a4c70711ba2f440e08ad711ca2c644cf8a31144604c413289111921020e2bb870711ca2c6435b8681125626ac4b78a2714da17bc22985ad028628f2017c0af00060114090802f1cfe020c37e87f9007e1bcc2bb800302421b9c38388e510d602bc3fc8143008a35142b7839b0e6a001c0a48a4b148e29142398a3b1aea0d3c4f941498e6a15dc05780030242050c3738007008a0f1c6a2870711be2d845c588e90be623745e88ad711ca21ac3fe84c50ff215bc0be839b0c6638241a98149064e04a43738aad16c22e2c5cf8045078e05f43a0812f138a088c00640078e0e237456b8007152d05265168a31146a28bc098847317d62bec512834f0a8627c40208248825716fc36d40838242000c0178143008a02bc1e38d450ade124c0be8e7f07361b9c2bb892b135629a451e8a270dfa1fe401f8a6d0e1e237c46e8ad716be0ca44d38229044e03d423d82550b1a2c74204841312b6020a017c577015e000c09086e702861bf42d48045094e006c0be874d005e07443fc803f019a1bcc262870711be239446e8ad717a223a42f9812f10d620943e08735000e04c40a48a4b148a288c2398a3b091604ac1a78041068a282c1f882468293) (q (ReplayFast.packedGroup 6 0xb163af82c4858f26e454942c5858a0bf449a42c58c1a1a945e542c38d621abc00742bd8e4e2a140018a76856f000c54742b380062a4214cc787068d00d639381ea806700cc01a832a8517187c5d94285812209c62c1867a84db19a4133c5e1098e22aa108c583110d02864c980a0828733ac5384065870a019414340158df60052032c07100da162200ac14514ee00540a2875d1482019400a875b0e9e05145438a9309ea277a08fc73d0d162a3a00ec19f1525005600a8145003900561c28733099600b400a811f110e01cc6e280b512a1047e03681790a9d00761c28733099600b43c982a1099201cc00e817903ba153a032c3850672314418d831d0706035c068803d053a01cc03280e389961cca032c38506720c74068831b18a20e0c06b803d03ba047c14e80730eb61d743a780e30df6263c0a1808f050a245424e86410d0201940c9873c80cb23fc65b838506720c746288383017601920a1c15b04ea0f341ae411f811a022c0448270807b0e1401e40e38e9e0ce41c28c510285019628b8a66807b2fb45fb403989d60842016c3850e662cf433d867d02e23a8c102828680270e54399401194b2193c52e400f84da004c008800f0886003c0098011007a01942a4899d005a0fac01c887103e609c41b1870911be2e7c5ce884910760d34041cb770baa2d4c18981670532047a01cc7250106003c016827106c6004c008803d00ca15244ce873500721f7c41c821710be0dfc59e884d12ee15dc2be83e507d223bc0718133180e2e4a01ec3d1007909761108caa849319a46c0402d84da00b401ec73500260044007884d079a1c9c392885f12ee020a016c00f002600442a48013001e004462b8b2504ba323c13883630e1600f4426802d0e0231bc0778cc6805b09c41b1825d0e16237c5cf80130022003c016874705f615dc13388ee807b267413883630e16003c008801311be2e7c01c87df007a2e4c124833b06ca0c3c18881e30176097c1f6813284930044009800f17260cec426825d191e00e401e82490e4e217c1ad828b0e8d092612e83cf0736003c0088013109a315c592827106c6323c38588dd16b61c9404182490e7a163c63787470e02094c49086c884930974647872501061a04124428b85f60a7412f4267802600440078039007a099c131832f0676078c4ce8b23172509ce2bb834084e30044009800f1bf2004400780130a260e0c426426d991e0976001885c8493004c008800f0e4e217c124825380da09f43bb4249801e004c00887471099091e3b08cd8846f0e9c194873d01ca162c5ac84410a6d08d622589bd176108ce3298d3c8463031c28b422d871e19cc1f34225898e0c8475185210b1107fe05d80db0a2e29d20fec06102f6179c263840d05ca01ca0fcc9b30006273a0f5ca4f000629020f4cc3d13bd07666e884d50d6507464b88a76839b135419341b18e4e28d45d88a30833f1c945464193874e2902097c64f0dad04b63938044824f1d0c03941258cb236fa08ecc171561041e2228449158503f6201845481f7175436c8be5051e08f463d40918e660e1c49a40638a3229d201fc0730cf612fa01dc03b00c601cc01f833b0096184c11784c3032603442a4845f0852122a031c03f0c2603ea01fc03b007e151c2a985590aba0cec025810700c6187c242847d0122074403980d1024e0a4c0d88bfd03f1024619d8bdf071e0cec093809105ee0fd416a82d905a20ee41df825f03c61ddc092409181a206c42a48127016e0e3c19d80fd0636047404886c903c6094c1fa83bb024a245424e8640824b04bc6cd81cd1cbd03f606881b10a92049c1c7833b00261264096825307ea0e6c0688549002602ec1c7833b04a60ffc3aa85b1131e0f3c27880c50d02145c43d8b6116b6237c39e8e7680c70e3c01d803f0a8e154c2ae833b0096018c17d82f700e6064c06881270362152407e8703023b1d541e083f880c70cec5ef888b03fa0cec0258267071e00fc09380630471041e01d803f0aa61564312892112622e9c261858881fb10a4009845b03d500ee01d833b01ae070c66740fb840e0bec445403f807e00ec025833b0272034406d819f036215243a481bf08b6004c1c780fb077e0fa41dc88871ca103ee01d874900960cec09c80d101b6067c0d88549037e116c00982f708ba117c1c781250eaa1d74381403f80960cec01d813901a2036c0cf81b10a920e3c0f4848100e500ee19d804b023a0764083861f0c4e02dc01f821b01fa067c1c781b1007611745ef831b0232081c129807307ea10a40ff80fb0911083e265858883ff00fc07f80fd03b2041c31380b7023a067c0ad833b00961bfc0ff82f705aa097c14981fd00e600ec214849d087907fe3ef83cf08c20de41b0827d050201cc01d84291179067e19d80d702bf070c40c40fb9c9a104425c84dd095900fe08e803f01b6148c2638ba2807f047419d804b007e325c08c8bde816f000c016403f820e189c05b81d9023a0cec025809101f6067c0df88190176035c0fc807103fe00fc20784cb0032083c5c6838f0a2e0fe45b0875511be057c7298e76841f03143fc8a6683ff067c0fc81b1016607a621484c3091106c60fe838f1ad9041e0ec811d0676012c083809101fe06fc6868e110362006436541b1823a0cec08381bf1032035c07f81d90096024462481b1040e) (ReplayFast.packedGroup 6 0x1e141508b67016a2fdc1b0857707361c2459080e111d20db419a85f308b10ece3278633139e26443848b211872237c5cf801d06da0c442bb8acf14e90db61b68d16803300641bd43af80de083a17bc2f70c910d8e00a8362810f15e43348ce30bc20ab4219842d0126021c1bd4397882630921c9cbe30d910e0e12c80f286f7190c32484e909510de6547868515190dbe2fb8ab08363239458c81b112e90db6001836f06da28821b7c0030d9a0f4438285730e8e1dac383895111be02ec61d436d8006193c4e7899106e621d461c428f8dae1b7414782b90f0107ae2c781ea86d313241ca84c9041a0c84264820d0b0e19ec29085e686c71c9c090435f8d1e1eba1accb0313bd0d3e38b89de86932d344ef43018ed20c0428589a0868f16ac2d3800e868b17042e184b515a10d0e34686cf0cc218ba19fc69b16950cce28b85151ab6372a090c6f902410b962ca8ac4824328ac2bb8120827b04f43b742e18d4e160c49a8417042108de345823683832f440e042d98cf224e20adc5951ae105362ea85d303da0b9207dc05d01f502260a6808882a3054404440d381a60222068c0d10111055e0ab8088815302a40444017802e056a163c4610a8e14da15ec9f1144628d45c88ce88577064c54942b78d161532139c68b151509462978b8081ab1c9c734403d82f213242bb80d5053a00f2067c38f0e6605e406782ab099624e42648588849b0adc714424987660fc439e41b98a5214542e185c1057606e426787d910b2115a0b2c1650b85065652f815315722ab42de85250e0e23745e88a8f000638a4604416d8206092203ecbdd0b0e221a03dc07b00fa1a7a0a9c16d02a629c20b6c51307062a3a0a9c577151d03ce0a286f70039028617080f31a25014635e86bf001d007e139801f0c422954050824d003e188c0b6862100a2054c37d81950c1209cc37b82d881430284139892d14cd0936050827314cd054e050827302a60b1c533415384e6007c3048a8b003e09cc31189f9003e18841398a550df609cc4ef84df057a28a2050c273003e1884311816d0a26054c050824d068a1d640e3833f068509360a986f7003e0d1428982730c4605b43ac83330df60cfc4c7825115ea1ccc1b2824c866705b400f86230c42054c28982730141054e00f83450eb20ccc1c781530e65094633b86e3124a09441ff43458dee09cc00f862114aa09cc1a2801516610d16139801f0c12188c0b682d9951227e45458a931482284c1108dff104e2c643fe8823173a08843e281f31b1611bc2eb4273803e182413942c78eb20a965ee893c817302e4044401f8dee007c33186790e8e0072133c2d913f102865338a131512277c52a85fb13f1007e37b87590e66007c0388c110b0215ec2c284c3014200541338c831471099e00a857b132502863ac86fb0dee263c1b2816d01422bd4180824d93262aa453a834907e62f62050c17b049a05bc1cc401f8dee1d64399817b00e60f545f082a50dea007c2b985cd0141007e3ac86f70a1a007c2c4855101430284391401f8df215dc00f416d8ce618543ac8266816b0e145b98361016a05b401e4061899601841634343926a0e444cc4225984a0e4c11241ad8b8606b42e0433d9c96094c27482ac841f083c399406f872e01ba19cca111426163c0018a20860f1d6c2ad424984920c1a19bcedf1515054e1c789310dc60cdc18e406b82a61d4c1384009805a19a459e800902f601aa138c2710e6502be33e80ae863f038418e42cb87f20ffc1658304860f19a459e817b00e60aa40fe8d8c849312f4263824885ef0ab4274864285e31aa4355800e85cb1fc420c8aec8533189414c42d98b46168457f42d7917620ac57f42d58c8613a432440cd819a3352169cd9114e90b460a28a9281f7303432d80fa82df1bec1c1801502de284a167c36106b6066c1e6416f8706299c1c182d102de1d643a78a87131e24cc4d98a41151e29dc5498b9b074e0b4c5b08b9f0a2a0b3c47f8903120a22d45ea88a10be614a415d87d5170a17043d484cf11f6327c22b42cf874e0b3a169c8fd059f047c37c8a8a82df0b5416986fb02de0e0c53b8383002a284c1c182ce82df0b541c182d302de1bec3118b890df21bdc5498a5514ee2a2c2e58725151209b4546416f85aa0b4c1c186f905ae2e2437d8a8714aa05bc16c84210a2a21ec5b08bd111360b946048a8a85cb1f5454042d994f62a946348aa082df187437b826d1516067c0b78aba85af1bec16a82d305a20e0c00a82d713be0b645088af3147d01be037873285b3315462e8a0a85af285453c8c5513c10b561c18a6685a71bdc1c182d285a30e0c00a80c5067a0dfc57a875d0996308c37c858907360ef40ba83ff05ba0c045458a9314262a1c16882d38df6263a168ca8f0d16047c4808ca11b0e295437d8b8914ee0b3e62a89de858f0d741bd817100e50a6e1408360824f0eec00740dd80e6162417d829a81172a245468d77151d0226044808a811b0cbc06e8c1f024d022e046808b001d0b1633186a50c1a0b1437682fd0dd6190425c82d100e50b1633186a50c820b1430682c712d61bbc17e82ce858f0b143808a85157a1d8452786630d4a190c54f860d05a20b4c4f682c705fa094c14e81d918fa1e1a169c1b70cc6190425e807305fa094c3778a3909e62d3429885c885a301b4167c7471525))))) (q (q (q (ReplayFast.packedGroup 6 0x26a204ac0530129093e0198053049d0df6029803315a9029601980a486db014c0198dbc8147014c051425580a609521a9c0531b6d0d0601980531a6504060198100865700cc0298d46860b00cc4c342f78066014c61f42f38066014c6b742cb80661dd2163c03315cd0a8e01980531581086e01980530f49081602980330da5080601980530ef507ae01980530f35020601980530101071e029877c8387014c3ce405f80a6017a0d9c0530f3106c60298aec82a3014c60a41238066014c5f4411b80a62c72067c053162d02de52181eb147d01361c28dd3041d00ee0268aa88073000c1c78755075d004e0e38012805706fc07f8136802706cc2a3803b06621c141c78013000624840158bdf0246046438080b7007214dc18d8441019e0f2c1f4837706b6046a01cc5470a6600e2015c33117be06cc38280d700560e3c198854706361d1c151820107ea03441cd845d0d5a14da015c921071e0cc40158347122a1d1c2b482f31cf20fd2009c38f0366086c17b8013071e06cc2a3803b06621c145ef831b024604640a88461058e13ac27084890bbe0b2a0a8c01306622f7c08c838f063606fc0e1803b0366086c14085470b6e14dc107844108ca11741f480d103ba2fdc08dc1b10e11004e08d833100761cb4009411b807606cc10d8281071e0cc43828bdf0636035c2c484c3098e12f408d870103c606cc01d87051dde054422e80d1040a022a0a8c547090e18ac102841101a1046e2a38461090e122408d82c702a20b2e380862a82a308144bd80d080270e3c165815100250a061c78331050106ce01d83310366000c0fc838f038e0a063aa82f7041e1ccc0e18150843b087411489fe83670a040d98575071638d20ffc163037106ce0e3828103fe04241e8838f12421c2446e88e717a22284182897f0e5a1d1c14481b30e4e27f448f8a29144e163c60085c302c60ff451a41b39b6a09f41008ae503650c16198830514de318c5ef43058e4a07fe198870911be2d840ff8bde85ef1d841c6820e854f040c0cf428183f20cc45ef80bb04a3300453341f98662036c5ef41c78ec60e3c01d8331038e2fc4399815187fe0a9c1654033806605444c6403380661be44c0403391aa22ec415803282a32de4019414b9ac608242644113878a0d6c1ae814b013e245457e864081bf0ce450a409f850209f40a8814b093a01ca04ec62517f1026e547801f1521014e02985771365014e04d80530682272a04dc05305ed01e6001858301b901de1bf824680eb1a0c5bd40578a7610d44b640558bfa1cf2029c1f9060a026c1cd835313460ef44e783b90776003c38280530e062e3c46989b30766027404f86dd0e4a193463289c280a701e403b807500ae014c02a870101be09444e3872513860bc423a832a8137026c08989af0dfe273c39289c3102e0cae3a389b282271c14292832b0e05026e1b6809d01361bf44e78b8f10820f7c39289a31366270c1be849f0cde3ac4632800f06fe044a030c37f00c21cca1a9cb9106a50db61b68c8887870224039436d83f2228404d809f074e268c1b689b70b8e1cec4d9809d013e1c344728ca10db60ece49089c686db0e9c4d180918ec6018404842518d1609421a0c34113650cae39a81f8860b1c9c4cf40878af20f2c05786690bc2338c04384c909750bde37c89ca85db1d6c10842b98c82190c25e829f00e5072e29c85c281272ac470f8a06811f0fec1828e170126023c0e5426b84d60bda147c76315c1079e38388df16c2356c64e8d7f1b8d06ce0ab836083531a5c2a6418587aa0c8405d8b7482270554583404d957a2aec38388e71142237c5b08b9d0b9e04ec54f85d50ba6078c2098113035213cc27f8a6303ce28841c7818513da06cc2e1828f009a15dc4c7404d8a760132147cabd0e0e04ec46f8b61071e06144f6823114e9013618d832f009a122424884650c55079e55e870711be2d846bf82d283532af455d870711ca328436b81bd0572016c46f8b9d0baa078c47388a116c20f444e789910b9217040d981a91b4e27b4040881305da37cc510838f030b0cc40ff832282272aec55e870711be2e742ea85d311ce228446e8ad711ca328409d83d1153e273c4a789910226017420c84b31a221c7c2e481bd1b4e061415c81010f4a020440982ed03ce08f43ba80e70655044e55e870711be2e742e985d516c2273c4c881131b222b5453a411395762af438388df173a17540f185d311ba2f444728b1902762a7c510838f06da044c2018e35063627b419789750e0230f454241138a261c1c46e8ad711ca32844e7894f1322044c1978331140e27b40f8824f0f32039c372832b084a08f4665411383c60e3c28983d1139e253c4c883230176036c1d989ed0f321b9421284ff051e093c073811287670a24264436d82762af438388df173a174c53a841b144217541c78a751802078c4e7899101760c8c1978331140e32044f641bd8e0e2d3c36e413b952606f409d876b138a04f216fc4f70d0e186a0dec13b0ed6288473282d31472293c1b38abd0a261c2c46f8b9f18360c440f180c3037a2aa46cc81fd967a09b461281fd0c3e22da0deca4f14722af438588df173e347460d89cf13220b7c66a413b8ed606f455b813b152506f63b58abd06da2aa40de8a9286db18cc5278abb0b9e0ecc510838500de1ccc26580730556) (ReplayFast.packedGroup 6 0x2e7c56b85f318360c445af8adf0f520f6c005823d0156042c0af417385ae2a44384828311d1050636d86d9052e12d40d840f39456237c47485f311ba2b5c5cf836705ae2a44366814116621bf40b98a8b150e0e740a280c11aea16343d480f307b505ce515875f05c21ca45464141945605043938a8715261d7c170813c828328ac0a082d7152214940b9870883071c04545417394560d9c36688df11ba23a45cf8ad70be6306c1888d21073a2d7c56f87a907b6335c11e800b0156057e07c82ef10221efa0a0c2d715220d9c185839d07a224cc53b870b073e237c46e88e9173e2b5c5e885f318360c445af83db03c6359410a81d3047a002c16e89f902820a640f3415d91ba2f444728ca11ab2369c6298b7a82b703dc194818f18b1054e21a830309910196331864306ae1cca026c385041e0134751817103ba01920a2c8e90be6237456b83a5017a0f7209bc6d106be04661ed818307c10416370893481ff2f5c24b40d383e62c8a061c173039d024e1008878811b10342f0404f8b7e0f82022c0c30196054a00ccae10e5a00ac018838f0e260a3c609892d0aee00642648369008a0a7413b8239011a013c1498993157a2a7c5318abb13da2aa401d8a0704f213fc2e88b48811b0cc4316404580560e3c2c284c90b0e1c4c0188577051e304c4968e35011a01140698e6f03c6024c13c8273151d024e4c980931579034e3218649168a13a40e4800f1daa0b3418c83f4808b1c4c49686430c92390c3b3403195c215dc264827d102e02d41f2803d17bd00ae6098577152200c414789fd125a304c1478ae1005600c4069837f0aee1c1c47388a109922a3c13e872d11ca328458c8a551516277c499804509fe1a2c0ad86db056a0b74544814506f2082431840d9867a30d2069c12d006101162bb8a8714aa277c27f8dfa80631c4c6c8402b8e260a3c496802b008a00c46c840459502065454d4031925a00ac609828f00622a5c5578a5b1c562e92018c28f18261a2c0188a6112d2294c493870718b2239446e8b1917a22cec5d58265023500c6345828f182600c438a8ad3153900c611a857714ed00ae5708713051e14fc3968031099216142bb872f01a600ac10b804481a709f4725825306f6128c380839280632b8429f872d0e260a3c06c837f099216142bb801904fa00c4069810506b60fa41f28136806314fc215845d02ba2ee4271819d0062122206cc53f01b20112015c33b0aee1c4c1478ae11826161c264858500321cbc17d802b0a42034c0ae80ff001e16dc7218eb11706139408c853681ff03fc30881a30a6e1c04176415d88ce3322015c2fb06762ee4015815d02be10c4206864919c61c0431481df04c1057e08280b881b315dc147815f0676012c06c89150b0a00642718383177204e421581048707034c22e851e82bf1c4c147821681b303640af43798cd215e42f08437086215dc1bd829d099100662c284c90aee09ec00c415f8676057a1bac7830e110db60f98b6e86c70b5c67e434f86be33ca19bc6fd066d0c1e34882a285db103c17642d78e0a0b5a176c4671ddd0b5e00a8a9084cf24946d442558386230c32f41e985ae39520cec19d0b6d01260da81af0091052e30f85870295015e30f8057029719ec0a5416f866a340a0a2c2af099104561b6811481e7020440982ee81db338c2f3409b840a1402030ca1317ee28aa029c755077a018200fc82d04aa17ba00ac01f0dee1bec0a28053131e0b4437c80f313fa2a2c53b8a8f002a304c0f44015803e051437b82d1151e264c00a8a130df629dc37c8a8b00a627f4079898f03d21d7404d8af501da05bc3268267151107a634589331482064c639840511fe114422988b50765079e6048a5482db0dcc28740ed8de218740b6409b8eba1bdc168839b076201840904053870615fc0a28a6700a603b40a286f705a21bec3828a4114ee064c3ad809b03ce284c77689f91712277c38b836505da03ca0f3c6f705a205143ad82a682a70b1c0a840ed828a1be4545814501da07a452a86fb028a054c0f38a7681db054c0a2857f060e03b45208a67028a277c37b82d1074e05141a7871706ca007c1768379081229521a7c1450dee0b441b18a1281db051452080ed060e054c0a2857f0dee1d6c138836514ce0b441d3834f14250c1e37d814514ed054e37d814514ee05142bf8a67028a29541fe805306ea054c37b82d10d16051418384098b2e2a22183c61d060d0ff60a286f705a21bec37c801f07f90ffe102815087fb054c5458a41074e29dc4fc868b0442339c5b141e9828a27e20f3c44b0f8a22e43f181e880a71be40a28a8a806700cc02981e687f7014c5fd434380a600cc1a143458066014c1a2433380a600cc199435f8066014c1af40a180a600cc050414d80a600cc0a640fb80a603ea092c053024906b601981ac820f00cc02981068107014c04143f980a600cc35143f78066014c6e341418066014c0a042b580a600cc15a43f380a631ea1f6c0530ac900de0198053006d001e0298033000d0fae02980330a7900be0198053005d0126019805300910f9e0298c3687af014c3c043d380a623121e7c03300a610ea1a8c03300a60d421e6c03300a62bea1e5c05300662b3a1e3c03300a618ba1e2c053006611fa1d9c03300a632421d7c0530066166a1c6c03300a62cda1c5c0530066)) (q (ReplayFast.packedGroup 6 0x16542c9801d102e17c42a6822913f20a8c6bf83e706822a2476384ff02e2295401fc61f007d01de3b0837f1856083a029c02b00f2014c03b801c80f300ac03c801f05ae2a44547870711ba2d6c015809100a62a4c4c7811e81230b5c548808f14ce29dc00f8a870e0e23745e8813111ca2c6446f802b06fe0d340188a1307a224cc0b9812301222a4c3aa8b3d151217c41f682bf0545024653b801f150e0b5c548870711ca2c641e888dd17a205cc015834d024609940988933198a046c2f8408f85ae2a44569802b125a2a3c0298a930d160b5c548801f126617c42f78441011e29dc4c784510a96046c62c408f811e17ac00c802b00a62a4c496853b06c623745ad8ad700a2047c1cd8817099101462c5873900a1023e015807980a60072015c5eb0062007c54380791512023c235809114ce00ac546836311ca32844968a8f09fe1a0c097409180f22a24047842105ae3274548408f80f22a2416b8a910062284c00f8a871266023c533809114ee0274017c70711ca2c6448e802e813b0b5c5488031142628ac03c8a89003e2a1c0478a670122264c549875514ee1db45468a550bd624cc54786630d4e00bc385809d075a087456d40918dfe2cc2047c76d151a1c4c598407996621d543b68a8d0cd22cf449284bd098e03b2034c59f03d6224a01cc68d078d00c601c8a8d00d201e40188b3080f30f4401c8a8d00f22a3c034808f0bd61c0453382d715221c3c47388a111ba2f4446f8b61003e2a1c53b898f180207046238ba503fe170a047c069152600e45468079151e0b5c5488a8b0d16023c70f89f8811f023c05d8039151a01a454982d71522264c0188250811f0cbc5ef406980722a343aa810280730e3c16b8a9100d2007c319808f01161c940f18a930eaa00e4399817f0991023e00f863301b101a6048806914561c9c1c782d71522007c53b8a930eaa038c116873306d21624383867d02f205d446e8d4315ae023c140839b06b101a6016875500d1036609e8761125a0132048c7250dfe2a4a03cc38f048d01a63928a9280a320c4194401f80a21bfc00f405195260b5c54880511482024438488dd15ae2d6c4728b19003e149436685bd074e0ca40348a8b02be030408f8541031a295419f83ae80d706ac075811080d31c0400fc01f142601a40358a8880d301a416b8a91033a024432c8423181501a616b8a91033a29dc0288a41012201e438388e90be623745e888e50ffa237c5b08a89003e01a42de89331c1224d464e85170512106c0d881b30fb61edc06c89f905d60f7c44b80bf021e093c12540d991be2d840ce8a770a2e02ec00f8a13126a160446e8ad700a2290406c82071cf625c456f8a2a81b324d428b8395017605ba03cc01f142601ae0358a9305ae2a440ce8725151a24d464e84130e35007e0288a4105ae2a440ce8069012229dc38588df16c223a42f98e0911ba2b5c5ad88e519422e7c5ce80ab145616f41948c2d160603d43d4801f095e382c5f0807903021f643ed814d04e21d4c5498e13040a0b8c6d6407985ae2a440288a41012202ac515801f033a29dc38588df173e23a42f980690f52237456b832901ea30b45b08e0916b62e741ef821f05d627e403c8a931c261c941518a8d029a19a406c8934829b24cc5448659029901e60ce82d715220144520809114ee1c2c46f8b61003e237456b8069065203d447485f31c122e743a98079151219641e2401f833a0b5c54880511482024453b870b11be2e7c47485f300d21ea446e8ad7065203d45818c2d16c238245e88b5b11ca2c642de893303621f6c0dd83df043e0f347098d591526007c09341738316063c295406980a201a43a982ba80d301445208173126a0e1c1ca806882e70e6c49a873304220a84546835b0ed902460288a41151e2d0451580ab0121057e16b8a9114821c2446e8ad716b6064c3458c7516b20ca411b852714ed049e37e8a8a81bb27e46ba8a8a81232fc4509407980a22904035828500d3284c0558a2a80a305cc549807900d2024406e805100a604f206ec2590d8902460b986fd152501a616c82d71522024452a830113f2142c3b4893505fe1bd43058a8b0e1a01a403c409182be284c16b8a9111ea2a2404889f903e615fc5a88a66812323d4544815f14260b5c548857f01ba299c4ef84211d7901e603c809104b204f204fc27f04fa027c007849b0f4e0f0a06ec7630afe160c49a85810722037203cc0791526049c3b18194824f0dfc59841058772049a03cc39b07820efc00782590dfa2a345458105151e07a403c89f8833b15fc53340798eae1bfc53b839b02be284c2bf89350b02299c64a839100f2277a082c5070209065639282111519057e12c876302be2cbc49a817f854202d409e417384b2067a0afc763165e0aac49c414788262dd2085c6730f12131c5f040f3874a0a8a056cbe5064d02ae1ce836311be2e7c60d81e306ce0c4447485f311ba2b5c4728b190fca2e74079834d0f520f741ed8d8513f20b8c394813d01562a242bc8669184a181c30f8a8b14aa02b41358354815b058c0bf80ad028e1f443e681eb06be2d2a055c16306ce24cc0f680ab051a0d540bf80ad028e1f3c3e887cb0596071c09284190ba502ae4998807100a20040e181250ba6106416580ab15bd03ce5478367069a05cc1ce836311be237447480f3028a) (q (ReplayFast.packedGroup 6 0x22844728ca10c1e027415181af0b8600e61b188dd15ae06340c7832880531cd40158a41002e284c0558a2b005218cc01f87d70fc22a3c093866905ae2a4400f8a87007a27e401c84ff14aa0a2c30f850314cd00e61b188e71142239458c801f150e00ac52080390b82172417181af05460d7c5b2403986c6239c45088e51942007c54386dd00721b6a01ec01714260d8c47485f311ce22844728b191942237c5cf802b1482007c5438933048600f41b9815109fa32ec01c8cf2807b0bac33883e1023206d4182834e8053005c509836311d217cc46e8bd111ca2c6446f8b9f16c200ac520801f150e02ac5158933151a1bf4545802913f2090c69f803d151e014c6458a670dfe0d946bf8a77061e356c098806703ca0caa01ec3631d262392014ca8d0dfa2a2c01e801714260d8c46f8b9f005629040558a2b009200a454740499916042c30c8365113d00a654686fd1516005c509836311ca2c6465088df16c20b5c548802b1482007c5438933162a1a0c57480290092299c113804d0ca213f403a404d9afe34c40a88189058d0126341836311ca2c6458a88e71142328400f8a8700562904499814b14aa13fc22480490b9100f600b8a1306c6239458c8ca111be199416b8a910056290400f8a87015624cc326867b0ce605845478b150d06027403a8ae9005213f40a8880110de075c203863a802f00ac52082d7152200f4032806113f21c2c47287fd002e2a3c175804d16e6078c1228221024d0136032806113f200ac52082d715221c2c46e8ad7066e28aa00bc065002e007c3a88103009a04f2030c2d71522005c533870b11be2d84030808f0a290186032803d05ae2a4400f8017061600ac520839b073a0e8c1d2806114560e145b981e30416027c04587510099027e51587350c66044c13f87e110ba1334151408f85ae2a4400b8a670056290400f8a870e1623a42f988dd15ae23944358065007a24cc19480e5011e0d941c283d5028a0f741ed813d0eda12bc0d381b7036a040c4ef8751066a333c0998a8f14aa010417483cd084213fc23b82550abd023e00b8a6700ca1cd404f8a2b011e2a2409e81030ea22a3c16b8a910056290400f8a870e16237456b8329064e23a42f988df173a00f449983211cb6078c4ef81d110fe06dc073870107ba2a2c1b5822707ed027e16b8a91002e299c0158a41003e2a1c38588e90be6237c5b0803d061624cc1a68b731cb6082c4ef8a89036e2fac1ee83df052202540b38c0080cb00f416b8a91003e2a1c00b8a67005629044998a9316620a9c1c28b730ed61b3438588df11ce23a46008b61114217cc28a84130326019472d820b13be2a240db80c718c22c045f585c907ba0f7c2c98291016101960158a93032600743318b3105ae2a444fc8d7515160434167809f06ed00f605d82d71522094400bc2d71522005c06d870b11ce2e5c032803d0dfe074201ec01709922cc400e803d04fa02d200bc4c90b0a161c0678b31003a22c41c0827d122a066c00b837a819f0da454482d715222fbc54780cf151a04f43278b7303c630e2067c4c905ae2a440678a2b16e622c437e820707360372067c6330056290437f8a7706c6237456b834905ae2a4400f8a87005629045f7836311ce22843d888e50ffa32841b48a8f0e6a1324144858507aa2a24499816f13f2033c20985230aa6295420f87d5076e341c2c683430ba234dc1fc40cf8b0a0f5416b8a9106d22a245a981e3064102c60d88cf8813f18046c1409d8d1a26c2048c5c10a52133c1a2408f85ae2a443878a93011e277c05889f90056290446e8ad7066d023e6458a8f003e2a1c0158a41126606dc04789f904160c8411280bb151a0e741b188e511ba239c4748b1915ae2e5c2f98b5f15be045c035821f07be0854073804105ba098c303861f1516295411381071629023e0158a41003e2a1c16b8a91073a2e62044c4d100d101de1fb8c9c80cf06bc0b983dc808f2c040e5804707b2092a032c02b1482007c54380bb01b6019c4ef40538ea20a9201fc6a70cc61e245f08389097a2532018c1f3010500ae0158a8b0dfa2a4c3938a2b00621d8403b83bb058601940cf40318062284c16b8a9100562a2c02986fd152600fc53b801f150e24cc5478089011e2a2438588dd16b62b5c12488e71142070446f8b9f173a0cb42e184f7040a024418281250cd902460b281630621023e029802b15160b5c548801f150e054c5d28a548113014c16b8a910062284c015870b11ba239c450803f14ee007c54381c117a2237c5b083d114ce311c6bf8ba5037101e618283fb0b8d01de0158a8b0dfa2a4c00f8727145624b403b405380562a2c00f803f0dfa263a01fc18300570b5c54880311426007c543802b011e299c0298525007e0e6c1de81051526133438588df11ba2d845ad8ad70e4a0ca41938a8d045201e42ca821b0f7a356c60380f880f30e6c1bf8247023d00fe02982d71522007c543808f14ce00ac1bf85eb0062284c49986ff00ee0d741ad8a93151e04fc345870711ca23744748ca116322d6c41680790e4a1cf46568a8d076a2c2c40b8b590be2153404f832513f21e7c0838a55007e133427b8d091ddd00fe16b8a910e0e237c5b08b9d12660a8c06783e708022a24044803e80f30b5c5488a930d16007c543870711ca2c644168ca111be2d845ce835d1266) (ReplayFast.packedGroup 6 0x239446e88e7173a2d84650886b15ae22840ac8135031e026c7238beb1afe30340ae81c10715063e0f78b1f1c8e2fac6bf88430b1e0faa0c5c0ed013e012467741898b4a05420c1ca39010e15e467f8a20830302ec031417f87be375c1ee41799bc21f5c0a84175854608140d881250ac105ce1d482e30ce2383c05380948137048404d8a75155228847248c390796300204dc135085e391c235815902e633bc38388df11ca23745b08ca116b61b6436b834b05c6382c04d4173887e354c38388df173a2d8461c837d0ba5026e0ae809a82e30e8c102416f840a0f3409286d881ef166407b8c5882d7049424b81b0828b24540a2415b82b60fc4014c0290d3d00462ea8b510021059e38588e71142237456b88e51942237c5ce815d0ba61c7c1c541658e4e3b42028c05102160bc20b1c1b101e500d601a8a2282bf04cc26440f3874603ca086c0e30c910146086815702d601420abc0e70c81055616a810482a701441b0410584fa392c082811105e9053e3498306827f1ae409f4145828a19020a6c64108ea05160718072828311542018c9c827f03ac320413b86de2aea046c4c700e3044c039401b8c32006c08685e1098e01c200dc619016a044c07d808d09561cfc03984dd05fa006a09bcb710bc6179c08580510222187c2058e75001d04ce30387a08253044c094402781c2009a097c73301f62f82094c0fb00e5009e1b08275004d049e0648dfd1645048e39980fb1249047e0338015023d0486033811f8e4a007208dc1b5035e0ffa05fc0bf004904660058d24822f1a5c5a540a78db212d436d40a185ce028202dc58f014d016602d805880db01b418a40178ad2005a089c57d002d04462b68016821f15ac00b410d829e005a085c155002d03ee2bd801681db15cc00b40eb894a005a073c4a7002d038e24f801681b303641a840a78d160f3a02cc05901f5001e0038d3a8047008c0a0401f857a007a038c619014d01160388266804300840224025804a0fda06ec02307e5036e30f8c02813b000c04e407d978e01f206ccb5500f9033e1a38016816b15bc00b40ab8e4e007a00ac0150565027e00a813a8077005401d409d802a0b12047c0151ced022e00a8e7280fb00544a54075802a1daa033c0151569019600a856680c300543814053802a18c2014c201119900460088a5e804f07740134003800600a2028c157002d01262bb8016807306bc1d583dc80570f341f0821f06e20ffa00fc121146d00761688abc802f00a400e801714260d8c46f8b9f0056290416b801f015628ac01c8a8900921dac0288b3c809300a400e802b1482005c50980ab145600e4544836311be2e7c024805186ca2f8418781e3098e3092024c029003a00ac5208017142602ac51580391512012413e866906c6237c5b08b3d0992299c0ed8515120e104c30c85e0809300a400e8669002e284c1b188df173e0b5c015801f0c92190c27482ad184a17840f1830f06ca2cf436f876a8073007c0158a4105ae2a4400b8a1306c6237c5cf8029003a02ac5158933047e00e43b58049009a01f4533404d83da00ca024c2d7005600a400f876b002e284c1b188df173e2e741878c330ba900fe5f182ce80730b5c548802b1482005c509836311be2e7c11f803914aa2d840558a2b009212bc5f58be114ce132401f8375005200ac520801f150e0b5c548853b0aa6263c63089de807f00a400e802b1482005c50980ab145609f433181e303e600fa024c039005600a45498193003e2a1c0158a41002e284c1b188e7114223a42f98029152600f449981510d9a012402680b105ca0812026c02915260d8c46e8bd116b6007c54385930e7a356434d818314ed01260148a9306c6237456b8b5b0056290400f82490182060c4c7403d82da1ce46ca403980522a4c392801d002e284c1b188e90be6239c45088df16c200ac52082d7003e2a1c0558a2b12662c04533807d0ed61b3401e841f099201241448038809300a400e802b14820b5c548801f002e284c0558a2b06c6237c5b08b0114ce01f43b58663099209f43978c391be6078c01fc9f905fa0aba01ec02b0052007c16b801d12662a1c520801714260d8c46f8b9d16c223944358a930e4a2c0453380ab145601f43b586cd11d217cc47388a111ba2b5c2eb85d303ea00e427c8ca9065a170423889df14ee110429f805080730f4c32e816d036a230c1d583a917820202014c02b1482005c50980ab145600e454786ff14ee014c533803f151a00a4544836311ba2f4456b88e51632237c5cf8b61173a24cc6168351024d00e60148a89002e284c1b188e90be6239c45088e51942237c3328b9d05ae2a440158a41003e2a1c0558933181a00f4590864f0baa07b4024803900c201940a882df009a04a4102406586c60b5c548801f150e2c8447388a10e3d01861b188e7114200ac520801f1b2a2a1a026c80110de09bc0d0863a807300e40148a8905ae2a440158a41002e284c1b188e5194200f43278da70092237c5ce85d503da2c84606866501560a8c401880904de12c431d8683024d0126344883c807b00a45448735002e284c1b188e90be6239c45088e5163200ac520801f150e02ac49987d70fc21bf4545803d024a0dcc0b681b50ce20f8409b86d50bde028c2e2403d8dfa2a2c00f8a870056290400b8a1306c61cd405587e111ce)))) (q (q (ReplayFast.packedGroup 6 0x1e4402340678e0200ac527804914ea03b454f8aa911be2d845f5813d11ba2f4456b8b9f129e2a140b4858d00b6037c6bf823f02a206c410280f3064e088c199405b8056293c0248a7501da2a7c55488df16c22fac47485f311ce228455b894f003e1b3417c805b140e019c0da8e0903960e8c049406791be2e744478163007323a42f988dd15ae237c5ce8329064e00e407a821900ed016e531860b0476016c4f6804b066a09a4117807480b7239c5cb88dd15ae06dc07781148057398c02480ed0056016c00f86cd19de1c1c46f88dd11ce23a45b08b5b15ae22842f9813d158e1c946ca894315463bdc5558beb0e7a03fc124869b1aea070c033405b80561c042f5801f0d9a016c3834075870a0a1c07d85350639016e46e8b5b15ae2f443928a7f1dee14a439e84d902b500ae217805b0056007c366804919de16542c987370e7237dc38388df11ba23a45b08ad70be61c944a18aab01fe36c40608beb00df0204033c11b102605fa02dc70100b5017632a818880b700ac027c58f026900e632b8494805703b4657402381da27f200fc01f00b603b403a809f00de02aa00fc0ed00ea027c011801f025e078200fc0ed00ea016c011804f0d020124004870911d217cc46f8b610cd22cf40bd83650056027c4fe80390e4e04bc76b8a35123e28241cc8d7f05120a7c15482d503fa1b2400f82b1060a3812027c669167a05ec15c402380b603b403a809f0092008c4918a3d149629140818a0b009b1c1c46f8b9d181a2e7c393803d809a020a011c02b00b618cc0768075013e0124078870911be239446e8b95173a2d846508b5b177a27f403c803d00ce01745508a171afe013c39e81c50d3a0eac04d84f705460c141e6802306e22dda027c70911be2d845cf8d7f11d217cc4728ca10b26165439c87a9009e0b8c45180a704a9013e0278da10a29026e27e8e04809f0b241e68ec706e2013a02ec04901da027c02d8633005603c44fe807500f200f4033870911be2e745de88e7114223745ad88e519422e54688814f0a4a017438488e51942344446f8b9d177a23a42f988e71142164c2ca81610b2a164c38488e51942344439388df173a2ef447485f311ce228458c8a1910a62ec402c8173040202b443184ff0281019e38488dd16b604ac535403d93fa1c2446f8b9d177a23a42f988e7114223745ad8a71154a2ab450e80670a4a31cc5ac8b9f16c22e742c98de1160200f457581b107a6216c07e85d280cf29c438488dd16b6239458c824d15021a742a5806680f303b404f805b005601d403c868b0e4e01bc518407981da027c02d80750e4e28d4037c11301f62f8444340678e12239c45088dd17a2237c5cf8b61173a09345408c091b2a2fac57580b101d100ae02d80ed00ea0124037802b001209b430286070e12085c4728ca1007e1a040978a350332288a01fc6690c86190448384bb184900ae03780ed009200ac51e8a4b148a016c03a809f01361c9c0818a23141601e403386bb0d72003c067810b016a03ec31e863f17c200fa03cc70711ca328468888e7114223745ad88df173e2d845ce8923016e28fc6568c55038235fc04181f500f1026e01580ed00b6027c34087271446019e1298113028900ae5a387010055017639e81c51b2a0eac1d484f702dd00ae033806f00ba00ac04d414f80b603b403a809f0e0e2e54081814f0e0e23946508d1111be2d845c588e71142059c39e8d9507560ea40b741678e0e23946508d1111be2d845c588e90be6239c45085950672058601e8739079a20fa015c0ed013e1c1c46f88e511d22e545b08ca10be600ac6b98c728057016c0768075013e040c015814f8b2613dc0e2402b9a222e2c639859506720e9c01540678e0e1c0403340f180b603b403a810280fb01f448d4067813603b404f86930d2201bc02e805b00ea237c46e88e711d22d845cf88a10be6019c53d83a703822e14704810305921ea450b406791be2d845c588e7114203b404f86930d2201bc033865b0cb21b3c056c11b0b91019e076809f00de237c5ce85d911d217cc47388a111ba2b5c3498691074e02b439b8d951872174c19486a1004a019c078820480bb026c037805b01da01d404f804914d60174095c92b074e31d43858bb70b2a23944748103194217cc5078d11005705b401583cd025501760248a6b01360124076809f00b601bc380805d14c903a608d85c680bb1a042c78727144e094c38388e90be62374349869112560e9c0e08145029e08140b0816b024a01740b3409b968e03b404d870101d1026e380805b0bd618cc076824d15021c2c5ed88dd09b22b5c0ad406f81da27f404f40679b2a35f40a8405b80b6019c0768725013d016e02d80ed00ea04bc09e405b8e0e10bc09e80ed013e026c0cb88df173a2ef4723805b0a4a27f446e8b5b031e1c9455188e519422aac58c85f100b22d645cf8b61172a01bc50d88991a9a0f9c42d818b07560ea439c83050389062e5db80fd0a2901be0768075031601bc2658073180202ec3c2418f809235a202dc0ed013e026c72388df173a2ef447388a1172a31ac3928a7f15462aac2c78d9500b5026e09e87010135062e1c28732813703b403a809b025f04bc0acc1130cf5026e0768075022603ec5f08733031603b4024864d013601cc1558be118c60c8204dc09f1de610bc03e870b11be) (ReplayFast.packedGroup 6 0x369459182c1052a06b2015c01700921c2c46f8b610e4e28242ed8a26804f00041c7877f004e2f7a012c7271da239a2010c017003f05945e880d48037021405a40178002044c07d891500e609f40aa400980020e3c710400180060002003c3f107f1001653689f50286387a000c0070116012400f80050002001c0048017122e012400f80050002001c00480ed002e085c30c87271666060a00bc0ed03b20014319801f0d9a012451c891f1446289c5168a090e16237c46e88e711d22d845cf8b5b15ae2f4445085f30f5222646ff8329004a28a43808a311aea030411389f1002e186439e85090d3611ac3fd834101620b9200bc70b11d217cc02340098012021c30b8c7901c612ec38d80708003000400e80ab000f03ec002801f0cc601445f0801a80030014319801f0d9a03b40248001129e293c53a8a9f15521c2c46f88dd11d22d8456b85f3002e2ac401081d9147203fc0e68edf044e00cc0158367000d00ae5f5802a806706d41b583dc805703741e98c3880431c2c46f8b9f16c22e744a78633069a00845108d7f15d605e200bc005003e03b404e8017006e3992000c049005600e400081d91dae00d438588e90be6237456b807d0e4e28bc5048a31064e03fc113803280030124015870b11be2e7c5ce807d069a000451e8a45141600a6575803c80030e9c0768ac7000a007c01c802b0c661b340148001000a007c33180510e1623a42f988dd17a22b5c5ad86330d9a009457f832901820394023873d0d02055c70c8c630171011e2c9859503d602043df881302fe06dc02340018e1623a42f988dd17a22b5c5ad88df173e2d8403e8aa114322fac0128327065235fc3d481b107a61eec3f988c71be6301402a873d049201ec000822a80ab1654023cd8f180100a60768ac7000a007c331805100720124015870b11d217cc47388a111ba2f4456b8b5b00fa1b345358a6d06522bfc07f80c10052170c02a873d035e06dc29486810d360bdc0ab8e19015100a647485f30b16164c2c78595005207ac25783a10f7e2f8407c80b50536039c054403981da1c2c46e8bd115ae2d6c00f8005006e076431986cd13fa1c9c0128701145100de002801f0cc61a94089814c8057001400f802103c2007c002802103b2012407686cd002e3b5c18589fd0e4e28bc48f8a310e1635d446e88e711d22b745ad88a10be608a46f080ff00521cf46ca869b023601d2014c5930b2a01ba010c66300a20e1400dc361022603ec4854017803e001433180ed0d4a04fc6f281570c86038c1ea8113002e04440a2814d04f60a7413b83c90642003c06880b301860692002c121027a0084076801f0d9a2adc54c8ef70e1623745ad8ad717a2009453f80050e022aac00d8468804b163c07b873d17b635641f88055005100860108005003e03b43928a4f153e1c2c46f8b61004a00ac5108d7f00c204f42928ab10e16237456b80c111ca2c6446f8b9f129e00dc00d8a07023a35d4121854d074a1a5c10d83410f7a3184000c00101f1006e09786730036033c087872f04e900de558858b006e281c08e854d031a136c03440378ce6006a015c01f000a19cc08980fb00e608340c284130bcd009638588df16c2007c002867315e23232010c0491d4d002e08980fb0a2a145c0398289017d0016090870711ce228446f8b9d009200ac53a80ed153e2aa455b8a4f129e007c366805d1b2a00e45108005156219542d281c30362204c0058047180a27b450388e90be6239458c86cd0d320bbc61882a30d2e045c5ac882d14c6110422786250a8e012c01081470919002e53a88df173a253c47388a11b2a19542d288dd17a2239458c8b9f16c21b345428c09026202c42e381af01b10016380802b007228840768049149e2a7c02e8a751552237c5b08beb11ce22846ca894f173e2a1411f815110b22f6c62c85eb11ba2f445ce8169001600140f68b271872115c03f809080172a1407a894f11be2e7c11f81b102a223a42f988dd17a22b5c5b08a75006e0094226806316a60a8c0b8830d00160c9a01cc05d11ca2c6446f8b61173a01240158a7501da2a7c5548ab7149e253c00f86cd027a2fac17c80391562017c0db89ed00ee281c4478d3f0a9a1a5c08d4039809200ac53a80ed153e2aa446f8b61156e01745f5813d149e239c4508d9511ba2f4447287fd129e1c045428c5917b63ad407a816900ee016c503844d18e2093c01c83251b9d017e1a688df173a29d455486550616239c4508d9511d217cc4728b19129e171c02f8075035202c202ec8e90be6239458c88df16c22e74024802b14ea03b454f8aa9156e293c4a7801f0d9a019c5588655027a01ac5e18d7f0b4a01740e1804710261a641778c31040a1a5c26b8b5880d703b454f8a4f003e012453a8aa905f21ca455888e51632253c366806b13da01dc503897510c20e32035c30b11be2e7453a8aa91562195447485f311ca2c645b0894f036e08c4035805f012a06c4542811905e637b203bc385066a396c18d80d701f60902035c34d0616149453a8aa9156206dc02f88df173a195447485f311ca2c64473894f0d3201ac03a81b1047635d4051897480bf23a42f988df173a017a035c1b711422e5c06385c900d6022203ac0950386328a02fc6571be9011e46f8b6117d6239c45088e50ffa35fc1b681f300be06cc0648b7710f2)) (q (ReplayFast.packedGroup 6 0x1400c8a9f1576298c28486070252044c3ea8c350b1612ec45b8abf016a2d146254009800e001451089ed0e16237c5b08b9f001a0b4a003c00515762aa40768007156e193c01d4007800a2aa451080ed011e237c5cf8b9d129e00041e88007140e085c018400781da00145548009009229d408486331576288404788e7114223745e88ad711ca2c6446f8b9f16c22e7454f894f00020f4419d8017147234745808a63009600845428169005e2fac558861303ee0094003864d0cb6049409f83fb0016003c63880bb037e081466780e51b5d001e46e8ad711ca32840ae80070db1009611d82dd0aae084c14483d68043012c51c8d1d06762aec5548a9f129e151c3808ab100762bac48e86590362002c05d88190272069c07283290b8602942e4400b862617445ba400981da00144f68aa91442023c46f8b9f16c2012453a812700750016005800500120084729802380020cc407d809880430014000800906620e3c00583690e0e237c5b0801f02521c6c1068413064602ec28d8ed6801300247238b4700460124010800902520a24392870b11ce228446e8ad711ca2c6403e8a1b14de00942c78a7f0e0200aa012c5c10b86092405e81490609008600280010016006c0048e53009201f40118001000a0cec004800b025e0314094872d0266082417d804503be097c0208725143634c40cb870b11ba2b5c4728b1910d6328452e8cf115562e9436d8477105a16542ab81068013002c00f8eab0016007c3348049000a03b400482171d3a27c401080250fba3a7a012cd4102f9008600f803f0a1217e4029401f8cd2000409480fb003d0026000833b0012006e06d81288013005c000866902461424385860711ca21ac0c88ed909fe006c004812904120bec0fd8ed51a35006e0208257072e11e2004c001124a0e441f7810d01c6025c671825e800b00147238049000a03b44f4870b11ba2f446618ad711be2e7c5b08a710016003450e8009140600e43808a3504ba2ab2002c00b0092001400d8e5300020e3c016802707ca0d7407088b10251006e0008005071e03b4005801182520834112400580921c2c47388a111ba2b5c5ad88df173e006c0108033009e0124008801b0e020014012870b11ca2c64603817713cd00ce392803314dd008607680490069006e008804901da085c000800b0cd21c2c46f8b9f025203ec00f89f111ca2c645b0801b056e3a7a00fc10501d601b200dc21700363a7450489d7001b2c8c06481e3001a309200dc113003d0046005800901da004400d8021006a013c01e40358e16237c5b089e1142a303c5344021803603b4008800b02961c2c46e825b0016057c33e84c8803703b4008870b0042237200cc66900020a2c0af80188023002c01a80ed0022008c024803d0b1600dc273800b027a0004097801b0c3e1cb409480fb161a0bec7808239026e0f943b2401b80ca1cb407d85e7087212ec205801a807b1c2c47388a111ba2b5c5ad88df173e00047298033018900de00580298c0e00d40ac85e28023002c0088029006b08240944029801600a433480ed184a15e430f806509763bbc32084ef09da006e00d85368053000402b8018802319a464981330119002e00580111d5d002e008802900020e3c0058013066200d40fc8000806b1c9c5138a2516a20c2416d402980221c2446f8b9d173e2ed401a800107a21c9c5048029144d00d609680118022005c7234011802e37dc00b800b0002004401a80131b6a3bc40f18d7714ba2d445374035869a1c2446f8b9d173e2ed400083d10e4a2f0c71b80828023005c0058001006a004c6da8ef10e0e078c06288df173a004201ac017069a1c2446f8b9d00022e7c5da8049018a0f440148bc2804b00dc4f7401f922a000409f80fb020a01ca005c01f1d56002c076870911ba2f4400f80250e12239458c872713e21c0415b81d4803f007c00580ed0e12239446e8b1917a21c9454c89e700561c046f38a7e8057065c250401f809200e401580ed0016012438388df173e007c2c7803501be35cc53289f701a6277201ac70711be2d84023803513c6303c50b403580161c1c46f8b9f11ce2e5c7358b9d069a00041e8803d008e002c38388df173e2d843808034808f002c02489f50e02061c70f8a6c8057002c024870711be2e7c01c802b154a280c5388a1d01a627a201cc00106fe040c08980fb00e609f440b836107ca0c7a015c04900161c1c4738b971cd623745e888df173e2e741a6800107a200ac01c8047007a278a023cc4713ee28440698a7a8073002c024870711be2e7c4738b971cd6239458c8b61173a00041a683d100561c0401c8035007b275401889d280732a843458ef8806b00d406980379aaa387c50c4035981e27ba015c70711ce2e5c73588df173e2e7400083d114d6283c7828082803f2a5453489e1142a034c4fd400b80563aac01580ed0e0e23745e8802501da00ac00580490e0e239458c8ca111be2d845ce87011db2164c2ca8ed70e4e2ef451789d714621a2c48e85f100b208c40ba400b80563aac076802b0e0e237400f802b01da01243838ed911ce22844728b1911be2d8476b8727145e275c160870103aa1a2c416800a80570004015832f0092005c013402b8056394c0158e47009200ac00080c500fa1c945e1800107a20134551403380fa1c944f38a1b0492) (q (ReplayFast.packedGroup 4 0x1c1c46e8bd111be2d8453a8007153e253c4f68701150a05a462382310b1a003c5318605015e04a2007c70711ca21ac3fe84ff00862d240508413037a1474125400d80160da4003400b800a2aec554800701da0024503870911ca1ff40248a7500162ac401d82211c3e1b4407d824503c617440c2400b800a0004003800b002627b40248a7515520024503870911ba2f4456b88df16c22e7455d894f0e022a1462380ef16062fac11883e31b5e0d4c0f8887e801700140248a750e12033446f4009800e0004197838f0e8604a2003c007000a03b455d800100122adc0078a071cca1c241bf88e516323954558800b0c0a00340be85e3085a04a4483820302a5002e0768005000e0024005800f1cca2aec55b8a0714421c24472804914ea239c45088dd15ae21ac65088df173e2d840008109153e253c1e88a6309fe14b4119800d0faa172405e8019082610742f383fb03c60c5a00cc4710a36135c0658100801f002c0028009156e001c51080ed153e2aec4a7800107a208ec0248a750e16237c4728b6119422c640078ab102761a6400c801b14c5006627f8d8709f63b1c6bf83d6801f00a4003400d8e5a04ba005c005144227b438588df16c201246ed4009800e00140768009003e3992004c009000e000438588e71142006c334801f01da) (ReplayFast.packedGroup 2 0x2000c3b081230cf204a2001c003023e000c00a801d002e02aa001c00301da001455d8009140e1c1c4728b1900160004003838f001a2ac472a8011156d0036002800d0e0e237c5b0800b000e003c011813d00020cc41c781290e36083420981810645003e00580050012281c00680ed1576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2156231 : (runProg 6 (evenMask 217) (s2156231,get4 s2156231 0) p2156231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h45 h52 h58 h59 h61 h64 h91 h110 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2156231 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z4043,Z876,Z876⟩,Z1640,Z2674⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3712,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,Z4128,Z1048,Z1048⟩,Z1839,Z2806⟩,⟨⟨(R Z521 u91 91),Z3884,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1207,Z2033,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u7 Z691 7),Z3967,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1512,(R u126 (R u110 Z2369 110) 126),Z3331⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3572,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z907 27),Z4062,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1707,Z2690⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3762,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4147,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1889,Z2830⟩,⟨⟨Z561,Z3912,Z561,Z561⟩,(R (R Z1320 u89 89) u122 122),(R u110 Z2161 110),Z3098⟩,⟨⟨(R u71 Z730 71),Z3988,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1538,Z2409,Z3382⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z957,(R Z4093 u45 45),Z957,Z957⟩,Z1746,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z428,Z3808,Z428,Z428⟩,(R u7 Z1129 7),(R u70 Z1944 70),Z2853⟩,⟨⟨Z581,Z3928,Z581,Z581⟩,Z1421,Z2254,(R u123 Z3244 123)⟩,⟨⟨Z775,Z4004,Z775,Z775⟩,Z1570,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3432⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3649,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z999,Z4110,Z999,Z999⟩,Z1777,Z2780⟩,⟨⟨Z469,Z3860,Z469,Z469⟩,Z1170,(R u71 Z1993 71),Z2896⟩,⟨⟨Z633,Z3948,Z633,Z633⟩,(R (R Z1479 u89 89) u125 125),Z2271,(R u126 Z3305 126)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4024,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1613 u28 28) u64 64),(R (R Z2588 u113 113) u122 122),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4049,Z884,Z884⟩,(R (R Z1661 u41 41) u49 49),Z2678⟩,⟨⟨(R u71 Z308 71),Z3718,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,(R Z4133 u45 45),Z1057,Z1057⟩,Z1847,Z2810⟩,⟨⟨Z527,Z3897,Z527,Z527⟩,Z1214,Z2048,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3971,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u126 Z1517 126),(R u110 Z2377 110),Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3578,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z916 27),Z4080,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1720,Z2694⟩,⟨⟨Z368,Z3778,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4152,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1900 u69 69),Z2835⟩,⟨⟨Z567,Z3916,Z567,Z567⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z743,Z3992,Z743,Z743⟩,Z1543,Z2420,Z3388⟩⟩,⟨⟨⟨Z164,Z3623,Z164,Z164⟩,⟨(R (R Z976 u28 28) u52 52),Z4097,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1752,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z437,Z3823,Z437,Z437⟩,(R u71 Z1142 71),(R u70 Z1950 70),Z2857⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3932,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R Z1425 u91 91),Z2259,(R u123 Z3256 123)⟩,⟨⟨Z787,Z4008,Z787,Z787⟩,(R Z1582 u91 91),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3439⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3654,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1003,Z4115,Z1003,Z1003⟩,Z1798,(R u126 Z2784 126)⟩,⟨⟨Z478,Z3864,Z478,Z478⟩,Z1178,(R u71 Z2000 71),Z2903⟩,⟨⟨(R Z656 u46 46),Z3954,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1483,(R u110 Z2304 110),Z3310⟩,⟨⟨Z850,Z4028,Z850,Z850⟩,Z1623,(R Z2593 u122 122),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z4053,Z894,Z894⟩,(R (R Z1687 u105 105) u113 113),Z2682⟩,⟨⟨(R u71 Z312 71),Z3724,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),(R Z4137 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1851,Z2814⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3902,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2063,(R u123 Z3083 123)⟩,⟨⟨Z709,Z3977,Z709,Z709⟩,(R u126 Z1522 126),Z2389,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3593,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z4084,Z931,Z931⟩,Z1727,Z2698⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3784,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1110,Z4157,Z1110,Z1110⟩,(R u6 Z1912 6),Z2839⟩,⟨⟨Z573,Z3920,Z573,Z573⟩,Z1413,(R u123 Z2206 123),(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨Z751,Z3996,Z751,Z751⟩,(R u27 Z1547 27),Z2429,Z3410⟩⟩,⟨⟨⟨Z190,Z3633,Z190,Z190⟩,⟨Z988,Z4102,Z988,Z988⟩,Z1760,Z2756⟩,⟨⟨Z450,Z3827,Z450,Z450⟩,(R u71 Z1150 71),(R u7 Z1967 7),Z2863⟩,⟨⟨Z618,Z3938,Z618,Z618⟩,(R u61 Z1437 61),Z2263,(R u126 Z3292 126)⟩,⟨⟨Z792,Z4014,Z792,Z792⟩,Z1587,Z2560,Z3446⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3663,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4119,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1820 u44 44) u52 52),(R u126 Z2788 126)⟩,⟨⟨(R u27 Z486 27),Z3868,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1190,Z2005,Z2909⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3958,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1492,(R u110 Z2356 110),Z3319⟩,⟨⟨Z858,Z4034,Z858,Z858⟩,Z1631,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z900 27),Z4057,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1699,Z2686⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3758,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4142,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1879,Z2819⟩,⟨⟨Z554,Z3906,Z554,Z554⟩,Z1309,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u123 Z3088 123)⟩,⟨⟨(R u71 Z723 71),Z3982,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1528,Z2401,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z950 u91 91),Z4089,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1741,(R u61 Z2715 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3791,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1120 7),Z4162,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1935 70),Z2844⟩,⟨⟨Z577,Z3924,Z577,Z577⟩,Z1417,Z2250,(R u61 Z3227 61)⟩,⟨⟨Z760,Z4000,Z760,Z760⟩,Z1562,Z2433,Z3417⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3642,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z995,Z4106,Z995,Z995⟩,Z1772,Z2765⟩,⟨⟨Z460,Z3831,Z460,Z460⟩,(R u71 Z1156 71),(R u7 Z1977 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3944,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1468,Z2267,(R u126 Z3301 126)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4019,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1601,(R (R Z2567 u52 52) u58 58),Z3469⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3696,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z4124,Z1035,Z1035⟩,(R (R Z1825 u44 44) u52 52),(R u126 Z2794 126)⟩,⟨⟨Z496,Z3880,Z496,Z496⟩,Z1196,Z2022,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),(R Z3962 u45 45),(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1508,(R u110 Z2362 110),Z3323⟩,⟨⟨Z868,(R Z4039 u45 45),Z868,Z868⟩,Z1636,(R u123 Z2625 123),Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z4044,Z878,Z878⟩,(R u1 Z1644 1),Z2675⟩,⟨⟨(R u71 Z301 71),Z3713,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z4129,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1841,Z2807⟩,⟨⟨(R Z524 u91 91),Z3885,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1210,Z2034,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R u7 Z694 7),Z3968,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1513,(R u126 (R u110 Z2371 110) 126),Z3333⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3574,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z909 27),Z4077,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1710,Z2691⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3763,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4148,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1890,Z2832⟩,⟨⟨Z564,Z3913,Z564,Z564⟩,(R Z1321 u122 122),(R (R Z2167 u105 105) u122 122),(R Z3104 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3989,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1539 27),Z2414,Z3384⟩⟩,⟨⟨⟨Z161,Z3618,Z161,Z161⟩,⟨Z963,Z4094,Z963,Z963⟩,Z1748,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z431,Z3816,Z431,Z431⟩,(R u7 Z1130 7),(R u110 (R u70 Z1946 70) 110),Z2854⟩,⟨⟨Z583,Z3929,Z583,Z583⟩,(R Z1422 u91 91),Z2256,Z3246⟩,⟨⟨Z777,Z4005,Z777,Z777⟩,Z1575,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3433⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3651,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1000,Z4112,Z1000,Z1000⟩,Z1778,(R u126 Z2781 126)⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,Z1172,(R u71 Z1994 71),Z2898⟩,⟨⟨(R u6 Z644 6),Z3951,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1480 u89 89) u125 125),Z2272,(R u126 Z3306 126)⟩,⟨⟨Z845,Z4025,Z845,Z845⟩,Z1614,(R (R Z2589 u113 113) u122 122),Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z4050,Z886,Z886⟩,(R u65 Z1670 65),Z2679⟩,⟨⟨(R u71 Z309 71),Z3719,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),(R Z4134 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1848,Z2811⟩,⟨⟨Z528,Z3898,Z528,Z528⟩,Z1269,Z2054,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3972,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1518,Z2382,Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3579,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,(R Z4081 u45 45),Z921,Z921⟩,Z1721,Z2695⟩,⟨⟨(R u1 Z370 1),Z3780,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z4153,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1901 u69 69),Z2836⟩,⟨⟨Z568,Z3917,Z568,Z568⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R u61 (R Z3129 u45 45) 61) u62 62)⟩,⟨⟨Z745,Z3993,Z745,Z745⟩,Z1544,Z2421,Z3390⟩⟩,⟨⟨⟨Z187,Z3625,Z187,Z187⟩,⟨(R (R Z977 u28 28) u52 52),Z4098,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1754,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z440,Z3824,Z440,Z440⟩,(R u71 Z1144 71),(R u110 (R u70 Z1951 70) 110),Z2858⟩,⟨⟨Z609,Z3933,Z609,Z609⟩,(R Z1426 u91 91),Z2260,Z3257⟩,⟨⟨Z789,Z4009,Z789,Z789⟩,(R Z1583 u91 91),(R u110 Z2462 110),Z3441⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3656,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1004,Z4116,Z1004,Z1004⟩,Z1799,Z2785⟩,⟨⟨(R u27 Z480 27),Z3865,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1181,(R u71 Z2002 71),Z2906⟩,⟨⟨(R u70 Z661 70),Z3955,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1484,(R u110 Z2306 110),Z3315⟩,⟨⟨Z852,Z4029,Z852,Z852⟩,Z1626,Z2594,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,(R Z4054 u45 45),Z896,Z896⟩,Z1693,Z2683⟩,⟨⟨(R u71 Z313 71),Z3754,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),(R Z4139 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1852,Z2815⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3903,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2117,(R u123 Z3084 123)⟩,⟨⟨(R u71 Z714 71),Z3978,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1523 126),Z2390,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3598,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z945 u91 91),Z4085,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1731,Z2700⟩,⟨⟨(R u65 Z396 65),Z3786,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4158,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1918 6),Z2840⟩,⟨⟨Z574,(R Z3921 u45 45),Z574,Z574⟩,Z1414,(R u123 Z2213 123),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z752,(R Z3997 u45 45),Z752,Z752⟩,(R u27 Z1552 27),Z2430,Z3412⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3635,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z990,Z4103,Z990,Z990⟩,Z1763,Z2757⟩,⟨⟨Z451,Z3828,Z451,Z451⟩,(R u71 Z1152 71),(R u7 Z1971 7),Z2869⟩,⟨⟨Z619,Z3940,Z619,Z619⟩,(R u61 Z1443 61),Z2264,(R u126 Z3293 126)⟩,⟨⟨(R u1 Z795 1),Z4015,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1589,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3456⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3670,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1028 u5 5),Z4120,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1821 u44 44),(R u126 Z2790 126)⟩,⟨⟨Z487,Z3870,Z487,Z487⟩,Z1191,Z2011,Z2910⟩,⟨⟨(R u70 Z670 70),Z3959,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1493,(R u126 (R u110 Z2358 110) 126),Z3320⟩,⟨⟨Z860,Z4035,Z860,Z860⟩,Z1633,(R (R Z2617 u49 49) u52 52),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z4058,Z902,Z902⟩,Z1701,Z2687⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3759,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z4143,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1881,Z2823⟩,⟨⟨Z555,Z3907,Z555,Z555⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3095⟩,⟨⟨(R u71 Z726 71),Z3983,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,(R Z2404 u45 45),Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z4090,Z951,Z951⟩,Z1742,(R Z2723 u49 49)⟩,⟨⟨Z421,Z3792,Z421,Z421⟩,⟨(R u7 Z1122 7),Z4164,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1938 70),Z2845⟩,⟨⟨Z578,Z3925,Z578,Z578⟩,Z1418,Z2251,Z3231⟩,⟨⟨Z761,Z4001,Z761,Z761⟩,Z1563,Z2434,Z3424⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3644,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z996,Z4107,Z996,Z996⟩,Z1773,Z2766⟩,⟨⟨Z463,Z3854,Z463,Z463⟩,Z1158,(R u7 Z1978 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3945,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1476 u89 89) u125 125),Z2268,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z821 65),Z4021,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1609 u28 28) u64 64),Z2579,Z3470⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3707,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4125,Z1037,Z1037⟩,Z1828,(R u126 Z2796 126)⟩,⟨⟨Z501,Z3881,Z501,Z501⟩,Z1200,Z2023,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3964,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1509,(R u126 (R u110 Z2363 110) 126),Z3324⟩,⟨⟨Z872,Z4040,Z872,Z872⟩,Z1637,Z2630,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z4045,Z880,Z880⟩,(R u1 Z1647 1),Z2676⟩,⟨⟨(R u71 Z302 71),Z3715,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z4131,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1842,Z2808⟩,⟨⟨(R Z525 u91 91),Z3886,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1212,Z2038,Z3052⟩,⟨⟨(R u7 Z695 7),Z3969,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u126 Z1514 126),(R u126 (R u110 Z2372 110) 126),Z3335⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3575,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z4078,Z911,Z911⟩,Z1715,Z2692⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3775,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4149,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1892,Z2833⟩,⟨⟨Z565,Z3914,Z565,Z565⟩,(R u27 Z1339 27),Z2170,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z735,Z3990,Z735,Z735⟩,(R u27 Z1540 27),Z2418,Z3385⟩⟩,⟨⟨⟨Z162,Z3619,Z162,Z162⟩,⟨(R (R Z973 u28 28) u52 52),Z4095,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1749,(R Z2749 u113 113)⟩,⟨⟨Z433,Z3817,Z433,Z433⟩,Z1132,(R u70 Z1947 70),Z2855⟩,⟨⟨Z586,Z3930,Z586,Z586⟩,(R Z1423 u91 91),Z2257,(R u123 Z3254 123)⟩,⟨⟨Z781,Z4006,Z781,Z781⟩,Z1576,(R (R Z2459 u46 46) u64 64),Z3434⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3652,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1001,Z4113,Z1001,Z1001⟩,Z1780,Z2782⟩,⟨⟨Z474,Z3862,Z474,Z474⟩,Z1174,(R u71 Z1997 71),Z2899⟩,⟨⟨(R u6 Z647 6),Z3952,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,Z2274,Z3307⟩,⟨⟨Z847,Z4026,Z847,Z847⟩,Z1620,(R (R Z2591 u113 113) u122 122),Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z4051,Z889,Z889⟩,(R u65 Z1673 65),Z2680⟩,⟨⟨(R u71 Z310 71),Z3721,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),(R Z4135 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1849,Z2812⟩,⟨⟨Z532,Z3900,Z532,Z532⟩,Z1286,Z2059,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z704 7),Z3973,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1519,Z2387,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3589,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z4082,Z925,Z925⟩,Z1722,Z2696⟩,⟨⟨(R u1 Z373 1),Z3782,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z4154,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1902 u69 69),Z2837⟩,⟨⟨Z569,Z3918,Z569,Z569⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u126 (R u110 Z3198 110) 126)⟩,⟨⟨Z746,Z3994,Z746,Z746⟩,(R u27 Z1545 27),Z2422,Z3403⟩⟩,⟨⟨⟨Z188,Z3629,Z188,Z188⟩,⟨Z981,Z4099,Z981,Z981⟩,Z1757,Z2753⟩,⟨⟨Z442,Z3825,Z442,Z442⟩,(R u71 Z1146 71),Z1958,Z2859⟩,⟨⟨Z612,Z3934,Z612,Z612⟩,Z1428,Z2261,(R Z3261 u125 125)⟩,⟨⟨Z790,Z4010,Z790,Z790⟩,(R Z1585 u91 91),(R u110 Z2472 110),Z3443⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3658,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1005,Z4117,Z1005,Z1005⟩,Z1800,Z2786⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,Z1184,(R u71 Z2003 71),Z2907⟩,⟨⟨(R u70 Z664 70),Z3956,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,(R u110 Z2311 110),Z3317⟩,⟨⟨Z854,Z4031,Z854,Z854⟩,Z1627,Z2613,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z4055,Z898,Z898⟩,Z1696,Z2684⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3756,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4140,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1874 u5 5) u45 45),Z2817⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3904,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1294 u25 25) u58 58),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R u123 Z3085 123)⟩,⟨⟨(R u71 Z717 71),Z3980,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u126 Z1525 126),Z2392,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3602,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z948 u91 91),Z4086,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1733,(R u61 Z2702 61)⟩,⟨⟨(R u65 Z399 65),Z3787,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4159,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1921 6),Z2841⟩,⟨⟨Z575,(R Z3922 u45 45),Z575,Z575⟩,Z1415,(R u123 Z2216 123),Z3211⟩,⟨⟨Z755,(R Z3998 u45 45),Z755,Z755⟩,(R u27 Z1553 27),Z2431,Z3413⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3639,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z992,(R Z4104 u45 45),Z992,Z992⟩,Z1768,Z2759⟩,⟨⟨Z457,Z3829,Z457,Z457⟩,(R u71 Z1153 71),(R u7 Z1973 7),Z2875⟩,⟨⟨Z622,Z3941,Z622,Z622⟩,(R Z1449 u25 25),Z2265,(R u126 Z3294 126)⟩,⟨⟨(R u1 Z798 1),Z4016,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1590,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3460⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3689,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z4122,Z1032,Z1032⟩,(R (R Z1823 u44 44) u52 52),Z2792⟩,⟨⟨(R u27 Z490 27),Z3871,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1193,Z2016,Z2911⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3960,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1505 u62 62),(R u110 Z2360 110),Z3321⟩,⟨⟨Z863,Z4037,Z863,Z863⟩,Z1634,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R u27 Z903 27),Z4059,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1704,Z2688⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3760,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4144,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1884,Z2824⟩,⟨⟨Z557,Z3908,Z557,Z557⟩,(R (R Z1318 u89 89) u122 122),(R u110 Z2154 110),Z3096⟩,⟨⟨(R u71 Z727 71),Z3984,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1535 27),(R Z2406 u45 45),Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3614,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z4091,Z952,Z952⟩,Z1744,Z2729⟩,⟨⟨Z424,Z3803,Z424,Z424⟩,⟨(R u7 Z1124 7),Z4166,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u110 (R u70 Z1940 70) 110),Z2846⟩,⟨⟨Z579,Z3926,Z579,Z579⟩,Z1419,Z2252,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z763,Z4002,Z763,Z763⟩,Z1564,Z2435,Z3425⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3645,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z997,Z4108,Z997,Z997⟩,Z1774,(R Z2777 u62 62)⟩,⟨⟨Z466,Z3858,Z466,Z466⟩,Z1163,(R u71 Z1988 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z630 u69 69),Z3946,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1477 u89 89) u125 125),Z2269,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z824 65),Z4022,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1610 u28 28) u64 64),Z2580,Z3471⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3708,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z4126,Z1039,Z1039⟩,Z1833,(R u126 Z2797 126)⟩,⟨⟨Z504,Z3882,Z504,Z504⟩,Z1202,Z2025,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z686,Z3965,Z686,Z686⟩,Z1510,(R u126 (R u110 Z2365 110) 126),Z3327⟩,⟨⟨Z873,Z4041,Z873,Z873⟩,Z1638,(R u123 Z2640 123),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4047,Z882,Z882⟩,(R u1 Z1653 1),Z2677⟩,⟨⟨(R u71 Z303 71),Z3716,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),(R Z4132 u45 45),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1846,Z2809⟩,⟨⟨(R Z526 u91 91),Z3896,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1213,Z2045,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3970,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u126 Z1516 126),(R u126 (R u110 Z2374 110) 126),Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3577,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z913 27),Z4079,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1716,Z2693⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3776,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z4150,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1895,Z2834⟩,⟨⟨Z566,Z3915,Z566,Z566⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),Z2188,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z739,Z3991,Z739,Z739⟩,(R u27 Z1541 27),Z2419,Z3386⟩⟩,⟨⟨⟨Z163,Z3620,Z163,Z163⟩,⟨(R (R Z975 u28 28) u52 52),Z4096,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1751,(R Z2750 u125 125)⟩,⟨⟨Z434,Z3820,Z434,Z434⟩,(R u71 Z1139 71),(R u110 (R u70 Z1949 70) 110),Z2856⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3931,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1424 u91 91),Z2258,(R u123 Z3255 123)⟩,⟨⟨Z784,Z4007,Z784,Z784⟩,(R Z1581 u91 91),(R (R Z2460 u44 44) u64 64),Z3437⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3653,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1002,(R Z4114 u45 45),Z1002,Z1002⟩,Z1783,Z2783⟩,⟨⟨(R u27 Z477 27),Z3863,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1176,(R u71 Z1999 71),Z2902⟩,⟨⟨(R u6 Z650 6),Z3953,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1482,Z2275,Z3308⟩,⟨⟨Z849,Z4027,Z849,Z849⟩,Z1621,(R (R Z2592 u113 113) u122 122),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z4052,Z892,Z892⟩,(R u65 Z1679 65),Z2681⟩,⟨⟨(R u71 Z311 71),Z3722,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),(R Z4136 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1850,Z2813⟩,⟨⟨Z538,Z3901,Z538,Z538⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2061,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3974,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u126 Z1520 126),Z2388,Z3352⟩⟩,⟨⟨⟨Z88,Z3591,Z88,Z88⟩,⟨Z928,Z4083,Z928,Z928⟩,Z1725,Z2697⟩,⟨⟨(R u1 Z379 1),Z3783,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1105,Z4155,Z1105,Z1105⟩,Z1905,Z2838⟩,⟨⟨Z570,Z3919,Z570,Z570⟩,Z1412,(R (R Z2195 u44 44) u59 59),(R u126 (R u110 Z3200 110) 126)⟩,⟨⟨Z749,Z3995,Z749,Z749⟩,(R u27 Z1546 27),Z2424,Z3408⟩⟩,⟨⟨⟨Z189,Z3632,Z189,Z189⟩,⟨Z984,Z4101,Z984,Z984⟩,Z1758,Z2754⟩,⟨⟨Z443,Z3826,Z443,Z443⟩,(R u71 Z1148 71),(R u7 Z1965 7),Z2862⟩,⟨⟨Z616,Z3937,Z616,Z616⟩,(R u61 Z1432 61),Z2262,(R u126 Z3291 126)⟩,⟨⟨Z791,Z4013,Z791,Z791⟩,(R Z1586 u91 91),Z2541,Z3445⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3661,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4118,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1803,(R u126 Z2787 126)⟩,⟨⟨(R u27 Z484 27),Z3867,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1186,(R u71 Z2004 71),Z2908⟩,⟨⟨(R u70 Z667 70),Z3957,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,(R (R Z2328 u105 105) u125 125),Z3318⟩,⟨⟨Z856,Z4032,Z856,Z856⟩,Z1628,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,Z4056,Z899,Z899⟩,Z1698,Z2685⟩,⟨⟨Z315,Z3757,Z315,Z315⟩,⟨(R u6 Z1076 6),Z4141,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1876 u5 5) u45 45),Z2818⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3905,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1295 u28 28) u58 58),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R u123 Z3087 123)⟩,⟨⟨(R u71 Z720 71),Z3981,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 Z1526 126),Z2399,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3603,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z949 u91 91),Z4087,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1736,(R u61 Z2714 61)⟩,⟨⟨(R u65 Z405 65),Z3789,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4161,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1924 6),Z2843⟩,⟨⟨Z576,Z3923,Z576,Z576⟩,Z1416,(R Z2218 u105 105),(R u61 Z3225 61)⟩,⟨⟨Z758,Z3999,Z758,Z758⟩,Z1558,Z2432,Z3415⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3641,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z993,Z4105,Z993,Z993⟩,Z1769,Z2760⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,(R u71 Z1155 71),(R u7 Z1976 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z625,Z3942,Z625,Z625⟩,Z1456,Z2266,Z3300⟩,⟨⟨(R u1 Z804 1),Z4018,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1595,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3465⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3690,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,(R Z4123 u45 45),Z1034,Z1034⟩,(R (R Z1824 u44 44) u52 52),(R u126 Z2793 126)⟩,⟨⟨(R u27 Z493 27),Z3875,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1194,Z2019,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u70 Z676 70),(R Z3961 u45 45),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1506 u62 62),(R u126 (R u110 Z2361 110) 126),Z3322⟩,⟨⟨Z866,Z4038,Z866,Z866⟩,Z1635,(R (R Z2619 u52 52) u59 59),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3570,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z4060,Z905,Z905⟩,Z1705,Z2689⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3761,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4146,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1886,Z2829⟩,⟨⟨Z560,Z3911,Z560,Z560⟩,(R (R Z1319 u89 89) u122 122),(R u110 Z2156 110),Z3097⟩,⟨⟨(R u71 Z729 71),Z3987,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1537,(R Z2408 u45 45),Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3615,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,Z4092,Z954,Z954⟩,Z1745,Z2742⟩,⟨⟨Z425,Z3805,Z425,Z425⟩,(R u7 Z1127 7),(R u70 Z1941 70),Z2847⟩,⟨⟨Z580,Z3927,Z580,Z580⟩,Z1420,Z2253,(R u123 Z3242 123)⟩,⟨⟨Z771,Z4003,Z771,Z771⟩,Z1569,Z2444,Z3427⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3647,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,Z4109,Z998,Z998⟩,Z1775,(R Z2778 u62 62)⟩,⟨⟨Z468,Z3859,Z468,Z468⟩,Z1168,(R u71 Z1991 71),Z2890⟩,⟨⟨(R Z631 u69 69),Z3947,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1478 u125 125),Z2270,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z830 65),(R Z4023 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1612 u28 28) u64 64),Z2583,Z3472⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3710,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,Z4127,Z1045,Z1045⟩,Z1837,Z2802⟩,⟨⟨Z507,Z3883,Z507,Z507⟩,Z1204,Z2028,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u7 Z688 7),Z3966,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u126 Z1511 126),(R u126 (R u110 Z2367 110) 126),Z3328⟩,⟨⟨Z875,Z4042,Z875,Z875⟩,Z1639,(R Z2643 u113 113),Z3515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2156231 ok2156231)
