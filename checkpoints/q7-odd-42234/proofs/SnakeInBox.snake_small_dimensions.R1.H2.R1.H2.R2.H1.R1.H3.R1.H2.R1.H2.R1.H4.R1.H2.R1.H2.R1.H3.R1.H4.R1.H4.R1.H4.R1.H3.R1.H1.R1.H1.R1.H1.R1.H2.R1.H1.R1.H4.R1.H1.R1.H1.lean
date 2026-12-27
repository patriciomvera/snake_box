import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2314744 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424537) (lf 286739) (lf 286739)) (lf 3288703019) (lf 13758980293) (lf 141302345474265)) (node (node (lf 1252047977422446610) (lf 3277151) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12819259543) (lf 14698602707) (lf 15638012073)) (node (node (lf 4093911069) (lf 138548666662936) (lf 4093911069) (lf 4093911069)) (lf 11732696719070832476190) (lf 8265118743802991411352) (lf 9372026984762365821102)) (node (node (lf 12013854883) (lf 139652339056726) (lf 12013854883) (lf 12013854883)) (lf 118211393167559) (lf 8265136760400524181660) (lf 1720444884026638398))) (node (node (node (lf 368669) (lf 3195179) (lf 368669) (lf 368669)) (lf 4228259887) (lf 7449862223) (lf 15570862244)) (node (node (lf 10330428896601853558792) (lf 3309933) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614182553) (lf 121510330671253) (lf 130857655943338)) (node (node (lf 1302559) (lf 1638472) (lf 1302559) (lf 1302559)) (lf 1441185969646010400) (lf 121510733439179) (lf 1007715)) (node (node (lf 11745435815) (lf 136354877866086) (lf 11745435815) (lf 11745435815)) (lf 12101532526851584983048) (lf 69825364451415) (lf 141304358904033))) (node (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 53331750395977) (lf 131407143297191)) (node (node (lf 119309428007061) (lf 3408249) (lf 119309428007061) (lf 119309428007061)) (lf 103916399583387) (lf 122610110881991) (lf 62129856897103)) (node (node (lf 12819095707) (lf 126456320278586) (lf 12819095707) (lf 12819095707)) (lf 14161633475) (lf 68725987057755) (lf 141303956185273)) (node (lf 101716168335525) (lf 8560226109437932765320) (lf 140202833862815) (lf 3260675))) (node (node (node (lf 46731190509587) (lf 3178833) (lf 46731190509587) (lf 46731190509587)) (lf 131953275011240) (lf 1080987069898670284) (lf 66527500509225)) (node (node (lf 102814874558611) (lf 3408255) (lf 102814874558611) (lf 102814874558611)) (lf 8389107741) (lf 136904298930391) (lf 132507192090799)) (node (node (lf 123705863954589) (lf 117661971955796) (lf 123705863954589) (lf 123705863954589)) (lf 954875284611965122) (lf 123709890977997) (lf 8255135803)) (node (lf 96218878664867) (lf 129206509461699) (lf 53332689952801) (lf 3293453)))) (node (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 14832738501) (lf 8302034753247350751392)) (node (node (lf 118208171548823) (lf 3408225) (lf 118208171548823) (lf 118208171548823)) (lf 104465954128022) (lf 14698569875) (lf 136904835670185)) (node (node (lf 6241624093) (lf 109962437656616) (lf 6241624093) (lf 6241624093)) (lf 140200551866543) (lf 9150593986187708924056) (lf 7584210993)) (node (node (lf 11342749859) (lf 131956025983066) (lf 11342749859) (lf 11342749859)) (lf 127007486173379) (lf 9298167940976408625308) (lf 141304358756543))) (node (node (node (lf 1679533) (lf 3277107) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 16040730831) (lf 1892455)) (node (node (lf 84122774184073) (lf 3342703) (lf 84122774184073) (lf 84122774184073)) (lf 33539064487979) (lf 972894631594852500) (lf 8389484621)) (node (node (lf 2080595991) (lf 1835104) (lf 2080595991) (lf 2080595991)) (lf 1597507) (lf 122610245066907) (lf 811059)) (node (node (lf 127005338427555) (lf 136355146301546) (lf 127005338427555) (lf 127005338427555)) (lf 119310502125765) (lf 69825364418639) (lf 141303956250849))) (node (node (node (lf 10134659219) (lf 3227973) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 12396716465226540220488) (lf 1071984270166769830)) (node (node (lf 7969822186296669536392) (lf 3506553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855787295844221098) (lf 118211661586583) (lf 69826438324327)) (node (node (lf 14966841503) (lf 138550948364346) (lf 14966841503) (lf 14966841503)) (lf 46734412128323) (lf 51133398294557) (lf 140754200363192)) (node (lf 101716705222821) (lf 1663051) (lf 140202699612367) (lf 3449251))) (node (node (node (lf 86321931657363) (lf 3391829) (lf 86321931657363) (lf 86321931657363)) (lf 1378133375235407890) (lf 5839167571) (lf 15638257833)) (node (node (lf 120407194820755) (lf 3539327) (lf 120407194820755) (lf 120407194820755)) (lf 103916332482716) (lf 136903762043033) (lf 140203907735759)) (node (node (lf 123156108132508) (lf 128657088397396) (lf 123156108132508) (lf 123156108132508)) (lf 47834058006599) (lf 139103053766869) (lf 1711436586065559612)) (node (lf 129204227498147) (lf 1053955576194228418) (lf 12986944728738600452128) (lf 3244303)))) (node (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 5436465223) (lf 9445746396616225063072)) (node (node (lf 14429708439) (lf 3514795) (lf 14429708439) (lf 14429708439)) (lf 1515577) (lf 1531274456545771540) (lf 7181459531)) (node (node (lf 14832345243) (lf 123156577386536) (lf 14832345243) (lf 14832345243)) (lf 1144019321196232862) (lf 51133398278171) (lf 141303419314385)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 1035941177416278210) (lf 69825498701915) (lf 140754602934462))) (node (node (node (lf 1433759) (lf 3309887) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 14966972615) (lf 13208364209916567371846)) (node (node (lf 119307817394327) (lf 3482023) (lf 119307817394327) (lf 119307817394327)) (lf 94905178124558541550665754) (lf 1540282755446358086) (lf 1639371844128178220)) (node (node (lf 6375596055) (lf 2031736) (lf 6375596055) (lf 6375596055)) (lf 5033746499) (lf 8191345281055680184474) (lf 1720498)) (node (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 119310502125705) (lf 123710025195735) (lf 1157564758855909600))) (node (node (node (lf 10403111059) (lf 3375433) (lf 10403111059) (lf 10403111059)) (lf 11216124826914795126824) (lf 132505178595533) (lf 62129454243913)) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (lf 855786745484361882) (lf 972895731106496662) (lf 69826438324271)) (node (node (lf 53328528793625) (lf 119860189937736) (lf 53328528793625) (lf 53328528793625)) (lf 117111478853827) (lf 68725987057749) (lf 8389615723)) (node (lf 6789194545579406164104) (lf 12175256455500821782594) (lf 9371954918371161194702) (lf 3383707))) (node (node (node (lf 85772108734610) (lf 3408215) (lf 85772108734610) (lf 85772108734610)) (lf 12550824099) (lf 6107619411) (lf 136904835915977)) (node (node (lf 981871590655615122) (lf 116558433779736) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 136903762026697) (lf 131407411994799)) (node (node (lf 2886000675) (lf 139652204838996) (lf 2886000675) (lf 2886000675)) (lf 56630687883331) (lf 123709890928845) (lf 140754468700348)) (node (lf 129205167055019) (lf 630859) (lf 123710025212113) (lf 3178773)))) (node (node (node (node (lf 110512261243017) (lf 3457321) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 6375989323) (lf 7181459523)) (node (node (lf 13745439023113) (lf 3457383) (lf 13745439023113) (lf 13745439023113)) (lf 66524279021593) (lf 119311307530437) (lf 15973834954)) (node (node (lf 12684861589) (lf 136350717116456) (lf 12684861589) (lf 12684861589)) (lf 4228259873) (lf 104576584825607806998102042) (lf 1153054011731804336)) (node (node (lf 1324114368627269666) (lf 138553498501216) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1646665) (lf 53332690001951) (lf 141304359002353))) (node (node (node (lf 1204243) (lf 3440961) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 1712209) (lf 13208364209366475784230)) (node (node (lf 88520954912905) (lf 3424627) (lf 88520954912905) (lf 88520954912905)) (lf 105016045559979) (lf 1540282755446259734) (lf 69826572574827)) (node (node (lf 10805829783) (lf 116560715481146) (lf 10805829783) (lf 10805829783)) (lf 13624713411) (lf 999919527894007962) (lf 25233924152)) (node (node (lf 89464347826474012186542088) (lf 139654889193596) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 128106595131529) (lf 123710025162959) (lf 3195139))) (node (node (node (lf 14161240211) (lf 3490121) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 123709085556937) (lf 57731273269289)) (node (node (lf 10404368998033204142098) (lf 3506557) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389107771) (lf 119311441764553) (lf 110621361574202983892762670)) (node (node (lf 6509830173) (lf 131954818023496) (lf 6509830173) (lf 6509830173)) (lf 117111747322053) (lf 68725718556749) (lf 8523833435)) (node (lf 58827831894059) (lf 120410282221763) (lf 9371954918370892693662) (lf 3178765))) (node (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (lf 12819308711) (lf 14430150867) (lf 16175145161)) (node (node (lf 1946378261) (lf 126454038577176) (lf 1946378261) (lf 1946378261)) (lf 8523341871) (lf 123709622395033) (lf 140203773452463)) (node (node (lf 11208532131) (lf 128657222615126) (lf 11208532131) (lf 11208532131)) (lf 12027736550504854511682) (lf 139103322218653) (lf 1720444884832075870)) (node (lf 1053944579064430763) (lf 6241755205) (lf 123710025179297) (lf 3211543))))) (node (node (node (node (node (lf 548883) (lf 3473689) (lf 548883) (lf 548883)) (lf 368683) (lf 14832738507) (lf 141302345474257)) (node (node (lf 10268893331) (lf 3318163) (lf 10268893331) (lf 10268893331)) (lf 12013854871) (lf 14430134467) (lf 136905372803273)) (node (node (lf 6241394717) (lf 139648178307096) (lf 6241394717) (lf 6241394717)) (lf 12819325103) (lf 9150593986187843240088) (lf 9372026984762097385646)) (node (node (lf 12013887651) (lf 123159932829786) (lf 12013887651) (lf 12013887651)) (lf 127007486189767) (lf 9298167940976811344028) (lf 14093884496544365527102))) (node (node (node (lf 147339658756124) (lf 3309867) (lf 147339658756124) (lf 147339658756124)) (lf 7449485359) (lf 14027448523) (lf 15570862244)) (node (node (lf 10330428900450345598984) (lf 3342701) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136351858360472) (lf 990910679573217476) (lf 8389533803)) (node (node (lf 2214846487) (lf 1736788) (lf 2214846487) (lf 2214846487)) (lf 1441185969645944864) (lf 121510733439131) (lf 1007699)) (node (node (lf 127005338443943) (lf 138553901154406) (lf 127005338443943) (lf 127005338443943)) (lf 12101532530700077023240) (lf 52232909938719) (lf 141304224751857))) (node (node (node (lf 3422740499) (lf 3424579) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715651750) (lf 62128917192781) (lf 130857454854342)) (node (node (lf 6789122479188201341064) (lf 3424633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015911276715) (lf 122610110881943) (lf 62129856897071)) (node (node (lf 14966579355) (lf 128655343566906) (lf 14966579355) (lf 14966579355)) (lf 945866985711370435) (lf 53332555816989) (lf 141303956054201)) (node (lf 92919941079177) (lf 8560262138234951729288) (lf 122610245099727) (lf 3326211))) (node (node (node (lf 46731190542357) (lf 3211601) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 1080987069898670280) (lf 16175145191)) (node (node (lf 120407060603027) (lf 3441023) (lf 120407060603027) (lf 120407060603027)) (lf 11658900734477227884572) (lf 123709622509721) (lf 140203907735783)) (node (node (lf 123705863954585) (lf 119860995244116) (lf 123705863954585) (lf 123705863954585)) (lf 1630279) (lf 139103322218715) (lf 2072701)) (node (lf 102816082665643) (lf 129207314800843) (lf 53332555735073) (lf 3326221)))) (node (node (node (node (lf 1597587) (lf 3522847) (lf 1597587) (lf 1597587)) (lf 368677) (lf 990906280989769924) (lf 9445746397716005191840)) (node (node (lf 14429659287) (lf 3440993) (lf 14429659287) (lf 14429659287)) (lf 101167016493206) (lf 8043744303020015894674) (lf 9150666052579047833768)) (node (node (lf 10805813403) (lf 116559507521576) (lf 10805813403) (lf 10805813403)) (lf 140200551866527) (lf 1794139) (lf 13577312605488242360368)) (node (node (lf 11611185315) (lf 136354072559706) (lf 11611185315) (lf 11611185315)) (lf 127008023044291) (lf 1826911) (lf 140203773386943))) (node (node (node (lf 13691617436) (lf 3391803) (lf 13691617436) (lf 13691617436)) (lf 7449600047) (lf 13893198023) (lf 57731273482311)) (node (node (lf 101715094462613) (lf 3375473) (lf 101715094462613) (lf 101715094462613)) (lf 33539064487963) (lf 990909030104334484) (lf 8389484589)) (node (node (lf 4228112411) (lf 1884262) (lf 4228112411) (lf 4228112411)) (lf 4765294659) (lf 122610245001371) (lf 679987)) (node (node (lf 15503515811) (lf 138554169589866) (lf 15503515811) (lf 15503515811)) (lf 128106595147973) (lf 69825364418591) (lf 1157564759124410608))) (node (node (node (lf 10403094675) (lf 3342661) (lf 10403094675) (lf 10403094675)) (lf 7583703087) (lf 12396716473473078771788) (lf 130857387475110)) (node (node (lf 7969822190145161576584) (lf 3539321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855787295844221082) (lf 122609976533143) (lf 61030076833871)) (node (node (lf 8191210140627843104918) (lf 139650460008506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734412161093) (lf 68725718605901) (lf 140754200232120)) (node (lf 97318121808009) (lf 58829979623499) (lf 140202699612319) (lf 3482023))) (node (node (node (lf 117108257235091) (lf 3424597) (lf 117108257235091) (lf 117108257235091)) (lf 1532083) (lf 6107603027) (lf 136905372803303)) (node (node (lf 120409073901723) (lf 1245208) (lf 120409073901723) (lf 120409073901723)) (lf 138551150198956) (lf 123709622493385) (lf 140203907735727)) (node (node (lf 123156108132504) (lf 131955623329876) (lf 123156108132504) (lf 123156108132504)) (lf 56630151028807) (lf 121510733455517) (lf 141304224522429)) (node (lf 129205167038635) (lf 1053962173398221003) (lf 1585320401457250336) (lf 3260687)))) (node (node (node (node (lf 40134926082057) (lf 3227943) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 6376005711) (lf 7181492323)) (node (node (lf 963857191877664914) (lf 3359079) (lf 963857191877664914) (lf 963857191877664914)) (lf 3825541145) (lf 1531270608053633044) (lf 61030076801099)) (node (node (lf 10805813397) (lf 126455112319016) (lf 10805813397) (lf 10805813397)) (lf 4228358201) (lf 104576584825608357357961290) (lf 141303419314353)) (node (node (lf 56627600613411) (lf 128657893703776) (lf 56627600613411) (lf 56627600613411)) (lf 1035945575462789314) (lf 53332690034719) (lf 1153061708313116862))) (node (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 16040714439) (lf 13208364209916567371814)) (node (node (lf 101715094462601) (lf 3506545) (lf 101715094462601) (lf 101715094462601)) (lf 94905178124558541550600218) (lf 12617996332616565440534) (lf 1639378441197944876)) (node (node (lf 6375858207) (lf 2064508) (lf 6375858207) (lf 6375858207)) (lf 6644392003) (lf 999920078253867162) (lf 2039929)) (node (node (lf 26940786663433) (lf 139654083887216) (lf 26940786663433) (lf 26940786663433)) (lf 119311039013061) (lf 123710025195727) (lf 1157563659344281824))) (node (node (node (lf 12013723795) (lf 3408201) (lf 12013723795) (lf 12013723795)) (lf 97318524526761) (lf 123709085573321) (lf 62129454243881)) (node (node (lf 32437673615379) (lf 3391869) (lf 32437673615379) (lf 32437673615379)) (lf 1548349) (lf 999917878962077846) (lf 69826438291535)) (node (node (lf 6509830175) (lf 123158724870216) (lf 6509830175) (lf 6509830175)) (lf 13490495683) (lf 53332555767837) (lf 8389615707)) (node (lf 8560118005452542083208) (lf 12175328513094859710530) (lf 8265145767599913156766) (lf 3178761))) (node (node (node (lf 116558434312338) (lf 3424599) (lf 116558434312338) (lf 116558434312338)) (lf 12550824083) (lf 5839151171) (lf 136904835915945)) (node (node (lf 981886983818403986) (lf 117657945423896) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341807) (lf 119311307448473) (lf 140203773485263)) (node (node (lf 3422871587) (lf 119861129461846) (lf 3422871587) (lf 3422871587)) (lf 56630687948871) (lf 139103322218709) (lf 16980345020)) (node (lf 129205167022243) (lf 5436448837) (lf 141302345490653) (lf 3227925)))) (node (node (node (node (lf 11275534473) (lf 3506473) (lf 11275534473) (lf 11275534473)) (lf 846773498580123812) (lf 7449731147) (lf 15637979301)) (node (node (lf 18143619768329) (lf 3506535) (lf 18143619768329) (lf 18143619768329)) (lf 12416524441) (lf 121510330785989) (lf 15973834922)) (node (node (lf 14832345237) (lf 138549740404776) (lf 14832345237) (lf 14832345237)) (lf 4094107681) (lf 122610379350227) (lf 1085498367650955440)) (node (node (lf 96218610196643) (lf 139653010145376) (lf 96218610196643) (lf 96218610196643)) (lf 44535120453701) (lf 69825498701903) (lf 141304359002337))) (node (node (node (lf 1543675923) (lf 3473729) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 53331750412361) (lf 131407277777095)) (node (node (lf 101715631349909) (lf 3473779) (lf 101715631349909) (lf 101715631349909)) (lf 105016045559963) (lf 12617996332616565440534) (lf 62129856929871)) (node (node (lf 12819112095) (lf 117660227125306) (lf 12819112095) (lf 12819112095)) (lf 14161584323) (lf 1810525) (lf 206716307046456)) (node (lf 89464347826477860678582280) (lf 128107668971721) (lf 140202833862871) (lf 3219847))) (node (node (node (lf 7748434236364146507923) (lf 3162443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318457409704) (lf 132506252353737) (lf 66528037642313)) (node (node (lf 87421711769747) (lf 3539325) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860077) (lf 136903762043093) (lf 132507192090855)) (node (node (lf 6509830169) (lf 136352864600136) (lf 6509830169) (lf 6509830169)) (lf 13758963909) (lf 68725718556701) (lf 8523833403)) (node (lf 58827831861283) (lf 129206375243971) (lf 1843297) (lf 3195149))) (node (node (node (lf 47830433718291) (lf 3391835) (lf 47830433718291) (lf 47830433718291)) (lf 12819308695) (lf 14698586323) (lf 16175145129)) (node (node (lf 4093878299) (lf 128653061865496) (lf 4093878299) (lf 4093878299)) (lf 8523341855) (lf 136904298930329) (lf 9372026984762366017742)) (node (node (lf 11476967587) (lf 131955757547606) (lf 11476967587) (lf 11476967587)) (lf 113812943986883) (lf 139103053717709) (lf 1720444884832075838)) (node (lf 1053944578930204834) (lf 630853) (lf 141302345490641) (lf 3227927))))) (node (node (node (node (node (lf 548899) (lf 3490073) (lf 548899) (lf 548899)) (lf 4094042157) (lf 14027432133) (lf 141302345441441)) (node (node (lf 118207768879251) (lf 3342687) (lf 118207768879251) (lf 118207768879251)) (lf 12819161239) (lf 14430134419) (lf 136905372803241)) (node (node (lf 4093878293) (lf 1376296) (lf 4093878293) (lf 4093878293)) (lf 12819325087) (lf 9150562459341049888920) (lf 9372022478413690945710)) (node (node (lf 801734203301724323) (lf 126458467762266) (lf 801734203301724323) (lf 801734203301724323)) (lf 127008023060679) (lf 9298167940976811278492) (lf 141304358887647))) (node (node (node (lf 1417373) (lf 3440943) (lf 1417373) (lf 1417373)) (lf 4228243499) (lf 14027448519) (lf 1605796)) (node (node (lf 10330428900450345582600) (lf 3285391) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1531963) (lf 8117540287063797563540) (lf 7584178253)) (node (node (lf 4228128799) (lf 1753174) (lf 4228128799) (lf 4228128799)) (lf 1441185969377509408) (lf 121510733373595) (lf 1007667)) (node (node (lf 15503532199) (lf 139653412798566) (lf 15503532199) (lf 15503532199)) (lf 12101532530700077006856) (lf 69825364451407) (lf 141304224751841))) (node (node (node (lf 5570224147) (lf 3178821) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 62128917192777) (lf 130857454854310)) (node (node (lf 7969714099905612644488) (lf 3449251) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911276699) (lf 122609976631495) (lf 69826572574799)) (node (node (lf 12819095703) (lf 131953878499386) (lf 12819095703) (lf 12819095703)) (lf 1613893) (lf 51133398294605) (lf 136904835801273)) (node (lf 128104447402149) (lf 8560262142083443769480) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 1243008891927830546) (lf 3342673) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 3959840803) (lf 1080987069898653896) (lf 16712016103)) (node (node (lf 120409073885339) (lf 3473791) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021037) (lf 136903762043081) (lf 132507192058063)) (node (node (lf 123705863938201) (lf 123159530176596) (lf 123705863938201) (lf 123705863938201)) (lf 47833655337027) (lf 123709890977949) (lf 8389615709)) (node (lf 129204361732267) (lf 129207314768067) (lf 1585320401457348688) (lf 3162383)))) (node (node (node (node (lf 1597603) (lf 3211553) (lf 1597603) (lf 1597603)) (lf 499757) (lf 1695823) (lf 9445746397716005126304)) (node (node (lf 10671546515) (lf 3473761) (lf 10671546515) (lf 10671546515)) (lf 104465954029718) (lf 1744981) (lf 1925227)) (node (node (lf 10537361557) (lf 117659019165736) (lf 10537361557) (lf 10537361557)) (lf 17114325167) (lf 52233044189259) (lf 141303419363561)) (node (node (lf 11611218085) (lf 138553095848026) (lf 11611218085) (lf 11611218085)) (lf 127008023109831) (lf 53332690034775) (lf 140754603065566))) (node (node (node (lf 385055) (lf 3277117) (lf 385055) (lf 385055)) (lf 91277957943850287122169894) (lf 14966972619) (lf 61029942616135)) (node (node (lf 119307280507029) (lf 3441009) (lf 119307280507029) (lf 119307280507029)) (lf 34638576115739) (lf 990910679573102740) (lf 8389533773)) (node (node (lf 6375596059) (lf 1917034) (lf 6375596059) (lf 6375596059)) (lf 5033730115) (lf 120410684874907) (lf 1666398938913718322)) (node (node (lf 15503581351) (lf 139653681234026) (lf 15503581351) (lf 15503581351)) (lf 110514274869385) (lf 105784551419033653416149022) (lf 1157564759124410592))) (node (node (node (lf 12013707411) (lf 3162439) (lf 12013707411) (lf 12013707411)) (lf 7583703085) (lf 114912858317001) (lf 1908841)) (node (node (lf 7969822190145161560200) (lf 3187075) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844155546) (lf 999917878962176198) (lf 61030076833839)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 1459208065542299714) (lf 68725718605853) (lf 136904768684216)) (node (lf 128105521160357) (lf 58829979639883) (lf 140202699579599) (lf 3514795))) (node (node (node (lf 117108525670547) (lf 3473749) (lf 117108525670547) (lf 117108525670547)) (lf 1466531) (lf 5704933443) (lf 132506789404873)) (node (node (lf 120409073868947) (lf 102264782405656) (lf 120409073868947) (lf 120409073868947)) (lf 138551150198940) (lf 136904298930389) (lf 140203773485287)) (node (node (lf 1335331) (lf 136353669906516) (lf 1335331) (lf 1335331)) (lf 56630687899719) (lf 139103053766861) (lf 17181941980)) (node (lf 102816082649251) (lf 1679437) (lf 1585320401323032608) (lf 3293455)))) (node (node (node (node (lf 145138219417609) (lf 3309863) (lf 145138219417609) (lf 145138219417609)) (lf 11879686309) (lf 7449747535) (lf 6913024067)) (node (node (lf 1253401) (lf 3408231) (lf 1253401) (lf 1253401)) (lf 8120639529) (lf 12544200348022960848916) (lf 109412288176132714901618730)) (node (node (lf 12684894365) (lf 128654135607336) (lf 12684894365) (lf 12684894365)) (lf 4228358177) (lf 104576584825608357357961242) (lf 132506789224625)) (node (node (lf 56628003282983) (lf 131956428636256) (lf 56628003282983) (lf 56628003282983)) (lf 1035945575865450695) (lf 53332690001999) (lf 140203706269886))) (node (node (node (lf 1695919) (lf 3375425) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 16040845519) (lf 13208337187768711561254)) (node (node (lf 119307280507017) (lf 3359091) (lf 119307280507017) (lf 119307280507017)) (lf 94905178115550791936065562) (lf 1540282755446358038) (lf 1957999)) (node (node (lf 86441664369572614550798358) (lf 2080894) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 97322144410151951708749891) (lf 999920078253801626) (lf 25233924200)) (node (node (lf 57727649128457) (lf 138555109113976) (lf 57727649128457) (lf 57727649128457)) (lf 128107132035269) (lf 140202833862875) (lf 3162371))) (node (node (node (lf 14161207443) (lf 3424585) (lf 14161207443) (lf 14161207443)) (lf 132503030849709) (lf 132505178595529) (lf 66527500755017)) (node (node (lf 50031738707987) (lf 3416479) (lf 50031738707987) (lf 50031738707987)) (lf 4094124077) (lf 999917328870719638) (lf 69826438291503)) (node (node (lf 2214830105) (lf 126457259802696) (lf 2214830105) (lf 2214830105)) (lf 13758931139) (lf 68725987057741) (lf 8389615675)) (node (lf 8560118009301034123400) (lf 120410416455883) (lf 9371954918371161194654) (lf 3211529))) (node (node (node (lf 116558702747794) (lf 3473751) (lf 116558702747794) (lf 116558702747794)) (lf 12819308723) (lf 5839151123) (lf 128108608430249)) (node (node (lf 981886983952621714) (lf 119856968712216) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341791) (lf 136903762026649) (lf 140203773485231)) (node (node (lf 6644097059) (lf 123159664394326) (lf 6644097059) (lf 6644097059)) (lf 12027664488512367419458) (lf 123709890928797) (lf 2089087)) (node (lf 837765199746654370) (lf 6241787981) (lf 123710025179345) (lf 3277077)))) (node (node (node (node (lf 13423018121) (lf 3522857) (lf 13423018121) (lf 13423018121)) (lf 1433647) (lf 6375989319) (lf 1900740)) (node (node (lf 10330320810210796666888) (lf 3539303) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711622825) (lf 121510599237829) (lf 130857655943338)) (node (node (lf 14832607389) (lf 139649252048936) (lf 14832607389) (lf 14832607389)) (lf 4094042145) (lf 122610379350219) (lf 1153054011731607728)) (node (node (lf 11342766243) (lf 128658296356966) (lf 11342766243) (lf 11342766243)) (lf 57729796874309) (lf 69825498701855) (lf 141304358969585))) (node (node (node (lf 1812111379) (lf 3506497) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 62127843434569) (lf 131407277777063)) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (lf 103916399648939) (lf 119311441748167) (lf 62129856929839)) (node (node (lf 14966595743) (lf 119859250413626) (lf 14966595743) (lf 14966595743)) (lf 13624729795) (lf 53332555817045) (lf 206716307046456)) (node (lf 89464347826477860678565896) (lf 8560262142083443769540) (lf 123710025162911) (lf 3227907))) (node (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (lf 131953275027628) (lf 1008921229322191048) (lf 66528037642281)) (node (node (lf 102815008792731) (lf 3359103) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860061) (lf 119311441764505) (lf 140203907735787)) (node (node (lf 10625756950164884652056) (lf 138551887888456) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 14295834821) (lf 105180088500219139439820828) (lf 8255266907)) (node (lf 10994520702001000833058) (lf 129207314784459) (lf 53332690051153) (lf 3244301))) (node (node (node (lf 47830836387863) (lf 3277149) (lf 47830836387863) (lf 47830836387863)) (lf 12416508055) (lf 14295916739) (lf 16712016073)) (node (node (lf 6241361947) (lf 131951596797976) (lf 6241361947) (lf 6241361947)) (lf 69823216705583) (lf 136903761928345) (lf 9372026984762366017710)) (node (node (lf 12013838499) (lf 136353804124246) (lf 12013838499) (lf 12013838499)) (lf 118210990497987) (lf 139103053717661) (lf 1720444884831944766)) (node (lf 1053944579064422562) (lf 761933) (lf 141302345490593) (lf 3277079))))) (node (node (node (node (node (lf 141841429446674) (lf 3162395) (lf 141841429446674) (lf 141841429446674)) (lf 401453) (lf 14832771277) (lf 9445746397716005191888)) (node (node (lf 10671562903) (lf 3375457) (lf 10671562903) (lf 10671562903)) (lf 104465954128038) (lf 14698569923) (lf 132506789159081)) (node (node (lf 6241361941) (lf 102265856147496) (lf 6241361941) (lf 6241361941)) (lf 17114325179) (lf 9150593986187843141784) (lf 1974385)) (node (node (lf 1351717) (lf 128657491050586) (lf 1351717) (lf 1351717)) (lf 118211393151171) (lf 9298154428528259072156) (lf 141304358887615))) (node (node (node (lf 1679517) (lf 3211569) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 14966989007) (lf 15570862244)) (node (node (lf 88520954929301) (lf 3309935) (lf 88520954929301) (lf 88520954929301)) (lf 34638710399027) (lf 990910679573217428) (lf 7584178221)) (node (node (lf 6375612447) (lf 1785946) (lf 6375612447) (lf 6375612447)) (lf 1441184869865881632) (lf 122610245066955) (lf 811091)) (node (node (lf 11745419427) (lf 131957099724906) (lf 11745419427) (lf 11745419427)) (lf 114912455614661) (lf 69825364451359) (lf 141304224686305))) (node (node (node (lf 3422773267) (lf 3195205) (lf 3422773267) (lf 3422773267)) (lf 3288719401) (lf 12396644407632502292552) (lf 127558852591782)) (node (node (lf 7969822190145161576596) (lf 3473785) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015911211163) (lf 122609976631447) (lf 69826572574767)) (node (node (lf 14966579351) (lf 136351925076026) (lf 14966579351) (lf 14966579351)) (lf 46734143692867) (lf 68725718605909) (lf 140754200363224)) (node (lf 128105521160359) (lf 8560262142083443753096) (lf 122610245099679) (lf 3416479))) (node (node (node (lf 1243039678521843730) (lf 3375445) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 3959840787) (lf 1728595) (lf 15638257865)) (node (node (lf 102815008776339) (lf 3506559) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021021) (lf 119311441666201) (lf 132507192058031)) (node (node (lf 88521290514584) (lf 126458065109076) (lf 88521290514584) (lf 88521290514584)) (lf 56629748359235) (lf 121510733455565) (lf 8389369917)) (node (lf 102815948431523) (lf 981897982156300482) (lf 1585320401457348640) (lf 3211535)))) (node (node (node (node (lf 13020446866) (lf 3277089) (lf 13020446866) (lf 13020446866)) (lf 11879686315) (lf 5436465227) (lf 9445746397715736690848)) (node (node (lf 14429642899) (lf 3490145) (lf 14429642899) (lf 14429642899)) (lf 104465551376534) (lf 1531274456545771588) (lf 7449960523)) (node (node (lf 12684861595) (lf 119858042454056) (lf 12684861595) (lf 12684861595)) (lf 17114325151) (lf 52233044189211) (lf 141303419363537)) (node (node (lf 94569275629730) (lf 139652607492186) (lf 94569275629730) (lf 94569275629730)) (lf 963883583378350274) (lf 53332690034767) (lf 140754603065534))) (node (node (node (lf 148439304618014) (lf 3277119) (lf 148439304618014) (lf 148439304618014)) (lf 11879702699) (lf 16040714443) (lf 61029808136231)) (node (node (lf 101715631349911) (lf 3457393) (lf 101715631349911) (lf 101715631349911)) (lf 94905178124558541550665770) (lf 1761367) (lf 8389533741)) (node (node (lf 4228112407) (lf 1966192) (lf 4228112407) (lf 4228112407)) (lf 6644342851) (lf 999920078253867210) (lf 1728691)) (node (node (lf 1035923583082487970) (lf 136355548954736) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 128107668906183) (lf 105785658228184424664121374) (lf 1157564759124345056))) (node (node (node (lf 14161191059) (lf 3342663) (lf 14161191059) (lf 14161191059)) (lf 7583703081) (lf 123709085573325) (lf 66528037642343)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (lf 846779546229620890) (lf 999917878962176150) (lf 69826438324303)) (node (node (lf 2214846489) (lf 117661166649416) (lf 2214846489) (lf 2214846489)) (lf 1459212463857246274) (lf 53332555767885) (lf 8523849851)) (node (lf 128105521225897) (lf 58829979607107) (lf 140202699579551) (lf 3547567))) (node (node (node (lf 117108525703317) (lf 3359063) (lf 117108525703317) (lf 117108525703317)) (lf 1466515) (lf 5704933395) (lf 132506789404841)) (node (node (lf 837756402579759250) (lf 109961363914776) (lf 837756402579759250) (lf 837756402579759250)) (lf 138551150084252) (lf 123709622493337) (lf 131407411994831)) (node (node (lf 2617548835) (lf 138552693194836) (lf 2617548835) (lf 2617548835)) (lf 56630151012419) (lf 139103053766813) (lf 17181941948)) (node (lf 129204361715875) (lf 5167996997) (lf 123710025212121) (lf 3326223)))) (node (node (node (node (lf 145140366901257) (lf 3424553) (lf 145140366901257) (lf 145140366901257)) (lf 12685025453) (lf 5302214727) (lf 6913024035)) (node (node (lf 18143619768341) (lf 3424615) (lf 18143619768341) (lf 18143619768341)) (lf 8120639513) (lf 1531274456545656852) (lf 131407411765419)) (node (node (lf 14832378013) (lf 131952670539816) (lf 14832378013) (lf 14832378013)) (lf 4228325409) (lf 104576584816600607743361050) (lf 1153054011731804368)) (node (node (lf 1324083581899038754) (lf 136354475212896) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1035945575865442498) (lf 69825498701911) (lf 141304359002361))) (node (node (node (lf 13825851550) (lf 3408193) (lf 13825851550) (lf 13825851550)) (lf 11745452199) (lf 8781650092566125297862) (lf 13208364209916567142438)) (node (node (lf 119309428007063) (lf 3391859) (lf 119309428007063) (lf 119309428007063)) (lf 94905178124557991190806554) (lf 1540278906820018198) (lf 62129856929895)) (node (node (lf 10805829787) (lf 109963645616186) (lf 10805829787) (lf 10805829787)) (lf 13356277955) (lf 990912328639266970) (lf 206716307046456)) (node (node (lf 89464347826477860678582308) (lf 139654620758136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 128107668906181) (lf 123710025195679) (lf 3187075))) (node (node (node (lf 12013756563) (lf 3457353) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 132506252353743) (lf 66527500754985)) (node (node (lf 10404224882845128286226) (lf 3441021) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094124061) (lf 123709622509781) (lf 110620845065368920025317422)) (node (node (lf 53328528777241) (lf 128656283091016) (lf 53328528777241) (lf 53328528777241)) (lf 14295802051) (lf 68725987057693) (lf 8523833451)) (node (lf 1400875) (lf 129206509478091) (lf 9371954918371161129118) (lf 3227913))) (node (node (node (lf 116558702772373) (lf 3490135) (lf 116558702772373) (lf 116558702772373)) (lf 12416606359) (lf 6107586627) (lf 16712081641)) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (lf 8523341883) (lf 136904298930377) (lf 140203773452495)) (node (node (lf 6644129827) (lf 126458199326806) (lf 6644129827) (lf 6644129827)) (lf 12027736546106405347394) (lf 139103322218701) (lf 69826438225983)) (node (lf 1053937981860438178) (lf 663629) (lf 141302345490649) (lf 3326229)))) (node (node (node (node (lf 13423149193) (lf 3162411) (lf 13423149193) (lf 13423149193)) (lf 3288719399) (lf 7449731143) (lf 1900708)) (node (node (lf 10330428900450345598996) (lf 3391851) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16711622809) (lf 119311307415701) (lf 15772237994)) (node (node (lf 8117414157133615939732) (lf 1523770) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1441185969646010416) (lf 122610379350171) (lf 1153054011328954544)) (node (node (lf 127004935774371) (lf 131956831289446) (lf 127004935774371) (lf 127004935774371)) (lf 12101532530700077023300) (lf 52232909938767) (lf 141304358969569))) (node (node (node (lf 3422724115) (lf 3522881) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 62128917192783) (lf 128108608413863)) (node (node (lf 119307280490633) (lf 3375481) (lf 119307280490633) (lf 119307280490633)) (lf 103916399648923) (lf 119311441748119) (lf 69826572574823)) (node (node (lf 10671579287) (lf 123157785346106) (lf 10671579287) (lf 10671579287)) (lf 14161600707) (lf 53332555817037) (lf 141303956185305)) (node (lf 97318121824421) (lf 7969930299079227113608) (lf 140202833862863) (lf 3252619))) (node (node (node (lf 46730922074131) (lf 3342667) (lf 46730922074131) (lf 46730922074131)) (lf 131953275027624) (lf 1080978823360118984) (lf 62129453998121)) (node (node (lf 120407194837147) (lf 3383707) (lf 120407194837147) (lf 120407194837147)) (lf 8389107757) (lf 123709622509769) (lf 132507192090831)) (node (node (lf 88521357631641) (lf 139651399532616) (lf 88521357631641) (lf 88521357631641)) (lf 14295867589) (lf 123709890978005) (lf 8255266875)) (node (lf 10994736874783114616866) (lf 120410416439491) (lf 53332690051105) (lf 3260685))) (node (node (node (lf 1252017190694215698) (lf 3162463) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12819259559) (lf 14295916691) (lf 16712016041)) (node (node (lf 2214830101) (lf 136349643374616) (lf 2214830101) (lf 2214830101)) (lf 69823216705567) (lf 9150593986187843240136) (lf 8855513644349823500462)) (node (node (lf 11476983971) (lf 138552827412566) (lf 11476983971) (lf 11476983971)) (lf 127007083520195) (lf 9298167940976811344076) (lf 14093884496544365527102)) (node (lf 1417261) (lf 14027432139) (lf 123709890961617) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p2314744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24006848a973f19a430e47e98fd200ba52eca5d0e692e7653c87349737198c30e47c98cb61f245ae4b99805e1fac45287fd00fd2e5e3328748972b11140ad85ec97272a942f34b9182b6179c3e4c7c90e792e3e1408730911f22444474b8d88f2276a59bc00b01da2cda5c5c6dd0f292e2630e863b06852e1e2338730959b1c8c25a4873888a2b344394b858cca187a5c1c47d0e612a263aa8a8897030c1c3c74b7f959e221a5bec8df11552dee56c876896f31afc3278b7795e21de25bac5e70ed22dce469888896e30a7c0654b6f84da1cc25b6c6b716d7184c3184315862a179a5b4c70d0d312d9e35a877896871d5c5a14b6584d61cc25b1c65b16ba1f2439a4b61870a19c427283c496bf13943a64b5d888a17925adc8e3112f231444b47c78f8e12425acc08b01952d5e14b873896ab0a5c0ad87390bce1f263e488c296a70b4c3b44a0d941a2cf25a8c24f03751f4643787d1110e179a5a7c15b0bcd2d3656788be8f9b1f3443b4b4b818a09ec0664b4988d2123a5a3c445168b16342f24b438d721de25a0c36307812cfe1698772967b11a42484b3b8356192a59cc1ab0c8d2cde1f48538966b0bdc5394b338f321dba598c7990ed920fe47483210f9f1f3c41f4b2f8d9218c2596c5970ef12cae1b686349653193439a4b278d9218ca592c53b068a12aa591c7970ed92c862b4876c8f73233c3dc4b1f82b2279e4f3802e963b2b041cf4813805e1fa43dfc7bf1026065a1e8c69507e20f4258dc89316331f4458bc8bf0e692c560ad85ea962706443194b11834a0a3a3ecc7d900451ede53c87388f6b1edc3da4a8186da12c2453c4811501216e01786d70fda220c45343cb879e0f2c4f0477f85ee1dfa176c8cd10b50bae176802505d52c3e23d8532961b06940ea4b0b880a1872584c48108f2161a583c6e703521912582ca3507cd2ba61c68ae8960710241b04b0189060e2c32184d50dce1b9457fc091006d2bf624085390a5e1354028856f01dd27e62b789f895f70e0c3214af98dc61c5a57bc71f046a1c5a57ac1890c3d2bce0ce828a95e3238c577ca990e69215e458885695db231c39a4aeb8b720e042694ae98dca190a573c1ab051517f62fe80ca95cb16342f34ae386ae1872570c35d09592b7e53388c08f9b1cdc3e688c895bb08640154adb853e1d2a56cca5f11a12b5e274874c91bb1f4446e8aae95ab165c5578ad3948a12c2568c8c510e5283650684b0959f237c4374acd8f921792565c24f037920be3f588a5105d2b26309864f158f0db431848858ad21dca20ac413082921fe466887e8fdf22143e2c02f0f8a1fba562c4450bd52b0e23d87309583224c46f885095431204550486990d223544444abf866e0e4255ec6d30ef12aee1ae84a2957303b4168481d8f9e207240bc8c5102d27464e8886a956f19fc3a44ab589e22ace33e874c956306943224a1584d62852557c5970ef92ab62e68aab8dee1e32554c3850c852a9e3bc8aa594be221a551c23d006d1f263e4888a9407280c46e4415882a1de2550c5b1099d2016448880494c7271c35f8a62953f2a5c39b4a9d8d061d1a54dc38509a518e6364863895331f244614807919a201a54bc8c3118a20e254ac77d08421dea404c8cf101120ee258841f0ef1206636287788f97206418f87cb10752a4e384831e9523184c547c8c7113218ca546c35f00552a2e234849295130b643b44a878f962062542c57315071e6c3b64a818b860f8c29c4a7f8dc61e3a53ec38b09a91cee39d8a7b8ed229e646088d391aa234a53bc4db0e9929d626d874a94e716443be4a3d88f2135c2dd84ce837328f40dc4a718b8e1352537c47b0abe14ca51dc4e114751f1e3e3886894db1f4446e877a8f8f1f1c535c8c10e7129a64298a6791aa21a2532c35d0c4d298e3bd8a61917e297e46f88dc94bb18c452dca39117d29662e284d494af15043b44a5586d618c2529c8571162231a528c8dd0fa222fc39c4a4f917a204a51eca3d1031206e42c881a949b19943a348598f9a2162525c4f10e8d29262b9876c948f0dcc25884210c61291643988c511c5290e1c286469483184c396459f88e2167c1b984b0947f0d8c3234a3d8f96231c39d4a3b8f521d1a51cc8df112528de08e858508061a7a51ac4030ed928ce23c84db099d28c62198a2a945f1be42198036945b07cc3504a2b848200da514c79d0f19289e4fe8a2583da0b42511c6b7132128860bd8624943f078c1664a1d8616286e184803694330b3c2918730942f1ba43cc878c913322c444c4a15860e0b2a509c30b0b9e1e52508c11d0595283e0768532941b280c4374a0b860e1e52504c5cb140f172401b4a058f8e21a42484a038fa2219a500c7d110de12c24ffc63303220a3a4fec48913f7121c00749f98ada00aa4fbc2e705ca00aa4fac27113e709cc00749f184d60b224f7c42f0d3d27b63cb879093d70f7401549e98dea1bcc01b49e78fce1eee01187bb0fb5279635b86328f6b1ed400349e387ca1a7a4f0c00700461ed446687d893bf0b943b949dd87c6172429749db870a13324ecc37b13af0f7c1a149d5800e00bc3dc88cf0fcd274e3f3802e93a31f2446b49cf86721a624e6c29b0195272e0cf86469393022c26849c78c9e1cda4e2c1a50c8d270e0c3862493830d7430e49bf8c9e1cd24dec92b0c9e24ba4ddc10d0055) (ReplayFast.packedGroup 6 0x18742048ce7823a1602672c749053e1402671c1790c3d2ea633b867d124624a44938cdb125e2484234853d17513376522877891bb237466e893299c31f3c4744cdd994233744cd8981131e11c466f861f0eda1dbc10c8c1099bf19dc332867d136626944af836d09622b3c4438caf16b933766508cb3120a24a4493892508e20bdc55788e311ce23a4568888f0f9e12c425a8cdb0e8e1d2427a84f1052223ac490815b00fa0da42f383250642150c29f8205048e279a66dc6650cfa24ac1b6892099b3184c5e64cd78cca19f44aa4cd58cee1d1a669c6130d9220ac470877899a310cc1c74ccf86ba19f430e4ccd8cca190a46eccb3126a24a44988925194a2372665c64d179e1ae4364892f0cc624aa664c6670c39331e23e835706853316212845c849309243854cc385fe0bf44f348dd8e720bdc46e88be812f025c2f34cc189ea2b6a65fc0790511035606a89e0997b0bdc3be4cbb8ce21d1a65cc34d000e212a65bc4fd15b532a665480d6996b0a7c3a44cb38eb61d844c74cb184da06ba657c53b0ed932b6493858d124932ae4b289630b1a2582654c80913a5329e23884b4994b0a544824ca38eb61d6449e4ca19942328c4c185a112e9328e2c8859712e532864cd89810b1a263a64fc9970a82262a64ec5cd1937173c01b4c99884e10c41e24c9785b20c7a64ac443087e279a649c299002606f2648c23b047e0612647c1a90c9532360f9869a991710b434c4c898cda190a643c7550ea2250a642c431085a0d0a231c42708c5320e3a98751130d2c9e3098b269903050c0774c7f888a004c1d14c7d8ba210d42eb8031028e1c0c31d84d098f710d438185d5806217622e8c5d50066174263cc7550e9e252a602c1470125288e1ac83be91bf288c4c948d5801a060c1f386a0919f12a408d84a2919b023c14448c58ea61d5449e48bd8e62129c251804d06ae22ee136800e91731a6c45ac625106705ec41948a58cba1cda448c29f11d5220e28e869890f719c43a6487984da21de137800e90bb11ec1ab83e50685210e0ad8293064d20ce108818e804720cc01140079066001a3fbc8330fed00be441802e8fbf22943ef47c3914a1f0a3e0c8a50f811ef645e87bc8ff722f43fd47f3917a1fca3ebc8bd0fad2106467885c9043233c410481f919a207a396c8c50e590cd6462833490572354602482991aa21ea412c8d510551fae46f87ea9017237c43c4135908204d23f6c89110ed1cb645c872c8fd722d439647e391761cb219ac843066909a64148268845b20941164135901604d2017c7ed005d1f7e3f5802e80471f8c01147dd8fba008a3e1c7df0045001e3e180068f831f0400347bd8f7a001a59bc489166d1dfe3ad877e95931adc56446398c2618e260cc26d183130e61508c3898ef1d3c3bd4b5f8cfa2d7a5f8c40117e131d61358c1a98e704742c48c7180520bba520c38d0c9522de46a88b7148131be1f1869898db1c64214871e98d70f8c377869898d300641e24c6787c610da632cb7d12d5318e54c873898c300640664a3f832228fa62fca511659317645f8a5f1685227e0c6861e8fcf235444f47db805e1f9c46787db0d561aa40114c5b8d323166200861c98af050c1654c5588e22582629c1eb05911f963f2802e959b0db45664c5188121892627c5bb0f212dae1b68b6a989b0e8c1d2832b069d312e2ce877c8fc3008c44187e09893168423884b0988f046c3044c458a82258a42ac8c510aa0e8a621c6a312dd20be417802e8f731ee40034c4186c61de42c584d4909322f44244c3f830e189a61ec863108f233c4234c3b8096043403a4181830205fc1644c39803213f40654c3780320f1a61ac86f0e6918860c4862098671b243bc4bcf8b222f3a618c1f3059130be1a9861c985b17143ca4c2b89021cc2614c14d0bd52b36566863096fb1a8c4b4489396fa224a613c67f0e9930963448b5e98471a243a64c2188e2258a566c727096d230e1a983c090df22fc46f886f118623144718acd0ef1307e1ad861c983b08dc34d484d919a213260dc1a5050d30660d5828e969b19541b68735169a12e25edc8d71116155c5ed8768982f16ac3be47258e4a1ca45ec877a982b0e3c21284330e35304e1828a30982315f42bd802a981f15dc2bc802a981b14f42c88b549817009c01482e8981305241884c0785b2250a602c8b70e59300e37583090f1d30062728a9c97ff19dc3134bfd842e0ba25fdc2330e312fe6119871c97ef11e426d84a697eb051426a4bf38a6614d41a083e88fcb23343f24bf186720fa25f7c7b30f192c6658c886e97db0e7c534848e97d71e5c3c64be98f3a1d1a596c74f16592f9e0f9869e97cb1b6c38d486b918a21aa5f1c3e50d312f8613d874a900323144004bd997b223925efc6770e992f764628854971b13645c64bdb8202179a5ecc8990c612f5e3ab877a97ab09bc0774bd38dda1e325e8c7990dc61e325e7c75916ed2f361b68bcb896218c444c8874979329843bc4bbf977e1df25e3cb5b0ef12f1654c873c97872a2453c8736978319943224bbf94c21cda5dec17d0c492eee1e486989773093c3854bb7849e2ed647288b18e1622be45888ae97670db4222839e97631cd45d7cadf091d2eb633389c097570db45d4cb5d16fe12c25d3c67913812e9623c84cc97470bdc3bd4ba18d7e0db456987788917)) (q (ReplayFast.packedGroup 6 0x17ac1fa85e685b706b432542ad834e0a1a124c10d009601c2114c01307460de41d242038cce2aa209ac1d70d35027e2408cf880cf0a941568c79126a24a403389270a82353459a4067855a0a9463c89350666248c494890508f608a440188e311c22394474880117ba2b444578c450aaa155c04f8066813b0b6c10182ae80cf1f3c4918cc111d6352c3a4874b0c9a136c27889251242004c6a98c930f761f743f98d550492274c03e8151026a027469580668493193433b892f088a1b1c1244d5585fe0bf44e94c938d5e324a6a9c43b06d20e8a649c677125d200e15682a518f224d41998923045211ec4948c93197a027e29d858b0b2e177c2ee892509b628cc67e8bf7174a1d2c25180790c9a01741b1829101560d141d588eb1242027c401839e99270ccc4918929192623ac54488db0f9e32f42cb892509b61d2c6a5c2911a830bdc6a44c93866633044914229855a0a9463c89350666248c11488e3153224c44828d4f0e6908a649882ad054a31e449a8333124624a46a58cbd120a0a6439c88c7150e2304412850b0b1616742cd8597124a350429d85550aae324c3bd822913a620243dd82db0406354615782b304ce0362114c2990daa08a44958661171a2482649c47b05fa274c3dd82070416353c649892109b222f26a0c90505323502114c2230daa08a449581bb171a004c4904d4b91d60ccc49189291a9632f26a7c64d0cc227044904d4b8b16165c6a1ccfb12490cce49485511a86249c2c8846b166a238c47088e711a620a444787690a2a144c10683f105ba0aac011872d10be0ccc34883d3081e17926a1c9051a860a4c6a5892911d624c42a882f71a5e353662288e09a5f2abc3be8d2f1249352e6528d429a8b0ffc22e4d439252350c49882f71a8a234446d8a5f0f9e2abc3be89250b1634b44758d4985b2351e0ad83209a8b24a42a88a889a8724a42a88d418e7234fe4608c4591a62a2243ec551188904a6094804101b115762ae87c310f933ce2aa8cf2808b12e4258804500fd34f601d8475096934ee3f088a10d6134ae23a80410969347e1ab84a28fc722643f1483b8b5220ea41ec5a915a62af234ec59b1a3d0ab6156893512661a7459089228d3b24cc482869d12620bdc41e4d1d925e346e35f892a9a2f24b435c892e99b7018c052483d8eb624a4152876f05a6336c41e877d11d21f3c190831f02b6093c4758d1b125d20f63b78c0b05a6162c2cb89251a2e1db4475853b13f2056c10b8321106a20f452f888f0ef617b435a8d1d125e1114695892099b724a414988eb196a3404492859708d22abc66d8ad29a2f1dbc240876d13f208642b784e91a2e32dc3a384cd0866199455f86248d3b1d6c49982a505ee1a7269cc15b11d534de2738cf88d3b24146528739117e232c52f87cf0ef61ad43b7876d05a6302c4fc831f0426085c127892f0e321c7433c866308ba24ac21186c90d3a24b21a4c7e513a634241a4846d0f8d0d26031805f0fb20d243dc4d358b2e2f3a699c9950d72264a236c46d08de1ee2698c17f03e934be2c58d2d890213a467c4d2b8ede19f43b6861f043227e2694c3610c49349e23489809a47022c6914d258b8600da691c4e7070a1342690c38d006d0d262368349091d347e20a85e49a3b19dc38c4d1b853e346633b87489a2f120427484cf099a022404280ef0a7210ac19e83e91a2b003c0f4869a979f11a425a45538aa62f3a689c0130375344601e80d899bf20844e94cb390661a6a5dbc01307492376331861e8d2710b45f842ad996623745db8935120a24cc6888931055a1cd432686570cc224ac49083851672187c3b78219031d0ab64918929124e14f42358591118222fc4148a5f0a2a144c3be8779055a1ad44158cdf0d2624b2688c9231252249c29e8591166a239c44785e71a221d240ad8890966b24a459a89269a2319f433b892116ba24ba687c6db0c853436332861c93870d144e14d0b866e1352684c5530a9e1eea401c85710052ee62228bb89a0f11b423787b49a0b153c6794d0396ba23f2680c4e915b52efe17b8295177d33fe01188a286f30cac1bc4cfd89b61d1a5dbcbb7125133ee23c84dd19f3022c2674bb7976e24d42c8892699ef06540c989d4976f2edc49a4bcf82b2179a5e4cbc90e6d2ede5db8cb3179d14fe29f8cf299eb329439c4cf388821792678c3450c392c2e585845c99db093c18f419981160a220b7c1bd037605bc0cc4bb791ba2edc4994ccb849e210a5dbc4db0e8e19f433286770c9a32cc5db858b174a0d8c665899b123a26cc4d2895f160a11144d686130d6e18c451c88ab1771332e6768591132a264458286bf1996264a676c989130a1afc58289871997184c318889911ca2e8a582cb0518221db25dbc4db0e8e19f433286770c9a32cc49a8905125224bc4958921197a1afc2228bb69753269c2228956960b1dbc10c82130c4a1a6c34f8357085e2c1246ec8dd12662ea449a4bcf920a24c465e88e315320a5439c4ba997522f3c6744a01940222fa5e7c64d125224c44938ccb179e24b435a8cdf8d321db43b78a3519cd2ea66508ba9133626044b8846919be33a25d4cca119662ea44b0897312ea14f46768ce899df1a442894ced8cee199433e897b12ee253c553c6bf154e2d725d4cca1175233a2675c34d00ca1fdc4254c3f868a30fa674c76d0ede) (ReplayFast.packedGroup 6 0x1df428a82f11be7033c165482d8f8620b26f8c7eb117d37be1928101063d37b63cd878c87eb0fcc1fa8b4881ff37ac190810301fe2cf26f5c109020a2cf26f3c72f1bcd2cfe59f831e857b0af40fa4de98b6a1e426f3c4e3099d37960f8869a9bc71d6c5d14de18292050c1664ddf8b7e285a6eec14d0185376e0ad832110722a645ab4dd985421d2a6ebc60d0e7e18226eac36d16d92eae2348baa9ba72a945ae4d5d878635741e34dd184fe192a6e7c671071d373631a807d19ed372e3758dc9861a1e3a6e3c7eb11a137163098bca9b8710b429b4dc1827a05a24edc4d713b536fe19f8425072d27561b8837313a92b763b7876d0c3e047456e4dbb85a20b2410c8dba9b7b0cdc1cb4dbb821e0bba6dcc2cb04260b426dbc24f0cba1c2a6dac13d02cd36ce18382c89b63173437b87949b5f10746d6c13313a52a3625384a9023a2a326d5c68100320f0a4f2c61313c936a630d840a9b4f19e45324da58b4a2af2054c35d157612b439780bd01520a226d1c4d108622afa6d0c6570e6d367e2198abe9b3b085430f4d9b8f5233526ccc35f1735365e2d287789b2b11ac28a4d93809201c26c8c7a71491363e3d385549b13196c39a4d818d4626a26b4c55b0ab2330a6abc54b0a9a330a6a7c47b0abe129a3f7c7ef0b59350619e842b071d34de44b8ad11a8d34be109869a9a5b21842234c0d8b7a16e401b4bdf8eb60bf4363877a93b711e425345558ac61db21bcc7df13a622042d6846b0f760d2c2a2848e802f13ac2af801680cf137c4ed4001854a24d4482892900020de40338bdf0b1616442ce859b0b2e249c4928555181a2a2446d87cf1a6e34b44754c0d890214ec2a8892309b62fdc51984a3174a01246ab808900de02ac0778d410a6210ac55f455589020bdc3ad8c0d09ca1dec266838512561b2436a892d13a6155446d87cf1a6e34bc475455589022a2443d853b0aaa154429785330f76248c1ee81ff13762fda5efc2f70eb624a4482877d11c223a446987cf151215444918d3711d613d44488bde9a8f0db46a1c6310e4e12c26a0c66b0e9934de1498d40981b23844698a890a82249c2a8892308f614ec6ac406780021d8c3d78066976b1ab43ec487b8aae0b743b442ad84da0ab21bcc0010ec61eb4033401788f62aea000c9350eb624a44828067126600043d1892f05ee093c00b858b0b2216742cd8597124e2494240887b1242197c2228379176a1dea1bcc7a3125e1114482865f124a120412789350d6a1b1c35c86bf0f8a24b442786990e620f941bc88eb09d2133c029800f03061a6a1bcc1b5002620e45ee837890f7093c27284cd070a24ac35f877b11d21f3c0da85e991d622446b04017920a093c17b875b12521df447188e111ca239c4748ad1104a22bc44787cf036a23ac00b829110f60e6432f8445003e1c2c35a86c70d721b14496869b03ae17a40a68153063635a43f482af124a1fec395826700fe12d22f4c5e91b120c8a43dc29112520bdc127875b0efa23a43e781b511d63584490401785ee1d6c3be88e5115e241412780170cbe111438586b50d721afc496892b0d3611064198b84802f0bdc3ad877d11d21f3c482824f064a054c18f82d505ae06d447588e5115e238c40b89211a9e21ec3858443192a1eec3ea801703760654220487b91d6194c220c92b112221ea0dac29302b60c92000c933126a1d6c49489051262350c49180010cc21cd445f88c91196297c44787cf194a0bdc5df8a950ef62abc2c8859d0d6a24944938481036a23ac220892b0d9224b4398869904da09bc36bc3e5001d11062c5808b09aa0e2c15bc8790e6106d617b815b1a8e0c9416b82d5048e274c68487bb088217b2000c931194a24844988929126a1ce445f8a5f000223ac17b875b0efa2abc2c58591124a05de49384811a6d000649889291266350c491873911961f3c4648805117e297c46388991182209453389350eb6241403387b10e0e0bdc606815b1a8e1df454a877b155e0c9416b82d50b3a091c1a489d30f8a1fa4000800504ca202442788a90ff603641ba82b70102076c0bb817101461b5c0da86348327185c0c986329a9f1ad435c86bf125a24ac3338d4d0d35350e4988ca5126224d44828d4f1242198439c88bf14be360447589350eb624a417b8bbf155e162c6a14d8192521ce446587cf0cc2360449a4d8d8a66362e12484aa9b031d6c5df8d470b220b4c44289269a9f24c43ad89291b0215a44938d4f0b222efa6c0c931125229446c04d4785ee351a6c4c53b167d36063ad835d1b02249417b8aae9b0f077c1574d858fae1f726c1c2f305ea27526b8cd71073d314662886250c3e1c3433c89cf06c10d961b28d729b0311e426c84a29aff13742534d7d844206ea6bdc47b0ad2129a6bcc61f0c4a19f41b04d7788f211ec6504bd98da60dac5ec8abc9aeb0d742544d7388e612c26b8cacf10a135be06480cb022605a26b6c3631ad711a42584d69811613a4065487b89fa21ea5b8c08b09d22dc26b3c4fd0ce2359614f874c9ac70a7c6b0c4fd1565357e27289da9abb10942304d5b8cca1d326acc4f11575355e5fb8249161d1fce3f9852e9aab18946a9c8330d3d3536419861e9a97122465ec26f0e612cd62228b3499271f8445086b2988b1d6c65e437987460de45db4b358cbe2eda401c01307411fce0a185368667))) (q (q (ReplayFast.packedGroup 6 0x183c203845e9f1b294471c4f158516191c78a86449f171c1c7c4c9bd0e693e1e2178f85890214e452c852f1f0704447954c578292315a21dc36b08760e8a6b8cd71096d3e062b8857500553dfe7bf89b90ea6263a7bfc74f0eb226320fac69f0d3208ec0fa4f7d8de63dee18780369ef31b7434c4f77847207d27bacc1f15b91f0644c88e511361fb435f85970f822a027b9c59717413dc6215833d07cd3dbe00683e103ed3db61ee802b0aca037c2994f6b8ce61912521c67514853da6047828e9ecf06246484f6584e2003a7b1c6f90f293cae09f8f2a9ec3044c0b34f5b82923d6a7afc6630c893d7633386449eb705042994f5983d61a6a7abc38109993d56364892c9ea70b6470c4f518a7a248a7a7c30f1e9b0c3401b4f4b8d4624b26fec5170a2604b46fe4f498b7e3d1e374878c9e8b095438e4f4391ae21ac5a44d45884635127a0c45f0c0d3cfe000891e9e7b083c12d4f3b82a6325279cc4e51db13cde27084cc9e6b06b43224783905623843c14f3384320b2242dcad91889106e52f880b0efa1de4289822b0836216a798c40307d13cbe29c852f022203ba796c0250b113cae02880ee9cfb24bc73e892a930721f44b2854713050ffe21183ff08c13ca60d082869e4f05a40b5811300320322792c11905dd3c8e14e82d102fe06ba790c2390d353c6e1868f1a9e3f173478ec6f30f193c6e37a878e9e33090437f4f178466075278ac1451461233611f80368dfb024426746fb84de23322c1c6fb006a1bf22bfc57f004e160a04ec7550139334e3ab8cd29e2719545e64cd98d6e336258dc655163502a627980a897230a5c5c8487b8eaa21ea788c43519152cbe3098b2e9e1f19446ea4e8d8dce3a326d2c7591b493c36376864a9b6709ac6d94d31846e34c276cc42b1db10af60c182bc9cdb05ec7364f0b933a1a8c4cf4f09878610941e34afb95f600da730c0511cc13c162a8873d1182299c4698f049e0f063c3124f058ed21c8c2474f0386ba12aa780c61513c13bfe2a88efd99e22d2277dc33b08f20d82428c59706da0e7c6a188509df309c43984b1f82a62c7a564c65b15920db458e4ef788f21cc277ac5910a821792779c013052606f2778c59716853bbe1358307050d12e625c8a45155d3bb600480709dd73ad45964ee98b362af2773c4f504130a843a64205841208140db482d867a1a62171c82d05c529662408a589dcb067414348a9801201d2110c321064e088412846d991521b62771c74305113b861fe83f70bd93b7e29e85e69dbb09ac6154edb91c62b445e74ed9867a0e4276bc10306413b562768ed3853a309a768c47b16c93b3e23c8b649d9b11c42d08a809d9715342a587ba9d931df409784b49d8f11a45d84ec585c2156c3b44ec38f9e0c9a760c5590696123a126c24b049932c61448cb105192eee5dd85129d7f199c3214ebd8cce33c275dc4870e613ae603e85ab096920ee5678a5f1075283e2448a0e9d6f197c565c01305262b2a75ac8e31d6721ac74a4eb18d72378a757c3e50a5d3ab633489c49d57093c1934ea986761cc266cc65119b13a9e26387309d4b05442f34ea3840e0c7a750c709167d071e14781c705112c6e58d8ac89a7f34fc39a4e9f81da0b3a74ec4691799388e71183209d3703b429b4e99959e297c70386c50f831c8c3bc42698f8209a274bc2c10ee53a56678848e9d270f146de83c6902b20540cb4e918d0a3a3e14e87489c4b1f3c18f4dcd8516389414448a98f8a22a216ec7690d5a0b743ec447394722b3c6a184b109721b4c393847308ea37326a1ca39159e350a654c76d181e1466172876e82571464289812b01fa32a2746c66f03461912745ccf30bca179c21d810113cd177e2ef8e089d131dec54a81270446274a743c6450c860dfc0d5800e9b8711ec6e18b0e9d0b01546024e838e5e0a1c1458145012536fe1e38dbf078501ce02780729d0304640384e7f924224bc492865106da2f2c73ec6b7125935ce1db8b02849b09344f3432b865635ca73dc77305a60c9a73cc11d02220b3273bc7590b421de273ac4f300e139ce20083e6857b084c15e4e71852e376a737c10f01dd39b610881f49b5b104c6d64e6b896e107425a4e6989ee32ea56fcadf0925399e3788de49ccb1bb43c74e638f321e3a730c13f0125397e09f80f09cbb16845a14e5b8cde2ac272cc7a51caf13dc3a34e5586da394e238858d096139461c884d4905f20bc1804e4f80fa168c5e74e4d81220a3a725c21d035d39262d48abc983b06bc11f8c1c9c7f11c471f4e478d922f5a722c4390781390e3758e4186061e5271fc5a109691f4e3e980149c7b054c4f34e3b85f6279a71cc7590b421df271bc7990f2138d6238858d096938ce2a88b489c6314bc717c4350d3138b637985c90f29049e09281270ef938ae119825c9c531e5438687909c4f022c2718aa09c4b08f40d74e2391a620da710c7510ed1387e143828f01160a8a10fc227043e0c7a70ec34713c1386e3a888b69c33151c3a987689c2f11ac2a384909c2b11143854e1386120b22708c6dd0f65383e0f882d09b0b361400a4e0d883a18c2705c1f106120b422aac7a50aa9382639c8a97952e0c82703c5a906d212c2702c6b917ad380e339874c9c031df454a87ee9bff1b3c3f24dfd807a035a6fdc6810c4d37e62b48df788f612aa6fac5910eb2) (ReplayFast.packedGroup 6 0x16cc5f38ef908ce424c3b9876d1b8201d415c873f0e8203340c28191214233846ab86bf0f02238c44b9097964e3bc631b895706da25e26abd097130133864d2899112ee244c4ce88f91de233846ab50938b1619f433f86650c9a426c84987452142427c4ae90a5937225fc4d5899913461f0478750a1a14625ea84fc7510cfa199413882f10c9a3f6c85090a3213e1df44718ad1096a01e414550a39366267c4d390990d923712850c7510cca19f4178864d0322427484f877d11c6239c568888f096242841b68fd112ad4286332899112ce335c2a88b5ca13f266c4af8971134a15445d5509d9366267c7e889a6a137426c4ae89b112fe26ac66c89a2a1370bc43a88fdb212e1df447188e915a21f3c258909912560db44a989091aae23ba84cc99f06da256284bc95f136626b466c89a4a12b1d5c7e850938f5e2b6a83cd09513011d463a7875113592e1e138861b170e370c1ae82c71f8206125c3c30704e20bc41a2864d20f2170c218842d0b6610d45f3908716762e1c46f4d819b0226ba83cc30705e20d1432690851dba42341db83ab076a199c84783e31df2119c83c88df91be26c44dc89b512fe26ac4cc873514c23bc246fcfdb2126360439a88c1117e299c52f90950e9e31dc55788dea12b266c7198970a12725ac4d78995212315445d8508f97ce160c21b508d9dba186c1838271001a0d8483d840117ce14d42c182c70c7a061283cd0790c0d422e4be8597132d4226578877ca10f1ec43b65085a10a0f547db50858a6a420e15d8772a10324ac4928931125e24b458d8920a0ff24cc83ecf4b125d41ee30d8271001a0d8420084050a6a10dc16383930c7e061283cc3d520ef19f47db87aaa0eb0b9c01550738b6e04ec3045071876641be2028360a0db00ac1ee8698a0d7051409f82d0a0d3268c2a389849d5f0334613801e82a3121c757413182a2179c09880a2a0cf0654832c6cd0c65418e23d8dc317e214da830c71d0e2e08bc107867b04b5417e13387eaa0bb1bb43ca505b8cd22bd282cc4cd099e0e3404480369b0b05640ad8d849e773cec19240d58cd21912068c0d101a9415e14a8ceca0ab020c1515053861e17043ca5051810e0a8a827cd4b001d41360a1826b05a2315c10981f6a0571a8c4a250298b9e173482681ad205609b4814502b835a0a3c81584cb191d41361378037035a3da2825c037061a3e42824c2850c95411e04584e309a6313c3c6830f1461411640380d69cc71bac7314f5789b23d5a821c1a1051d410625488cf00e140fe0d0828c815b12ac05684a2a07317dc81c503d8cea0dfc4e2503b853640c281cc5f3094540de2df8deca06b1a8c4994f93a03a173c7c95033806e0e1c7fe4f9f8dee3e7a818c30f010e0a32817c38b001d40b604890009f273e4c80e502b9c9a3da48009029a042003a726c30f1c99409e1c690258606408e1828036a0430e2c32545ef8bde1db280fc435029228aa66dc15519b54076047848509a9406e37886ef006d406635189148c83173c048830f006230643208ffd09aa1214007501787ca07d2712ce2511b529060d580370dee290280ac11502cd020601d808085af0b5c64a4ecb8f661e4254fc65d153e355a6a4c2d91a923b2c41b4ff38dd63fca809c01b078909760ea81d3042a0972808c6f30f29403e015835f09454036013811308be18220dcc299002606e2805c9570d462562804cfdb12fd401e212838ea00b096c60a500389de3e042534fdb9fb625e2800c6f71fff1be401b4ffd993a120c26a4605803e0324061860509fd3fee06480c3021605a4302878c9edb16dc7b64ff98dc2095c38d4dff8da237fa7fbc6c90c263c4a7facc030f1e3fce37480369727069414543158b2e1d3c2a88ff30ed22e4c39c88bf1192297c4478315155d2e4e2cb831306362e4c5574ff38aa21d3c2cb88d711a2236454c8a5f111e1ce455783170bcd3fc62a385169fdf1c4c10d4fed88d614f43e349eb93d614ca7f5c47b161e27ae29780e513d53fa6244800e9fcf0a7c14e801a9fcb136c5d24c5385ca314a7f1c68909e20a743a64db58c2236d43034fe18ebe1d7449e4fdf9d0606740074fdd89e21a0c5f44fdb8d4625ea7ecc21303f13f5e1868f629fab058c1878fd3810e052a7e8c6c9178e2c9a765c8d314ad355e12781b499a31914668864697bf1d8446088bf11a6297c5ef8ecb1aae1b146cb4d5785fe1abc3b08d570fca0b72765c8bf14be2f7c46088d30d5e1d843be8a950b4e1f944e98ecb05b91c2600d83be855f0c7c125824f0e12065c0ef86330e520aba7e7c2410dee3dea7e6c147029230627e5c2410dd23dea7e4cdcb006d07be0f780369f37184c7cd4fc782fe07e401a8c911f8b192c3228667071d3f0e37c878e9f8306ac0ce868a9f7f1c443054fbd860600da7ddc58b08621de432586c912ed3ee63338afa893718941af849b1f6f27dc3b94fb58f322cc47d9c76f05ca30427d8c2d1027e0a3a7d7c3071dde1e54147829b18093eb63d38ca89f571bdc3ca84310c953ea623c89249d4708347514fa781e200ac0a082e503ce0b227d2c6df0dc200da52bc50b118a295a7d1c4691be21ce27d0c66d0dca3e7e1c1864896b30a6c5ac4f9d8ad6159c0154f9b9be2271a7ccc2d1021e03c27cbc29b03313e562e580369f27173401b4f918f1e23341474f8f8c16)) (q (ReplayFast.packedGroup 6 0xbc47a784370f0e42d43074e71881214ec1a285890236045c1428c8705e22d2c43c873108ce2ec4738893905b225ba899cb6f226305140a0800f04de016a897c3110f5a2fe61208bf8a25b0ce48934e718e6a23044698769133239c4480512b8e6a25b45a4897ca25325bc4bf8ec71369449e29c8111028203ba15cc77305ca0b9c15c802b08021a7a892c353001d448e0a890e5941e003a5dac7e5176908f611e8f2121ca44860a48f11006d447e0a48036a23b003c2448532a147440c1b0802903e92d6e5ad8e46847b08f488b90a2a237283c871852ea23300dc2168e9aa0f341e44dc511784d644564fe8730a2273a6c007510d84d63aea74dc4891d35442e886910aa22326b44af89b3134a2c6c4c0510f917e297c87689349007255c48a899d12f2200c47d4c658ed21544632510d990e22fc52f877d2211442e39a8284a213439c4dc51079a2e24d2882c3ab2151440e200833906c143fe4a086bf128943f64d589a3136a26c439a8a5b13c943d639a8930a18322fc52f877b21cd428e860823d21ea0c4401a89fd17e2428c3b98537021e32f665e80eea14708f44fe90a306ae433e65e800ea147433c2c590f505e2193487e86770cca19fc33e90ff1266319486591010efa249447184692146225c16344bb92f6426425d5101935a257c4d98981134a0db423486130d6e2f2a87fc5b11fb143f6867858b21ea432c178864d126a422449850fba1ba1342401c36d1005433e86090f5062200d45f8823d219d43e64db89a912b625f44d08e4706da2d6c59750f780ae003a87ad0e521e717247a750c180662fc486050f1990e24d4498873721df22fc52f90ed9eaa1dea875caf121893f6683e8fd8a1d300044a550e7935a1a8c4d950e5847a27f439885330a5e015c871c339001d438623d90e10a693d567aa892aa1c3325c25350df8756436286ec08f001d436e2538c9720c5436619b838ea1af014404950d5876a101422e50d385d6086a842ca5f159e1df4391875712ae42144ce42c5858a1cc2868c5c9219f27f429750cd9cde1dca865d0cb0eb61d5c4a150cb92961d7c4d650c79e5642f60878772992f012c85e4c87990e25243af89aa850b36044da40cd80a2024c85e80cc847b0a1411e8c97006e08e4551861b218d430e260838ea17f25744d589a312fe2c6c4d84c9782920504587423d850a003464b861b143a08f401b80eb029214d45f883dd03e60d8434d86670cf21c0a11ec271047a41ce0f681849bb70c2c01b47518ea2376a64bc28521860ed41d583b7068a193430d86670d0219f433c90bf17e23c8401b907302923c8401b8141028a134c29984670e5e3d3c381869b02fe0514178828b0f620a443b6907b2192431447188e915321f3c39e89af1232251c4da824f192d432663c875b129143163be877b19c21afc8464f2184823c8285fd0bf218a052401b8aa30472431e1368184a18b14d406f8037154608e40c2872f0a5d376e6ed89b8a18700341b0861b004e100485fd0bf218305240a08534a17f002401b8aa301de08e429b872f030942f608680ee850b42f414247c18c9a19dc33f87c0a17b11ec5b747c1800224dc4a5893b1282250c49f894506da1f0459750bb925624944948935125e24843e082c69fb300044a44b2b93022694595895e9593111456442c7925624944968f0f12410a16163803500660034326861b050a0f541f1842f084610b46bc8361076e199c340867906220bc47ec8609150642d60a690b5126642ec652891f05b2382285ac94513620b6485a4c4392d2310c4b550bb93521a8c4da4adf95be1cd285ac9af122e0a547044fd997de1dcc1368fd9030a064485a50b98192032c0898074a16b24bc85a90b7a12224c285ac8c7113224ac859c9e5125942c63098632a15f25ac234897aa1571a8c4c950a989021332142c2c7006a00cc1428310a14f237c0009097927611a449c509584da00341b08fc1212914c60068009090214c4077802706c20edc1d584cca12b061401481f8a10b2a044bc42858c360b1c01a8033001a0024178864d0b922b0c29780cf01de1cbc0138025021e042c3b98d7906c20edc1dc83ab076a199c34086790c1210dc35a86f303f206140c8828504f2032c84289b51362266448d8901194a2a7a842cd81212223044128c87118e226449586330e52184c60382b112852b0e2e48534858f09c456182c69bb71d3c3ab89aa970f1e8430342c7970e19dc5c38271001a0024178864d0cf2186c33d866306c2009c0148401080a2f9c85582c70b16170c2d98435210a1dcc3b6807505a60ae40c28191050a09e43028ddb215242b4848909513514246652873c9bb726dc4cd8903194a376a842c035214941ee4db89b912e242444cd42c7970e42ac006867906c210045f386630cf6186c13882f10c9a421476e853520f60b1c35a8185032224d484b89b512ba25fc4d5896f134632941b687570c261c947d15097a14e238c44b8a99212e42b639a89a0a15719e42e486e91dba41ea854c8bf14be1df43ab892ca13f427c4d150a78ea21dea852c25b0f5a1c7284fc9911342259c18a8976970f09c45618b86a137257485289b0a12726e44bf8597133142364c8859712ed33864d9897b0b2e26525c3cb87060e09c4006800905e2193433e861b0cca19fc1b0908d003e009c200858b0b86) (q (ReplayFast.packedGroup 6 0x182412f8697029a058409c8163030a00ac0c881ff04360a24169829101fa26d44d8891b0e6a093c76188ca81fb03f44a38919134225b44d788ff0eaa093c19386ad107220dc435889711a6124c3198ec500be3c0207ec73511961f3c8dd80fd120e3aac4a240fd8e6a232c3e788c71132230441288d30eaa1da41fe8cff01fa344431986370e520dcc15a82b103be089466f4d119d56244a0efc2b5056208940ef40fd81fa15743ec8adf100e344267fc96b0d62041c67f51bb921a3aac4bd51b98e422b1a34bc69703d214d406f802aa36f04ec8c7d103231e1a7a534c44506da38cc534839e963b256c4cb89a112fa26bc222836d163a18da8dac925124646ce71989289f8f172c01880330c362fc4297872f08f612042448795001e1bfc333863d06c206140148fc6a363172c09d8e28a35f00dc07191810055469e37a8036a34739c430d813b234616d48d384890f2a467c8d78535085e00da8d7c0ef004e042c1b083b7076a18228d3d1a30b6a14bc2999103076e0ed4304810b1979468e09d82b7234638b401b86f522e227f28d1c48109121cbc233864d2346162c2e491a7050a003c39a8037117e2b3c8d891af12fd46c62338fdb235f12d403c91ad8e5e46ae0d3828ea34f193433d85c90b16469c00751a992ce2584540894ca34f00dc0d3828f00f224c484888bf159e469625a8924a3471e4471487b2a343264c4f28990a33f1cbc64889fca33b038c007519b92ea15444b05199a206465e8c58036820f2b7c0838bb09be337c439a5195806e323c00751938b6e45f28c8c5511321463e8b68534a31b03bc0f784350a69462e34c823b0d3d46268648bc8a30f066c0c25185a2e2003a8b7c0310e0645ba8c1c0310e05460637a81e50d3545fe074800ea2fb14d4304813701dd45ee01b90d783420a1c147829b21ad45e63ca91730a5d45de2d88ba4a2eb1eac306813702cd45ce2178bf0a2ab16dc8aa517183de1a6a8b7c0df01d2345668a802aa2db04fc074828f02fe003a82ac28f050e4154007406d80da003a8b5c52f22be14da8b4cf2b051d459e4bf89a3150225725dfc913128242345df516592f2264c8a78aaea2c70a1c00781a7006d45868318d7b22bf050c64b515d851a30140298286a2b7024c1444b6794be2d9a8acc5c30b8e1bec01b9157855a003a8aac3b7076a181a8a9c4d7154145463648de2a29f0bdc4a1514d92d23c144c9423d847a1afc35c899c847b267c36489a6827704ec886823c91bf16cc21b423d847a102446f813b0c363b446bc4d259a4a3f928a5c539022216228a4c1eb0d3d237e09d910d11bd451621b8036a28725e42cb899291bf237c768813aa057391c8464c678b921bcc6334d738b8a42a246fc23d027610241a2864d1606199c34086791ae6237c2b2802b2056450679081eb0d361a7c899c3e30e0540ae2b1853b05e23b741428ca50e6e22fc52f91412055237e1a28b6508ce1204244852111be449e5f3800e91bf0bc446f89f922430b94882c7b10edd146628c89f89ae70c1c09d478b8b8a2fe209dc23d0812186c09d8f211ae6449c3c54d73a24243ca3c5c78b027608f420483450c9a35cc899847b0a42146c581869f07561a044fe81e9005615948825133847a1e2c09d8f212286157c8998149110610d469285d8a28708f46b9878b02763c8429d83450c9a2c0c1d586670cf244f48549136a2833b1c492513d8a3a1a6421a87029ae712746b951338f1604ec11e913d09423c848998310a27f2cb449d513d868a19345818d7307561a04882c53b215242da3c5c13b047a1e2c88251279ce235e23c5c51d0f161a62882c23d027643cc8824a7b94f61cd2879c48721e5441609d8f21047a0adc2908f7d0d3143ce00583e5224d2fe65818d73220904ee11e853b068a04ec8a0835306ae43cc5fc86770cca44f433f86772196162c29d82f10b6244ee874877d2217239c447892f1ba7000449f8b5d126d2fe6879914106ae0d4c09d8149047a0d148a28bf91ba6158c8a14dd38a760bc4326913b029219ec79f85b30be617c489f4bf9a1e6432c8a083530276052411e858b0c3614ec178864d0b8616c401b90d5047208cc88589f904361dac5fc9149136e256c4d789971ba61df28a4c735117e297c3be895f13362d8c4d9510b827616c4879910aa28b45041ab8337047a04ec29d83450c9a451489b51478aca00aa8a2c1490b862a8c01b82410c9543ce879813aa2871764897c0350621442e2c582f10c9a170c86a910b029244ba8a0c23d0276146c15b427584ea1cc289fcbf9006d44e64b7846912fd44b689c8284827708f409d800b090e44b289ec923124a2d244338a39169540ae4b4902b12e144ee87c9139a0fa44d289bc931124a3b1c491512b90d62a64895513592de3b1c4bf502b9c8e259a7ecc67f1fb13c3e4a1902b129104ee09d8e7188f60ada5a5c2c7125d0ee64d5895d12fe268c78789b08277186c11e840905e219345818d731af20ee41d583b50cce1a0433c8b4b0276158c8548e70a16f24c485ac001214f24e484b8bb09ce3432c49a90c511c62a6485b413ba15210241788345214e159401587ab0c1e04ec18882390466434a5a5c4091af239c42b1856f0a760d141878169056e122403a82f11696119c4988bb112d6259448588f1153f0a5c54f4e71881235e473882b70a42) (ReplayFast.packedGroup 6 0x301e043803681fb10242b2802b068a0bac29d855f226a03f464389ff11ae2f166528bc493ff1da460381e98d4624ba07ed18104be086c0f48c1d10f24152053c0fd014e1dcc4ff8e7119fd346e39a88bf14be2b3c8b2902b1a36425a815c5ad1a3624dc4a0893b0b2e2a0268dc2f720563112688c4810b6214ba40ac02f0c2e20525dfccf70c6927fe32686670d0219e44988935125e346c298cca50e6e07e645f8a5f0177378c48f40a781fa3444331867b0cf207e4053813b017614c48708f3e8b5b26448a8893e8a6314c42d88f3e8a630d840139103090214c429a8f2b17aa13541478391006a06ba05dc0fd1a22198c33d867903f2029c1a2864d13fe16b405d81b3a14a26da05dc1b3190e1cd445f8a5f22ca02ec3648bbe8367321c4a589b9134a24744af898113362cac1b6873505b20a5446088c71196234c42b87cf0ed20e7c1d085e303660c9a2d6c64d0cf2198c49a90a5126a176c246867b0cc619e41a2864d0a1616b423d84ef21b5462614380ab051d22063648a5b158d16b664387351182231c45f88cb11a6215c44c8a5f0f9e200c8c48b2f164e1b247238227231e0dac3bc81330fbe0db444085aca31f0bdc49b51899282244c85188f9052a268c16c8a8906423a8c35481550ab9040e0818326a2eb45bc85687351352256c4b6897d0d92184c74e516f918222fc5338a5f0ef245b436489a312ee259c7198990a2db26ac4bc89931c6625a28a6d14d135527fe688867901fa198c33d81f9014e04ec49a8361004e440c643864d214a329439b88c7117e226452f89ff0b162f24878c77d22da453a4ffc64d0a6a3cac5ea90f1229e428c364861313fd45b636490a2a2b310c41c84a538e6a294c5db50e18b62135c8708bf108562e928aac7ab0b6214d430384e322e944fe43c828ea223122447f509580a2003a688c0a720fd07e605380fd0c36193468886790cc619ec0fc803317e24252852c94705ee43e2595c9b7135a269439a8613118e226459541f980662fc4693839114e20d8420281f894e31204538507b929224fc2a889388c0b345483d41f990f200c401481f9004e00cc3828d27214a16dc428853501d204dc0078609030a01d449a85050322181414890f1229e428c5938899118e1cd4875c2f7128d428e17b89409a23029c0198bf101fa04ec688909588f61fca693c1471a4d3c0684589b69d8704fc26a4e31a22226da693c13f0a693456693897090a316dc42885349a2300cc5f880310c3634443409095001e12243f94d1190f200cc5f88031190e186c3268d11212a003c074808d0a6a0a242c585b70b8e0a44142873d221222fc52f9165188a2d0c4a24d118f560d1432683b70756199c8aa8d110b8e42a2688cd110509029e73880a683df418434d40bb9bc6252489f893e814f029c33c813b2206428c34c869f02fe1b7c0f7818322da02ec1474851826e183224fc10b17a907961f18e30814f029c8c4813b1ce231ac88190a323321a7c1368c1922da02ee0a38534814f029c8c482eb01fa186c09d83450c9a1a2c83c847b06be02ec24f88511a2a0794717c3e31c5d07962ec803709ba05ac0f24d15806600c443c813d028e050c381805b023e3452428d07908f62c3c29783e31db245bc4288507053600dc0d0828d00a2003c1368c9122e1214680e85f991761cc205dc47b094e45ac1f18ed901762c3c2c585f909a24564308c2770e6117e62fc895b132e26844db89af12fa111435f88508bf31cd445f8a5f0bf2252462289b88bf331e449a90eb02730bdc48f40bba2de325a053c0fd0f56462409d80a71ce231ac1b090a32332101460c85b702721832053c0fd0f564624175861b02761a2c83c847b06be3b0c780845f014e127c27780bb0bf200dc0f2d18b0a56047c01581e504a6086a05dc7ab161e18340859174814f129c3088f61017601ac053828d1f82003a8c4c0fd068a19341db83b506ba1a0479f87ab0c0e16dc2d885b3124621e44928931194a11a42c58735117e2b3c5e78adf00f2017449a858b23121ad434c91710a4e14ac8c6c05b001d41e6881836121461a6434f918b004e00248c680330e053f1e0878bd49e033b0c2db916f0a653b0e1f185b30a5d344639a88c114ce41e439a88bf14be432468890c5052a0bdc4834d11a1921cf445f8a5f218a0bdc4a4893f12720c5449d4cdf8a6614dc2e48bf090ef1cc48b88876820f041c49240fd81fa0ada15ac991158e254a083c92112522ecc49540fd81fa1dcc09d847b0902122408382b51cde1a5c2c585c919be33fe605836099bf19343408931212222fc567846711fe01e48d248ff806e46b400746978f2a45cc29a42b58c3604ec716815f0d32149c3ca415fa33e00da083c0fd150611ec244872f166204ec2e58fc7001e1e5482e918f09021ad4346847b08ce1dcc169876302760d14326868106b61a5c34f852d126200c48488ca511961f3c15a8087029605340af802b03fe23fc497909111961f3c65281071d56242a47fc9111d56265215ac2a3196201e449489252122232c3e788bf159e231c457892f096a08945d881070bba081e103870a844b23c4665890a820f041c5d8854f192503f630d813b068a193428591a3006204842e591b11f8e1a3482e82b708ce1cbc23d848109121e443ca800f0d6a05b43d985db236e0edc1da868106b6))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec30d8d79004e120433e910309121cbc09d815f0eda1cfc3a087a500ea0eac6938288875705a4757915a82bf02c423d861b1af2101401480270902199433e8393220619dc053813b0c9a3fa40af85830ea2120423383ab2212426c8048f0b0a0a0edc07584ff0a6914164ab89a71ee6264a1dbc4670902426c78591090ea21cbc1db84ff8b161a8c85043b7a11e41cc0c88fd10d4633821d5c72f21be237c8de415f8cee186c397815f0e820bbc0c08eee83372ecc56083b882bf1e443c785c919221bfa058c489001e066c31f8663014e11ec1d583b72206120427f90df20e2186c244813b17ce1a5c0af848108f613fc2d985050f5618340588c188337122400780a70c360eac1db847b20e2440c24084ff03360e4c86f83610052009c397813b179a4554240847b09fe437c282872f05de060483988df0e1a1834058828e833712041c990df09123eb4541819a8757122400783ab0c7e11ec3338361080a009c88186630c36029c09d834517ce1a5c4288751090211ec233864d050a1cd44608a6722da44248048ac30d7225ac5128bb095871cd445f8a5f0ef233842cb86a3133128968c8896a8d2f1cbc34b8a2503023eac839463f8912003c053877308f6199c1b084052206198c30d84890e5e04ec5f38a25210e437c0af85b30a6a0b040c2863f0c7a237a512c72f15860b440c285290c7a1e521d5c61b09120eac5128b1d001e029c23d910306c21014014802709020e4c09d8bcd05de437c39782cb030214a483986070e1a237a5e6c47b2206029c5f3848121012c76244800f090211ec51283ab2206119c05383450c9a2f9c58e8bcd0c0a22043a8909f22ea3c0439a88c1117e299c52f916d0d9224a4596896123322ec25e6c72f23612c7614287351182231c533885722da2ecc7ed8b1d12ce25ac58d894c963b1cd44608a67176238cc8c891651636254a512c47b07560d8420284810726440c30d8489014e28947d68a8321be066e34591270b06237c007872f03352896244800f090211ec053876d09120eac1b0802700ea1014881861b0e5e119c09d864d17ce2894598867b0e1a007c58e858b0a52370416881ed02fe3aac06280791a4e00dc7dd88bf212242b44ad897d136e26a430986c917993eee2c58a5f159e12d44bc89810eae3eea755c2a3050d2c7624083930e5e14d421b90fc944b11ec88180a717ce12043b9872f02760d14326908715860b440c2852903221e5435a8b1d076b1cd4463889916950eae23d80a706b63edc30d80a7027619341d583b50d0219e45128489001e120439783451d56181484f907717ce1d44142914d0e6a162c8b7514d8a6a423c87ec0eb237941de1a284810c0a1cbc1e4852d23860b2c1688c8d05a6075c3a88285047a1cd4460914d0fce184c34a4eab8e5e3b2c293852917ce0b2c56182d0944b1224007867906b61a041da872f0c36029c09d864d1d5641dc2d985b7144941de1da80a720ee181a755c72f0b6a18243ca814d0d6a470c5f3853501ca00ac0f382c9030a0b4c0c890fd1b02329439b88c7119622643e78eab0d4642c44cf4eab934e3aac48a51c38e5e45cc29691c183e60b428dfcc2b0bb122064da89b9134625fc4d5895d0e6a184c44051558b6617dc8aa419b806e066c839469781d6172c34b51b7936a246c4d186c9236d45364d48915052a45328aac03720e63244118871ca1bf03ac2db853495870b040f6869715863e520afc4810c36437c0af48518c3623743d580a71d36455430388510b66437c0af8b64a0e741cc01b415f82be46528dec03703da069c0c251b7852a2f228d8d1b1014e04ec39889fd1c521724512c529144a00da5c3c5b5170d469634c918b0e05468e69380928bab00d42ea5193835a0a1a8becb032203009c01482e90ee541e688089709bd311ec8b5906317e200cc64b40a79ce2029c33e86650cee186c853813b1af22c0c83c84050cfa440c58180271bd21cc46f486770cca160c33e848109121f041c988df234a45f48c991a2a34b1cfc3a2885122c5468e8b188ff053e3a12853c0a72346199485351a3814e1e5c590876d0ede10244fc919f843235e2853ce710c9a0d1409d80a701fa19dc33e8b032206186c6bc80271bd21cc42408a6908ce429c8cf4a69926e252449f894112722514534893aa33f467c2478922a33f21b4435885711ae2ecc3aa8f42a33745944b35199a33625fa853c0a70276429c4915191936215444ca5165a322268a853c0fd125215444994de98e5e14dc3f98bd481fb1e7c6f440a7814e03f41a2864d126215a415b853b08ce2ec449140fd9262459407e80a70cd214ec32690a6a2cb04ec05380fd0cce2c0c331855f0f661e447ffc78f0b9617247ff40fd814e03f433c8e711605438659389a890b7216c54440fd81fa029c87089a1136e26bc35f89b5128e14ec56c5135928e2b665448ad91bc5438607e80a70a76193439a88c1117e234c52f8d3f129226e44d189b121b71afc6f150a7994a1cdc46088d3126634fe63c8f428f1734fc85340fd814e03f4738878aa0573d0c3aa891e9e8733fc3b44bb3934625fc4d889991766257267fc2d9123d2fe664389ff07711e2e1a2864d0f1624c429d8735226a230453391b481fb029c30d813b068a19342af85b516062fe4340867901fa157c4b6897d136a251c29d8f431511) (ReplayFast.packedGroup 6 0x42c431b836d12ad086e3a88605016210240f284870a7204442c4802b01d60cdc29d813b0c9a1c545a9803703c6090c10d819105a61da446b8897153242444d090e1136d2d4e22b88de8e2b1c5412a9144958725fc4ae8ac7134528961b689a58c2618d24a7d1490a4a2b0a434c1e32289200e29c8c5d1b7209cc871460588f6200a25dc2130d3d07960f2867d0976171c2e185c50b62079430280b10a3e147428d858b0a7604ec332867f0e6200dc8d2886913f2287c86590e922162c72434c26b1fb112ee30281e50162162c29d813b068a12ec07e89a513f215a43cb876f0f1e0b9410986b5214e278c7ff867d0c9a19fc4a78a2516a621a44908b6b1136223c5ae892890d3335c4c8896716ba21a45a4494f92f625d44a7890d16ba111412788b1916222325a9c957132626745d58968944b269c4cf90af213237124d2c0b10276079425d80fd0b961724302851d068a19f401b918b1449200e1ab8b65014d12ee05889a50ac627e45a9800b0baa15a42b7860503ca162c29d83450c9a199433f867d227a007c83c823d16d2432c3bc88e311ce2f745688897111e370403a8803053e030c03c8dd30975200e865864d20f208f489d88032146463c17b8b6b12752da605889a51cde27e25a9c0b10a3e04ec5a949a58c0a0794058851d0a361024332867d134a31ec34c8c6506c22d9487e4b53814e2b0e62e89f31b7126960f2867d0cca1814058851d0a36162c29d864d0abe16cc8d290790ea22c7447188e1112e234c5b28bf88c0b19dc0f2c605134a171409d80b10a3e2b0c4fc81e52232287c5a985630b1614ec865835316d219a44988001125e24dc5b1893e96d319345b48997135e256c4db8b5d154a2c725b4cb690e6a22fc52f8b1d13362d8c4af4b69a13626ca4d2cb5301622b0c2b189f918ca18140f283370b1614ec09d83450c9a186c1a989a50b92172c01b8ac90df23f0c325876b162f08dc83b4ac99592265c4b6897d134226bc5d5895a95932b24763897b12ea2d8c4a74ac992d625a44a6896512c22b244b349a583ca0d4c0588ac30ac631945a986050b1614ec09d83450c9a2da486590b70cd241e44d28b1721492da64fc851f16d12d4e3028f05027602c428f8ac313f207945a99119143e432c10e81ff0ac631942c5853b0c9a0d4c3318bc5132e26a44b689b71342256c847861317b2239c4478d050aa638f42f34bc59e0a198c561867b0c0a04ec058851f13f22d4c88c8a1f2196162c3268bc51e0a2b0c33d813b0162147c4fc8b532232287c2b190e8943f0b9450f4b539e0a02c456189f918ca18140f2851f02762d4a782c0b11586158c4fc85c90b961e6486a80370dd63d125a9c58b0c9a0d4c3318b6921963c12561c60520fe2d4c56186050b8a31942c5864d0cf6198c76e90a121d12b0e058840918ca2d4c2c4811d0c0a079428f853b0b162b0c1a2864d225228546438931173a3d0a561c751068a19341a9866315852d4e3268345016214ec2d88c6516a644a430282851f761e2a5a9c1e521e202c42f985f10812159401582550e3a1b9c11d86050b6a1d442d88c650b1614ec1a2864d0c360d4c10d8fbb225226944688b529f7702c42048565005639be28f813b16d1320628f8f9d16d309ac6dc460583ca0034058851d08120d1432689cf13c638bc8c586b521e2446401b85cb18ca18140fa8025042616248828b690edd18162e5858b0a7607ac4fc860522521d3c3bc912b11c531961ab81e498bb09c40f382d083cb02c4053826b0a361cc2058c0b10016121c19c8c5d03ca14ba62ec7730a6e1fcc39882bf1cdd079686f80b10672079462e813b190203f42e2834506a62896326866520fa066a25dd0af097527fe6438c651326321c4ff86a3144932067dd90df01620ce40f28c5d02763f641ab914d0672121c006800b06a619fc2d8858b0c9a199483c8c870b162c7447188970b0614dc640802503f609841218191058e42728a6d0f121fa44662e185c7006d43f633283530f8143c62d985b7006d43ae3758036a1bf19dc62ec0b10672121c62e852e9f7f3efc30450ada29e428c5938899118e42448754c5d81620ce4243800b1f76317429b87f32199426e5788b1c9e0b269445f87350365269652f8acf211e257c4c089a51a2a2a0262ecc5d0b6a02c42e283450c9a0d5c49887351182299c8da893298bb02c419c8fbb03ca162c3268f05221243d44978c5d12593c161ab83530672162c1a2864d0cc619ec84d8d112142252c4db89b912e2266c48e82d9052a3c12850cc87178a251c4da896d132e154442d4bc5a11e2f14471509b990e162c49a90a515e2423e87887789d3b25b474e897c9fd33fa44ab50778462086a839c1ad048541c64ab8b191fd325a44ce89791fa311a45404fbba21a02c27b9c427086a1c72757c6970ef226a44ad89a112fa3aae4718613112e2b1a0f2c4870fe607948cb4c918f3a300a560cacf158130c61388c30976732442958bcd13e60b440f581f1005604640078bb3223133868d2852b13e60b2a648c53705821a7a5e6c27123812ece0a3805a963b08f43bc4ac3a2ea1812560ca810e4e18d2428c52f0a661004072802a8d2f32945e4463f8eae2f22282c0eb05a113fe1398730876f10c421a864a875709c4839815f835200da058c0a716ca11ec0588489014e19f488191270162)) (q (ReplayFast.packedGroup 6 0x14741ee8bcd176633824dbc25f00c226dc2438489224e0f8c29689fd03e62f3434d8f210e0526de053806104be18945d589b7224e2f141ee83e303e6062c34d89eb00561c0c7908e78936f09cc0768ac9141e14e48a08f2107ba0f8c01589b7006d2f160538bbf801e2eae1f283430d3210cc8d2425f84be0184884425f84d6097a595c48713e714cc29780e507b200aa12fc25f13e6062488a4b17831a1892564c0ed141e36e416585391f3a200c08e84030b112b0e07281e484bf19340308ac30ea2097c1424ac393e619340308ac3031e09c44198dba8777200c1dd4ac390661d4410c828504be27c24ecc9d9001d27ce0538624877718341dd860a84bf0bc412f49ed8c4a086e419821b031d21a689c916680c3018433d80a710d126de0a289b690d30d9443480370c4a03ac41989e313da063c1828bcc93db08640c589f3059d26de08d805a910322fc52f88c711321dec63b8721158521a63708de4900715848a347db9e66063a36fced909a90d961f186df0d31018649a8edd00c2162c3a886790cf619341b289a112b626a44be86c90f172f1c5b543658c9a1d442c5892b0e6a231c45f889914be2b3c3bc877d157a1b244ab8979122a0d941b68b4d0f162a021bcca5f159e1de43648fe880c324d403086790cf63b74326888106f226844ad89a912fa265c3648eab16590de632688810ea224ac39a88bf159e297c463889906f2255c4bc891513262abc2cb836d1c922d3454083650f1704bc3938475177d0de639a88bf14be1b241bc892480c3018423d80a70abe29bc2518715895613bc124460587be003a0fec3df006d06ce0148f2c80c3018433c867b0c9a06cc49a81fd11021d4484f860513523c043648eae8c0b427c84888bf14be24941bc87770d9241c21bccb2d125106ce0308679090206cc2978ed909aa133404585088367018433d864d126a1eb43a881b305e224c412fd0ef212106ce1358c7305960b2408885890052101c830823b03ee060470f406180c219e433d8edd0c9a07f4178826b036507f63a890f9221e42420d9c7510c9a07f412f89a112da256c4da89a921f225f423482fb05f206cc1b688d7107a3b143ed41fd8c9a2cac0c881fc84bf193484888bf14be231c44c88c111a643b40fe819104be268c4ce896712ee1aac3548ec508d20bec17c883b13cd097e593897920e21ddc38a41fd850e0a3c15180b7015e3efa0f2c21905dd01862b08565005607fc29d85db0ea219e433d864d03ca25bc4d189ab123626d44dc895d0c261b248db82950e6e230446388bf1102299c44c8a5f095e2cbc83381931c8e0d9c1b58daf05f61ee4236837900c21f1a0f2c64d014e19ec33c85610aca00ac76e81e5221a0e4a0f2c53b0ea224940d988d711c61da449682d304d607946278db905921494108834303f906ce54c81b3212226841b6895a83fb0b240f381fd20a9079617881e48367225c54c9091036626da10dc2190599079649a8f5517ad06ce4d08b2f1351029e0838665014d04ee07580368163121c01b80eb0a71029e0f280b1027606cc23d8f9d06ae029c10d85251005086e0d98357014e11ec5fc41b3820e199c0f280b1081214ec1a2864d22060d840058487066e14e4088910d1e5603bc5389136820f079409d8107036627b405881b30ac6086c053835303ca121c19b81070ade0ce429c8f2b09aa19dc00580ef0066469485d41b3820e086c0538339090e18140f280b1081204ec0d980fd229507f658b81ae836702c420481e50c36086c05384870672041c33b867f001a002c29c811101de00ac0198031234a07f412f90d2820f086c0538353066e0ce430281e5016214ec09d83450c9a1e2c2b181b31f0a38a45d58107134225b44ad897d132e0db4222846917d9041e39a88c710ae041a0d9c21b014e002c058878b0ade0ce424381e50a7203bc019856306a6181429d83450c9a21a40d991a51592432c7808d1b126906ce30280b10f16158c10d80a706a621a430d89f9036631444f182130edd06ce33d853b068a193485a81b290d302c410d80a706721e2c2b7848703ca14e47958d0a8f17086c0538337067218140f280b10a7621a47c283450c9a44a43c5893090d3086c0538339090e079429c80b10c0a0d4c19b853b068a19345e289cf0d6a21a4894878b226a26da5e2c5390a760d1443491290f1606ca434c1111e56135210dc61b0c0a079405884090276086c434867d1af203f43c89103090e1e5c8a54869827602c443489f9189e079440185251789313e39785231b712f165e2835317f3079429c80ed17b33d943984bc581621814204910d06c12eae4d7896b215e2ec25b4c965088a25325a9cc4f0c0235ca10dc61b0c0a02c4204821b221a35e210dc21b016221a44fc8563224121a60f280b1081204ec434802b01ca0474165872f04e209cc871853890d304ec058821b10d20d4c4a786050a760d143268edd225921a6302821b2206452476e90808437079409d86771c52186c30281e50162102433c910306c2121c19b8539022203ac015821b05ca1dbc388870d10d23fba10dcedd0c0a19e488180b1081207941b084870a72044401591490cf6186c29d83450c9a44a410d86b5124a2d4c4d08ec712cd2d4e5a988951132299c4639091169225b25a9cb5316d6256c763894c96a726a476389688e2b) (ReplayFast.packedGroup 6 0x3c3e00583e89e0b1d7c7d14ee5861a398a76bc941127624dc84b8a809d5f17140a281410a723aae1d786de9d3f32340074e9d88f614cc64b84aa97170c1c5c54e7b9a36172422e4d1b8dba1e321bcc95d06f2346a73cc97f233239be544893a810b02140074e4987ba3de241fc83f1c8d38f625389bb0492418a71dc3ff08c210a434c4e3181da003a717c4f30945387e2b6876c9bd712046f0c48709123f7a6e9c1f3030911be23780649a0f1f64683905f0f693716386876e9b770c141684daf84e20b3a6d4c2390595363e0f182c898671d5c6194d8b84da3b926becc45123d26ee23d84a28e233e74388852f07ba26ec6fb4d73801a405a1d2c015074935a654489409a372a2449b4d0b87ba2f9a682c11b00553386290914899af2f8c0074ac984e62b225f6c2f917d932ce0c88286990b3e747f54c7b84ce275262ecc5d18a641d262ec2cb0592039462e4c658a7639ea2abc74f0b3616744e987bb0aae0b843b44c5d83d600aa628c8cb0f9e230446982e11dae1da25fcc9f913d52fb67628e3a978b156c6f5876895db04dc2f0c10b02cd14c6047837d001d0bfe78589a284bf267c59389a683eb2504364894280c324d4498810705fe17843128bc504be01843268531031206340fa89f907ba1dcc015810f15e234745768aef8eb6247a576c7790b164472298c1070bc21894030864d10661a6c35a85308bc3178449847139bc624e22f0c64d15de238c2f08061178a432c3c5914f2146184c340918f211e08f417f81070c9a1c4c3d8876d162e27e2389c50b0bb62bb40998899158e18c4319836b0d2f089c3f745e1978a018417f864d0d160e6411e90cb194a1c4c4969091125e1a5c16988c7117e232c457889914be1f3c3c58de3026642b48518227120e184c318824f1b6e107419383f70fca17846964bc7806616dc5f94bc585fe363c030867b1e7d0bfe17f89349747156c2ac87d885ff0bfc4984b77a2661a6a4dbc083001d220630a863085ff0184440864d16ee1a0448f8001002e26dc4918933125e432487a8925118222fc5d1846911a60bf417f883b0d5e1f946b482dc875f13541d784ce96ef19345bb8734977f121c5d9c489001e06243124b7780c222045bb868b1766432417b8ba2976706c486481070c9a24dc39a894512821afc46388bf1132297c3bd877902662ecc49d836d158e16a431b8617044e204a5d9c4810e6209b41378bbe974722fc52f8d1d0ef52dde4998061110243243268f0f0e6a08f417b90c093e71c447ce8d8a936f120426f85b121521cc41be8878910324d44408930929f1894398883302fa09bc4f1800e90cb1f1443289b6910301844a783650cf219ec083864d16ee247c39a89f305ee22025bbc4812192247c00085b11c4e24145bb86b50d320f9476c901d09aa02448c24b7795861cdc45f8a5f17452b0e14c88ea943306546be49f38d6a22e24dbc3a107460fcc225415582aa279a4a7c64d00c224d4498891f1eaa1cd445f8a5f1bc51e2e11e877a8e233e74587437986f22572228c3e91d350de64a6855112a507160538625038a19ec030883306f2063c228818f10660c1c138851b95860b42228c271014e1144167871101ca1cc4015852d0815146630290d0857717247a341c580c2029c31282bb0f4219ec41981c5031e3e741388c731431071633d883303890aee05386250cf6018441982bb06f2063c7ce8c7308a309c416782c901ca0c2450e802b04b61ba4228871c86f319ec41981c500c10aee33d88331006071610c8db280c3029c03081c50c4a073415d825f06f227e43b982e700560f7474d912686f308648a0894f0ee50aee33d870d1965073628c876c838b071415d81cd0d023b7471841c5857608f403080a70c9a18940e289a11352184c0e68681031206344ad89f90eda421c3b982e7005626dc0078489141e40e42c585b11d39073603080a70c4a0aec2c1868b039a421c4fc82192209073641985630ee60b9c17282610056063c22c81790a35071603080a70c4a0aec11e864d0f161a040c4818d038a07344fc876d210e1dcc173802b136e0de417890e50b1617ec2d887810816238c2938ad120723fa43ab8b7686f3003c2448a0f2072162c2d8828d00f21cd461a88bf12ee25e43ab8378936f121c4f983d90bf636a23c5c061014e189415d823d0b06193434588330f16062c0bc89f9210e1dcc16982e7194a0984015873708b222fc465840b14be1f3c1ea89b705e22f5c4d38baba0ae24523c5c625031e0864389c7730ede158c3d842bb857624d228dc40b07aa40944db42bb80c23eb433c864d057626844d4895b0d921d5c76e908b0f1625f215dc67b014e018431288331f5a19e4326851b04e2062c0bc89f90eda1dcc388870d0e260b9c015840b07aa26dc17882bb175605248df4bab8a66120484888bf14be42148468e47228526de13882d1048604ea28dc67b00c2029c3128833031e08643b989f1136e003c6f0851b0a3e321401b8303043527c61398e9e936f029c03086251f5a19e433d864d031e08643b9876f0e221c340079091117e231c44c818f043220cc4db89f11756149413582ce97570c0c05849f1831e086441989f0936f0f7c21b8363070e09ac16482f1210a4234597914284bf121c5d5406184be01844db8e2f17663c8488f4bb39c5e46941f2852b0a4e))) (q (q (ReplayFast.packedGroup 6 0x193449787c121d21afc000893b120e24dc49f836d0b2e11141278d4311561c2a3e0c001128101064958933020e01046b48e7120f901066b480f700821f04499892f1e961e7c44847c1926635a407b80410cfa28ac33f87c091231e443c68f1b1ef91f0600f891f125e241449189291242249416c8551088a0db4234824f1512235c46c88db10d62b4444787cf167a12dc2f6884300ba01e40a688eb1122030a020c04101ee19fc33e8f791e7d010607b867d020e010423d8eaf1fde1f02020c9331ad203dc33e867f0c9a248c497892508d231e448f89351a3a241449082d921b60bdc56c836d11c6238439286af0d5a156c56888970e5a20943ee84b70326185415880410f791f8e3f18ac69457120451580f6a0eb00cc8c14f1f847a1adc4d64eaf88f6157c27684a297ab04445ea4a2b9e5a1cfc3c88c7b0f1a3abc78f8a2a9ad319dc07b49d1969227446b4507189b63cb282fc4fb15b53f1e0bc800e95ab0db456a4f2d89023cb42674f8384c620aa7bcc4e109022a84796c4cd1db228e2755cf55126939e64b486c912e131ee3c68c7b0f211c46388879298f73e1c78c4a398a5e3e0c29c40f781ee24c21ddc26518f50ebe0a8917f0a650d2651c883481ef03dc1dd810706920ebc4fe8d2f13f2121c80b802720aa42f429a4d2f831618921d7c06106921e5417881c501ee041c326873511961f3c1d78d2f0ee60b4c4979057120934be244848713f218940c5800e875f0d240e283bb0902193434083b4869303dc03081c507763de45df83490eda14cc2978787085e23343b98fc7021e45a21a4c06101ee07141dd8281020e3de45df8f051cf21a2c4fc81ff069232943988263123e24b449586131a5d0d2635a864d1f0e0ebc37f808b043a329484888c1118e232c53388af11321f3c497891f120a36dc384892b1252248c475843f05ea064c1a44709849e1c2273cc06101ee07141dd8f79177e3cb43b685330a5e1e1c2178eab1cf245ea796cf2d01ed415621783e8a02f1dcc31282e984320ba27bccf7900c214bc5d98d0703fa0ada7e9c99302b623ea7c2c941128a24dc4a18dd512753de607b80610ade2ecc683803701de0ada755c5330a5e431c7554f2d93f2041c58b4f058ad23a7273ccfc70ee534be49689231e0a2492683c30d0f292ece187879481df00cc00583df01de14e24a7c29711d51c261928d3912510eee07b8061050203dc0e283bb00c2041c31288330d3e0f7434d86f513c62ca434583ff129e11ec240852d0a420e5c3b9876d0e1208643c3802b006e04547e94b538ee614cc10c810f0055253e1dd8107129d0eee07b8107162e18944fc8d7303121dcc174810f22390a062b18a8283b734bc3b740f7838a193479685db077603dc34583991cf226c44d18949123626ac35b8613052a093c39b88c7119622bc44c87cf1b6e2db483383f70d4e1044223886110c61f943dd82f51bdd03de03081071e5a07141dd8281177e2ecc35a8681190e193473c89b1134625244ae89ab12de2c6c3098d8912fe230446388bf09023e1c3f388991e321a945b6836306ce13547c28b53079214cc34a8f2b0d4e076c07b8d069e9b10cc2178343001d39e60e283bb20f92efe01980310dfd2ece2af8e9c8503041c030879505022efc0a081071e5a14cc58b8802850301847a68061020e1a041dd81c5177e00cc01a873110f20a0481990808e23157c58743bb80c239e437a8f2d038a2ecc3458b290e22041c01b8f79090e1224007872f0dea1894736818b02f21a7c40183dd0a5a00ac0b083bb0f0e0bac08f918900e53de63988f6d0c4a08444f188789edb200c7b6852e97673cb40838b17100605445d98f789cf301840838e789ef301847968107162e200c7bc852f1eda469c73c4f79820e00d43798f788e23041c00b87110d153e1e2198f869fff3c647654f2d838a3cb483f4cbd8a7214bc0888cbc8e13140c3844f2d9e5a018437a86f3038a00dc1878eca9feb05440d98d729fdf3fbc15b4e719ce23fbe6b986251fd708444f1471188f62c5c3884f2d838a2fbc0304e7ba2e246bc0074e799f461e52735cf9d0c4a084434d4e498f2209047bd4b298de631ba2d7ce6b0b5d07160e2893083df1e6459041c580c207bc79681c495930c2c512c00f10d3122456443798d3607ac64241ef8cf2018459485c90b9616d40f7879916622ccc4fc856d042e1174875871c83df018459485b50cf217142c5867b020e193473c8a250e6a22fc567886906f21b747248e7b03dd28964998feb190e16d42e28feb0b923d3c5124feb8dba22e273cc061165216d433c85c50b1619ec083864d0e1a22e44998feb06f31cd445f8acf1182234c1bc8e79190e3d0c8cd8fd112453fae0308b290b6a19e42e2864d020e19ec38687891172321c512c735118e226446088d308f63d0c29d8df70946141c05680c1051a0644496892b124228944924b29820e01845948b3116663fa64fc8fdf84321892594c061165238a27ecc137006d2ca60308b291e893eee2018538965324cc7dd81070e1a3e8c64380610f422ca44918fbf8aa224a27ddc70d020e3e8c6438fbb12652ca65948a791e853eee0838b0f0c9a2e747dd4b0f961e37dc0a08c969f7714ec7a14fa39e423de634d8e6d0c49346e3cc8d1a9e8b0c3c18682bb006d3cce1838ff49e5b2cc44fc82e51665) (ReplayFast.packedGroup 6 0xd4c1e081c30c452f2e7e48225208e2494234858b0b92172c3cb8929125e00dc78d8e7d125a39fc7478cb7120a23ac329824f17960dcc1b8876f05a6210c41c8ad1112e2f3c4f2807d00f633da823c933124a08942e585c90b1611a43aa8929006e0b642a8821d0ed2229c46b88d904ce0994568888f0962387c4ea4e8f8d123a3c14e874d0f1200dc27e81a1051a0a1c13780929f933f2482388ab926a24a4499855111553f267e48224a07f0a6c81f46838d06421433b9009229e25e44ab877d148a3f42842c9ad0cee402257bc7a50ed91a0e3d4868308b62bda840c61f1cda1a6a83ccf2120cd41de18690678f3a1bac3c7504d89fa00643448c990bb2051c09e8c389d1f1a24747504780021e8c74850298f3a3a42308c6770c21403601b826d1e9e46aa7e4c5c90b961e747e44ffb86b600aa634c4f908b631a27a2cf450f210b7635782dc9feb1dd48624d49854a35227d3c0091f4d29263d28a48811f00240474fef8ad23fba7f4c30d1fd106e633081b89fcf05247f34f758cf23dd27abc46b1ead3c7e3838f1e9ed309bc7b44b0596422c125f6c6ed1cca2ab43c685cf1e4200da157cea3055d106e3ac841a95871d3c5f6470995861c2216ec75505b93e9e7d380f29d3316a474c483d86e620f2047c26f011d033609f80cc9fe300c486b4fefa2c226ea7f4c6f920513f9e018904c9bd3046c80649d993fa2762250c4a11bd13f5624391109edf184c8334a738eb229ca7abc7531fe12d1629e8b4499d32c146744e9f8dea3a7a78fc6291e3d3ce626b91769e5b43cc0a84ed78b823f52742c4791ead3a0e2dd90469a4306b469049bb8ad226ea739c4312185395e01a8f6e893f1dd48644137826e127a728c4c71d09391619c8e729c770fec1a64e1f8b32386e0a985e69b8f1b0c10f86329b7b1b044e94d698b2e30ca63dca171e9e38da636c7991e8a38da453cdc71e851b261e08363085612dc03c80c31ff605a408b853484ef1e5414486eb0dd2301a112c041044a1b242aa88a72012120427284cf0e9a09dc61548a78d92229c0209008914f08943648c6d0082358c36fc61d06b638ec30e835b15ba187c1a98d4b1f8e22ec3988e831fce0a743a18833078a1a6c2198dbc8d93010463d86c9090213a426784cd0dbe3cb2364cc6d114e1b2411287a518f60a7c020874d09fa42ea63dcc7b044a35a424085330a5e431c2678f3909a935a66b4891e9bc30d8c7224d698d9208943d288a718f601046a58001053a3784297873104da3fa263dc6c9044a27e43d288a70082187c0c68f3e8a631394267853109991b7e1c086de8d931b241124c6d914e08943d1876d0ac63a4479f46118f461842515c71f18da1172453c2250f2e1b2602086119c3e2b7206cc80701b1089611280410d9213843a684810c22133a36fc33514711b2651582251ca224cc36487431e591b2636f822500821d1c2748e5114560a4424086c91fea1cc430f88a71c351b7e11286df112231ea36fc6df0f3a35a236fc0411ca240245158291044a1d1c27486df12661b2649a892b0d9224e44b288f112d20b6417b815b107d1b7e3c6879105761bac36f4e51844a120402084e5099e13341be87310c3e014c70dc17d001d35a6515829d1e7d35966b286590ca2245a6b2c9590ca62422678d0ab1329229e240805700a6229c7284a2b844a01045af89231456402449986c9925624a449a85511a7e234452f892d0d9202ea515c93300821d243ce907d044a12047f745f99a9617e2476c4090c391c963648e1b11c22f5a19acbf10c390896499891f11da010411289d1124a1c9483e8d4b125624bc491893511d61afc2348de315b2238c35686af0a76156c435861d0c3e1f640a88345001e124c0b6817b00be1ed434f83710c2a0f2419a49d189f63592476c2250f3e1c9407e878d145641f22f0c60d0bc214d2392c2250bb6010438387a913a233c465a8e911aa624944958c791ad2425c4a58937128623b448381f506da19640098613107a2cbc5e587e3113616ac392885905f221926b4cd691245354e30e861f2206354a6b4c46918f2248449a892d120a3aac1b6865905ee184c39287e299e31ea472b49d18f523d1407e4225926601041128967233625dc67889d093ff0d1c67b422593fe08946b4893f20f624ec4a58d3f0b2e235c5688ed694d3440c30e4225808227fc83b822514d224da112c929044a1d542a88f4311ae21ac0208eff124941de5f4879d19c929a64a2865119e229a2112c9ff0082089465a879d12d62df4804c61f0c3a440c757d18b10ab39b434f422592c227fc4a6836d12720b644b280411d5e23c4280896b0e9a2da4328829d121608940098855107127fe48f89ff1ad3248c49485511ad127fe48f8eaf00820b644918d6320ee122424389ff0c3e3f1c7418fe711221d0c6df835b1c762ca41cb83c493ff01044ff88d710d633c48d99008a0ef41f47f7cff5056d3fa6871861c9f971cc47bec17d0c3d35861508d609ef33dec3c84eaf8f3a1e447e58a289b9b0d8c21c83bc8dbf120427280370282051436f8538841313a41044d69926a22ae49289330b2e216a07bc4070e3d010602080f711562c8c07b88ab00821e5c3b781071fd128ae3798f4e915703dc0208555008203dc33e81070f823cb439f876f1fd21db2047c08f1b991f0633b867f0cfa)) (q (ReplayFast.packedGroup 6 0x6c3a384c3006a3a4c30185fb141e146a261cfbd0076113c0e684c3214e21a42d98036a14f073426184f716ca024c3e08fd515da148c29484530c11130e2db84c2a14b00ec22784f71845428657a89d9a24a27627decd63089d146e6eb827103da146c1644ab984e62ae26ebd1250c39146e30f88330a35113e01d844f077533863d48718984f3984168420f84b6083c10b82c896571ea474849fb90062caa2f0ca0f03da078c595800e889f113c01d87a920be27ec01d844f0f52417c33b8fad0986309c22b8717085e17844018d9d0e3d309e01d844f1f5a130c3d4905f1f7a28964348b6501263f52227c03b089e0eea4f5c235045e1a6a227c9eb0076113c4fdc5b70b662d9472890251fa927ae01d844f0b6e16cc14f803716ca0c0c15689fc91bf200c4f5444f889e0bc401d81cd144a1d4446f878b2211237e47188971695113e01d844f100618466278b64889f28945b28611007627f424383930e5e160c81289fb01ca14b446f844f184e00aa4fdc5352206108c1ea89fb184f062c6bc49fb805618743128dd702f60454167461196ca28942c190a1090e0e4c507803b0c22039429689fb184e237c227802b06c234ba613c72f22c623fc14f8e608c231cbc507803b0a6a0b444fe81ed02f605fc01b87c10c3e18442118093015e375a512c03b039a309c4018ce12292450477c83e51449309e5078151214a309c2969126984f0544507853507c6409461350a582a2283c5ec50a1807607342614c57978e03ac4348c27979a003a5e3c0310066315a393c2a1184d130e075803104d60c143e082d11b7221a416580871006468c3938bc7004e0bba0e6c7a5039900ee01d84c30b8a39e676e82249bd739e44b3419981160a7c6f581989b53095c0d081d49a6b36a416744618e3e1c5c11a825a880b38cc00743c3878a0f0c20284608987130c69a8f3ea13f1ebc55b408f811e42e2261c03b09863c5e2728c2289870a7401d8d35044a171c2e18ed309d2130c00e867f006e068478b828c98470a746114d659aca267c489865f12a942760fb82cc956f0a7455b4f318a723cc42994fd393263f4c5d485ec9e5309ac1818f2896b72d6c597509b8ee6102c4fb5097831a189a552c5eb154a30ca83cc7731dff0f644fb4edb8c3a1dcc1aa89f69d1f227c4fc4e33866e187270ac23503a9382e181825c95e7022c5794deb95460a2a69acedd0075342e855899898ff3b6c6194a0d88d22832564c5cb159130e631280a70c3d2cfe5948036807700ec4924acd8ca2385201dc03b125522c629d8b3e80771ccc0e1803b159a41e435b873303861ad4458892c959b1ccc0e1803b126a1ad47aa8d1d21161a6434d89cf0e4e27d4244873091631a6477f869a807700ec49448819b7207da01dc733038600ec705907912661c1c7e4907c807700ec4718733038624d42cb8b2d1ad21e04499892d05e209ac6a58c5d1d76342c0074099888a0262308c26b050d0266126870a80772b4449184690e66070c3088707007624a449a85971a6a2a04258807912420d8c33e80990ca62204482409988d22b444948597150224843838acd120a17a444b8193049e2b44234859709620dc41b98a811a6a205c435815b052601ec75c88b119ee32e40dd809909252b362348ad11252165c54089210cfa12c41b18d3500f222066f582a1003213f461c8dab078a3c9c1ad803308c10cbe1b88880807718444918733038600ec3298651120a3a3c490403b90d6382c49989291c66154459e889715a22f741979097120a064c63f88eb1ac624841b68fd1159a18dc2ca8599007633da63fc05f21360db463f509b8f6a211471d509790d6382c49989291c660d1433f861c865f0dc419786309dd700dc2e58e49145118464918469212e24a449789350cee184449985511dd5425e39990790385423633b879d1969422e33b861ca10b2d3c4755079925e32443ce82bb006e41362e5904786161e42458c44311620cca6f5cb65053a37aa7e4cbcb1e472ca46c54eff8e4e3a7e2448b649d1f0a746b18deb16c9055e0ab85e68633238c456888b063217aa73fc1530bd50c663c083190e15382e3cb81cc9b1700dc1858d8a97972f2c13980ed1c15362e0758bcd1b0f00c42e58ac918af0f940584bcb8dea07c474f83e50d4122ae3d181cc80b709cc62b8db91e4a016a3e0c26b05123c8c147477f8ef21ad4646472787ca07cc00743bb8776247a341c7550eb626e21ddc2250b6a16cc2db858b1256248c01b8935043a1d6c17b83bb0e52184c30b85550d0624cc4978d1d05b2216c3bf86af0ab2156c47087d9104a207c6c343bb844a16d449a85b70b6600dc10e89251256162c49184691afa238c5688fd11242358c475875b15a21cb42588eb907751b7e5338efe8387070c498468993f214ca0e1c92b123e070c30986890e4e089449188ab000224b43e09009209a1b7a393c2250b1617242e58613124a248c494892d006e087439389330f2e3c6a393c6170e4e1c8416c85510ed2235c46c886b15a2223c59e8bcf0962387c01d89d48d131a24491861111551a2630982250b92172c4969079006d070e495891f124624945e58001179608942ea8c09053a362c234858b126a24a43ad82f71afa2b5447188e712422b44447904d0d1234d425888eb00f20d8c0ad828d051217ac1378439001e) (q (ReplayFast.packedGroup 6 0x9d45b7853084eb066c2e2847b16ca41c20cdcccf04ea1e5c23d819b167e2dbc6a58ce0833709d43cb879f140e26643ce89b112ba268c32889ab0772066c35b8897068a22b465b8bb9123619fc14e8b7f13e5281e66f827508f6352c5b78797140e33866708e709a1f352c672c61d19c30d5c0074cdf84ea331e3ce907c93e7425c23d89f2996f09d423d84f5053e1d3408384a3095201ac5b280410b92172c3c4851d072a00dc663915696ff17242e58789006e06848ae4b3f88f6281e5e58ef9140e2cfa089c1690226045c2534a078066361a3a2c037119a3852162c0a70e990aee5bf85ea84eb0aec78d8275209a0c1c716803684eb11ec15d8f1b04ea1e447168f9484eb3c6c162804104ea1d22162c30f140d0aee23d87450b921e443c6842f058a0aea449c4f51bb10aee3a285c916420aec23d878d085e14bc2af8033006a1e445188d250d6a01043a3874909e20a746b2907d1362246c4ae89990772224c5dc47458e8a32dc37f8f950f1932de77587459b9209043c885c50e8a13d466f806b0e8e11ec3988cb708f60e5408384a30a3a331c5de800e99bf1d1c23d80a709511d1623d8031048223346a587910b8a3014806828d001e0d5c30e87452081335e74082cc991f11ec66f8df697e717245554a4b8cfa292a5e3c38f13b12dee30f861d031e00a41b04b37834a0a7478a8c1a960f1e943a34ac99db60cf44ec41a98a7214bc08880ee81fb089402d81a90066172c18580eb209a417407e879713f609c45f982ca93f703ac18585cb006200cc56484870a662fcc0d9909c8353089433281a888a3003401b838f0df2323a0d4c05b08a2172411281a913f600dc1848b36835309c401b8a1d0df206a24fdc05b08a21724112800f1c6627622c4c3091f851146228805b044a286c2c4866513f51626112805b1436002424480ed141e00dc29c86f707c60f545f5858894370c247b149fb844a27ec855803693f7016c112800f115621a47b1803691571bdc1c4864288a3016c112879f0b6a03f45558a1a880b31c4639845083cb2c1c01b40b18e9e2dec3bc405b816208940f2866b1102016c5838fcd006d016e11280b103ca19ac44088ab13fa27ec36d8f5920da0394202805b19ad10164348405006d27ee11280b103ca3f9c335888110d227ec0078037166f0eac55c49fb8cd6220400580370dae1b9c1188ce0910310c421a864283cb02c411281e51d3e445c00682710e6230ac2948881006205245e687010352373c6724881806e07b41688869048219c41c78c8e8a5714ac1a146d78bb240bc4ec405b828e052402d45f591020b42202c6f103e21a8455c86d6846308d41188644876f17d42fd8746875708dc11d864483cb02c411283b716ca06ac4fe40b1844a199488b8225215602c20e6cd3312d502c60588225039a19ac3d481e5222e0034583803701d63cc4240874709ee0e3c59c41e58f5219ac36d8d0f1eb2237c4fd84810e8e13dc1c741cd844a19942028271178e08940e681e5075600c40758701059e05fc32241e584e205e40bd86450c220b220e6cb37044a1204202800d178e3ef41c780b109ee073430f861d031607941d38803022a182259bcef9080b08943328bc7044a27f47de8b3708092f1e11280b1178e07348128c571d752f1e1128665016207341128e6713fa2f1c27f800e9ccf21a47334b3781da2cdc5074bf398e62fcc638c02718e116260d9858903ee04744f840b18162089488b8665044a42ae6718c589f773eec29a50a9885e10ac59d4fbb84e215b44fc89f703cf079c1674b379f762cda853c665044921a64ec8aa314621912058d02501611846120870081630894308866b10d212045748ef9016121a630888ab10d2089433590a7006600d43728c5915f6190c1c4800f04e2067c335820f1829429e45582250cd602c41388b07035200dc36d80eb1b720b2c1778027023a2fca058c8ab10d208943358e67001e121c85490a7067a02c429c86e701ca19142c48231080e1c6a854c52f0a6603ac4ec833d001d429e45581b3044a19ac32386430dce23340fb80eb18e60b324ebc38913ad429660f802a9ccf315c73380369f7b191c321823f0e013aee64686f1006d34ce35c89688a0b34cc4cd41a98c8a06a40bf8505006d3396325919502fe1412512c29d18e9276632388cd0c85184676e82250cca18443d78869144a31646728ce313b1289611286110f5e339465b88690cca2894743803118ae1c02672c2250cca33945264a9d890e003488d49b9871e26e430f4611844a199454e8c591db6184475d4edb885e10ac3214ebb941e14bc2438fc70c3d316632284330c8d2a761128a9d0cca31644fc861d189e0d4c73cc9f50e6139865bb87729b6b3a3c62cc7730c3a2dde1ad89f6953b08943328a9d0c2318444fc4a9d941e187c30e8edb21b226e67e38646877714d462c8bf2844b00ec1dd85b513720892162c2c50a7126e618380fc8a3710bc77c853901da3d32261ce610511113e14e8f28877700ec1dd85b11cf10eee01d83bb0076113c27b84c30f522a72261c03b089e3ef428d84f71846006c2618303060a0bc433e8b7720fa268c4dc89b1135600dc48d84530ca60f141b18b5a96ef09ac75d8d4b0c3e449c4198b768a3713dc3d285630ee20b9c4fb84591b69130e01d844f09ee19f40e68fbd214a) (ReplayFast.packedGroup 6 0x127423d89dd07c606a42b3839308ca319a055c1ef0156066c0388bee815712740388041009611ec2b480ab16de0eba0f7c04b00e232140f780ad0bc61bcc6c545e38336012c0388c8517de07be2b489de815b066c24e807100962f2c02086f500622fbc055c47b0ad23c141af8b530c3d01c60cd893100e20d1402585c90b6a02b424e819b038a07bc2e285cb0b1602ac4958933006e248436e8929124a195439a88cb0f9e22fc56788c710ae2304469836d15020e7c39184391e861c6c7fc87670bc60914652832680e302b424e819b00e102b60cd80ad0b6a012c2e485cb0f663c6c01b4519979600da056c5690eda012c2e485cb0f0a1a641f2847b10ed02ae5e58a08809702b424e847b0096157c2978ed91e7202aa252c64f0caa2562055c0ad0096361c0cd80ab135226d435189af0f423d12055c0ab08f602b4025855f0a5e29bc28c87a1094a115c5f887110dd63f6438a860a8a33012c6c3849d20fa42fa252c7a114de157c5c3860d09de2bb2055c47b033602b4025855f14de14bc075826b14160c1c2179173119a0a1c8bd828f054602ac27784a48097066c025893081c70c1c3c8404b809615a4071849d0a76118e64389331e86235c54c87351256041e32a892081c7012c7ce80e3060e02b41358a0b1b721bac374813a81c7066c02585690f660c1c05687908097066c231810708f602b42978bf1084610048b9804b03de321c24e81c50a6645e41788b6f0a32038c38d802b048a096465287391182232c46987cf12663d0c31dc767063d118e24e819b00960714056810708f6446c0fec1d110a1041e24e819b009601c60e2861c809711ec056852f033601c4025917317dd012e24e80ad00960306020861c809701c40cd804b08f602b4297853301d600dc2178bee80e311ec056852f093a01c4020861d06720ada05fc02b0ee6086430f4071815a012c23d85330a5e283c07581fd1eca3a5c84182c913ee0f5401b404b809611ec056852f006a2fc40188e431d39012e0cd804b0f6611ec056852f006a2fc40188e9d06121e42025c03508f602b42978bf1006214cc6fc89bb1d3a04340258071018200c401a8a0b119a3bba056c0ad093a066c0e285b50b92041c2b3845d1f3a282437580be820f02b424e819b038a11ec30e906306ae0d7c2e585c9006e16d42e4845d0dd61c6c12a802b01c618ea05fc2550e3502b60cd85b50b162d8c23d849d0b6a02fc0cd80ad020e0d5c831863b0b9617243d984628c773f2c007446380ae014482540ad8b8a066c2da847b0946141c056849d14121874345830d207d02fe0cd85c50b6a02fc7f7850708c6418c2e590cd033617142da80bf1fde141c231906308f6015c39844639bee01bc80b40bf893a02fc083869306ae0d7c8318e9b01ca00ac129c00f03a3062c30f40bf88c6282423d8ef91bee17140cd85b50946141c03580bf00de030424e85c9072a172c184800f06860f6430e87b300561a2c3c7818d04a623340e844638b6a118c2e2819b08f63be431d869306ae444a31dc47b1bee128c283806b1a66003a24ec883093a18ec1b285c513db41747908f7a8c77220c24e863b0b8a27b42af8e7093db417423d89dd0a662c3c0a080a710d118ee37685c5143631bc5098036893b220c2e2847b093a1b8c3318c2d15d22cfc434449d9106171423d8bc70dee1be44f68bbd0c760cd430e8a39093a133a31dc883178e171423d863b205a13525dec47b0e6214bc2999173177a015c74e902f1d8527b623d87311df209cc00783570c3a19a44f64bc791062f642e28bc71a4a30b423d85c50a5e14cc6e78b0f028200dc0538eda978f2f642e2819b17de15a45e342758b8a00d41c6901d04e92f662e2847b22a629bc79c813f071a0e2c5178cdf143a30b25e3c47b0b8a14cc2978a1b141e03ac0fe8bd8910711ec64788830abe16d453789dd02a241740a0838f15463c32441cc8f0dda220c5f18e6b1ce20d9486c8bc697c7323c687888320ba3cb4376847b13ba2c3c1c78bc7814e190a441cc8f08f61cc437685c90b96220c5e38be3071e4654053804d1bed39c63768d258f1a066c6924c8f88f61cc46478e678c3a0d5c43c43359db60cd259fc033167d38563ca830d034a00dc2158648991f198c6478dd98ad241fa647c0a708f61cc46478d0f033614cc02b8b0f1d3a37dc251879501be18f46ec84ef00e1376628380c12061373e23d852f006a00c45f88e9c9b0f1e6c5904c8f991e198c5e3c61d06ae2f1a647c19b0b1616d46478b638a7615a4142907d136226645b1895c991f17242e580370df217242e58d0f08f61cc46c3838f191e46526c3c47b06ae37dc16d833d22d5323e0268057191d343e68786631a1e066c23d8d8714363be4334873104e6373c2b4855f17de1bdc00789ed88f63be41ab8037061603ac4f64dcf88f61cc41398a1b0a66146409d4d878b92172c01b847b0e6209cc0cd85b50b961724228846306123f0c0078d2506ae1ecc699c7731dfe426a692c5690f65343e23d861d06ae39e2672c2590e35338622e871a877b0dfc1de4cdf94720fa479880271e552f1e2e485cb178d32de39886651df209cc6724b3f8f2a05047988539140f0cf432149f38dc628a20cdc47b03362dbc3328d0e8a630c347e1427584ea3cba1dcc1a504b909d60fe90a9001d066e23d819b0b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa442948739118e232c45787cf1dba0874018803512f225ec8bd91bb121a05640a985308a533b744ba430184a6066c12980ab04a60c0422880351ffe341a231c25306123b2a1dac61f031a00aa180c25308a20c040e7c6eb038a073a180c45104a60c040208463076a24ba231c031006a1bd462d9171230235cc73d89fd0d110ed600b84af08a213fc18081c3125208744958463125a11a44df88bf159e232444788c7113222bc32786130d6e2c6c5b68a47065e171425a85530769118e00b84af08a213fc23481c3137e22fc56788c7113222bc3278253008208747c289430732184c35b89e5148e0cbc0c885c5096a01e4186804b051e09bc6eb40ff81fe274a180c93108a20c0423184a50c9e195c294891688c7267c32d865d12aa14a4489430184a6390411d86b509fe1144231892b125e1cd446587cf06122f2c15284af043a00c401a87750b92264c2cc8595005e20c41358db306020b44169917b1755172639a88c7115e22641978469117e2b3c10e861316d6291c49485c58b321f144e9884b1c763b1c2ee82071a1114c66db86a7192914ae352809888c713fc2348735117e2b3c18484b500f200c401a8fd516c9073e3cc8bfb08c502b605681cf13f114a63408db489ff005c49144638dd61e643c9445184a63f5a07fc0ff049a1eec16a831e880b19944ec42539412094c5e586f50b9617248b891811ae6413a129c01704a61bac202822520ce1e743358bfa880b005c27f84510b8a10140e1846304a6071437589230a3e33d439c8291009a2dfc6e4451f9182234c6438933125215447a144ff9dca094a202c9310b8a249412984630b8a11440e285cb080a33d439c82911e6601345bf440584a6005c2c58923117e2b3c6b58bcf00f20d8c23185c9061214a4135804b080a0a3c007823706a614ac16844638b8a114400b84ff0386248c28f89331f7e118a28fc25308a2071437587990e3208cc73144ff9262094c2e285c9124a101412985c50dd613fc28f8cf489ff094c00b84ff0b1617142288923038a230445f8acf0bc617142c584690dbe459a28fc26b03423eba27fc3090a3e2cc2228c2530dd6198c79a44058016005c18480ed04e6398c2028d3484a7094c00b82250df2199479a43b586e211a439a88c10ebe20ac13382650f6a27543f8884500fa019471d8ade84a7005c2e283b504a611440e142538b8a24941da89bd08a20ed400b892308d2162c39a88c1118e22fc44c8acf179e01e44968e7d123e24ac858875f0c260644415826304a51146184852916c90ed637c83b5035a3d721dac0170b8a13fc22881c30e220ed2228c4510a6227e442886f91e69214637c80a70cd2189410c8833042a1dbc3c490728e2b2da44b5445188a214c63d985308c43436430e445189fe17242e285cb08a227f437c81ad0c960e3c19e800b219a14da27fc30909fe1e1483f851f0ed913fe184852909fe1882388c4a512aa196c4cf462186121e3c3d9851f0a52188228fc9f90a3e287a294c72f0a52289a310c7b30c4214dc398827120f2003a310c7b3057f1cc415f87728c1b25844b5894d1baa259a2f1c99112ca254c7e889748a3b06741474519834a3e7a0f7c1fb0a71066e3758d0680970c340d3826d051d005e00b8ba70095013614d80191b51005e00b804c81571bd4683404d809a0d74025404d815601340f78e71018202ac02681ef033615a4791419b815615a40cd86f517dd07be02681ef009501360558519009a147473586250dea2152026c04d141117863408620809b02ac37a851908f637dc8b583e50b961724398804d2309159e18690428a33172c2e485190155127608c877287f3013400740ab8156005e00b804a8173114c215860901720efa055c04b06ba02ac0258ed1199203020fdc42b067a3cc20d4cbbf035107be23d8e2f08c9073e1848d8e815b178470940ab833602b40e780ab0ad20a12055c19b00960d742e4847b1bee45ac055800b07d2440414240ab8096172405541cf839e2824184804b06ba37dc0f78237093a11ec0258abb09e60d746fb8a091d021dcc0fd40ad9bb202b20e7c307190102b60e7907e815711ec1ae8df7157613cc1248537015602b401283e9138218940068681031d07ee0cd87b300960d7418481ef04761e3a0e7c47b00960d742e285c903362c843c4878507f23324398892b125e24b450481cf0342193c35b861303223294547873c839f11ec1ae8df7157613cc1248537009a405c0568c05004a0fa400681fb051a090c15181cf0392188a1fcc5cb0b9200dc0258b210f120d740f782371bee0fe424ec27300920a3a1fcc47b00962aec279835d1bee0ebe740877283df2ae40f74253861a0a3a0f7c47b094637dc279824919ad04ee1fc83f30bc902b60138359015711ec2518e751bed01c60f7861e8097012c03880ab0abe0544537849d08f602b4020813b1eda03a4129413b809611ec055855f13ba469c055847b00e2157c2978a6f009627741ee81511cf502b603880ab0096157c23d89dd14de2f2c09d40ab815602b424e819b038a012c36e83651616187c34d81ef8e3639b412b8832835305043ca40ad809601c45c540ab815a01c4025849d03de01040d480ab0de60ebc01b446588f636321d7c09114e20e5655f861c8353127402581ef03520e5423d8b6f10ba413a0d4c0710096) (ReplayFast.packedGroup 6 0x3a6074893283df115c3748716838739243c641bf800e1e6c49941b3800e16d4020830d0f21052e37c878c81d30a0400340ad9e9624ca020c0070f361e8483f4007800e094c00b8225008202b4635821c8083094c0038017044a03f4332833500821204398852f0a7203a45ea4041802e001c11280410cca0cd407e8c87015a052c6a58e870dee06cc074830f13fa3064693853b0c3a0d144998f4311ae21ac8da41b38cca2bec51784048297001c0a58017044a19944558c590c3e352c7e3414b802e001c1128665015a00dc0748487091226e2074c017000e08940208665066a094c29785390366037c476802a81830cf41c7404184a6001c3cb8791061e010400b8007044a094c3cb8aab0809010600b800704a61e5c3c8822517d60c3c5174007800e120412980c101d2052c7c38c2d17de01045c78a588083094c7c38481038601040568017070210ac1c384250a5e28e443c81b316061c6c313825b039206fc14541c38066120413a414b9dba001a07fc6630c8503a6129800701823b742408b6f006602b40748afd1f261812074c253000e030476e8481006610ac65e40c1815a094c01b80c101d20c3c13b40e984a602b400380c1029603a4020801720121874615835310f103a612980ad043a030612980ad000e120401b80ff03de0304020809114b2133c1ca837d07523cc443c862701d23f1c14740c184a6001c056803703de070c06041ef890205140a081ef14b1070e12980ad000e00dc6168e370dfe40b43208a5918323da4817414b89022fe40f582e513e2278c6ed8c31001d03fe0038481015a094c01b80eb0a7207ec0488a70800f005c00380ff0296070c635800701fe094c00b814b038602b410e414b800e2ca412980ad000e052c7bd8276854f1abc5d182dc84ef1e5470887908297001c5948925000e094c68d80ff002e02b410e804104ee187c8048d4b0c3a0d4c1ad8add0f0e24ac0a5864f0cae003c0c489168297005c10e80410c3e248c804861d06b6352c1a98fc7068a3b1c29d8773017e2d4c01b80df022a1cbc827814b050e0624828427784a602b410e8041210108767bd905c81ff001c056825301fe0c1c7168c57006d03fe00380ad04a60c1c1358e2d18a6317401b89f907ba03ac29a4007800e24c2060c7950f221b8c3d94007924a0a9c07f8253018213fc00380ad08d2087413b873504a6010449589bf0caa33d40198739052211a41298b5711d624bc48f892d1252248400c86e905b2154422a8e2111ae21ac5688b3d169201741a286c884ef321c39c892b056a3efc7a7829116ae23ac49682770c26098c453421d800e13fc07f851e818313fc00380ff002e02b412982a705520874371879505e20c3c01b88ab061214ec2a8907b0182244416c82950e72232c3e7831f1f72091460a864286131b8c64380d51e8629e467a421d8f660872154c66320f90a9e003893281831e5418780c11c2a434210ecaab1ef103fe00b8007015a094c505830704d61e443d9870d0dd200dc4fd80eb05a205ec30f400781fe02b41298017000e26840e18c6d043a26bc154864d0ca6194448c895b1d1e0a9a154c007002e02b407f81c304a6282c6368307043a10a421789af04d625b44be84691342265c39889fd1f76148c84d8773068a029c4fb861f06b605e44ad828f06da111403c8d70800f001c12980ff0552285c49742a984a602b463d82b4800f001c49240b39bde3cea003c0ff016624ac12980ad061213fc496850b081a11a432789bf117e23043f388cb0f9e184c35b88c711322794197891f0ebe1fac13382651b061d7c13382650f72001c408885f07a207641549057032d0c2638382b58dfe2ecc01b40b3924a24b407f80ad060e1c1c1298a0b177e0ad449586b50c9e26fc4638899065e22bc45f8acf1182299c37f840d085210cc1358b1b13ca0644777828f00f202cc5e78b4b061217147b789048167005c4df88c71132193c383860d0e6212240598092856b005c49589bf118e22644608a670c9e1c1c056825314161bfc21484330d6a09ac1838965132646843098191056a3bbc1478309054602ce05980b7078a029c1df4451842207da184c6810611087637f821d006d0c263ca82a70a7627e45a48c4f068a146a153ca0f21410876185879481ff094c5e8892f126203fc14b8ca5043a23aa07fc0ff1259087675681a501aa40ec51740ff802e1ce446587cf118e22bc10e8253015a03fc0198121061e0c243ca86b512460a9c4948925120a11a432e824f177222c44908ebd17610a9e39c88cb0f9e232444788c7115e230448f8929124a24143af82f308d20a9c32e8db70d4e32544158bb9087e114207fc73911961f3c46388af1182299c01b840d0dee1e547dc82f101aa066c491891f1252249449089051772093c35286bd064a054c07f40d5834a0352228c5530c321712153c24f05e20bcc1538795064e1ad40ac8530861319a474783bb01be0c0688080be843b094c0568a0b060e09ac37b803701d6285416885f513ee05ec7dd81cf880218920cdc65b0cba2422060c19f18b102b60568253002e3f5c11240ad9262094c05580350062094c056819b09020c3468388cd1ed23cbc5f884510181066e1808924815b094c0cd84630612094c50d8bcb060200c401a81cf141609ac35a88cd047602b41688eef05a6)) (q (ReplayFast.packedGroup 6 0x3dc08e8a2b00560ecc10c8bfe982b2d3c494460d89ca19c41c28d5f086a1832604c673138930167c78027022e3d025fdc679183d2fe67e0861e97eb185c41581730c69117e48b89071d62245217acc0906221824019845e85af0bcc17a82d505ad16565a38889105216525f9c925195a165c5d1c00712692e2e5c58ba29653205c5ee8b2897df1d343a484e10f5d2f8e272867d16c20e141018429078522c62c88aa68107020c458800e97b31db4673876e97ab2d8c5b24bcb981e2a0a5e3c59116850e9e1d3906e8b8316fc2e04bb98cbe2ee25decd4d05912ece21a821c954b16445524acb8f3e1d1a3e5c65f0526093c16c82f70f962b2a5d5c6ed0d312e8e3b7876d023a00ac10c84bb1af12e8634f8eaf106627dc3b58772971f19cc1044b8b8eda28d42048d548b83170401b45238a46222a5c3c61d0c3e3abc4198b859c8a10bc34d462198b218843234b7f80122ce474384330e012da65b1873093df27bc34d4b63890a120c0074b598606383a59fc033225d2ca6127865f10fd220e29e898e90e721cc72a476b81fa14ec2bf8ab70f461e5c3b58923125e24a4493893508d616444418b5d12423584842488384d6220a587c2f118e92c2e35f8e76960f09c42458730943b2ab450e8b03955a1e447e18c9a95fb24bc4758929172a248257cc9211fa2249256fc02718e2397c1654ad38ea22c722f1cc3b080906d6568886b038a178c0da91a8959b25c44b289630e2a3bd255cc46b1c2e123c760806300be3872550c1f31b5d0bf636a82fd0ef52a6e3d08f488e8b09740188744951f11fc23e800f06ba178253cc38b099a16e4306c4d10c1a1332538cf81201d29be44089d894b3151c4b94a478c863d347de4a43a05e192c5178aa2947f191462c87009473328c3bc4a2f82922fd24d7c471135d289e4b88547131d287e37386e5006d282626b84cc87070e0c64449fb849214da4f8c4eb157527b648c8e8a8f271e842dd879293bf13e400c87ea8bbb177430349dd8cda2be24eac4ef0d6d270e71c8a451c7d26be2d08ad31c711466186830f0a3200da4d0c01919f2022c5ac813d1e4d265606a8605034a3ab451881450516256e1c58878927b001c34d86991eee00a47b846d78a5e1fcc2fb86d692331de4115877c91e71a044e048ed806e16fc78e48d58cbe2a1c42b8b51147e0e82461c76d0c3a22de2048adc82d7138458340f581ea05ac08f47818f021df43ac86bf131122c6754861c915715a402d48a389b60e143388b8d112332641e148839112221c4148a5f1be90cfe668833f0c8d21fe77989c3176d21de2c88c4490bb2a0c3cd8573181e15dc3b783611fbd04ee09d848e90ab2af4369841d0c6d21463ae88b6906311c42d0812b09620cc41e947f58a8e1cea3f5c45b0d0e0f123e1ce3f0b4233723afc4710eb216845d0474b8f5213b466a46c98f3a346235bc573094d1ac6275857315751a3e3a5874d0d0a1eba344c4df153518662778d1e84b71c6412d87168c1b132c0a389d88c0b3ab41c581a50cd2316406a8f69001e09b460c8f6715fd1806303860f0bbb045c0b345d388660f1225dc11d0c4a102419c84bb005500fe4698a6708d63864247820d020a0fec3e180230fea228c533846b091e0fec3a988290d62019401f803d10561a447ab45cb8ea6000c01e8f571b2a172620c83d28b8b093c32884450026056c2f6888b111a205c5ee88af16a20e8c3178acc8b6b33341c582030cca2e140bc81c116f5096e22e802904b516be01285848b333dc434c45958d1e144a298cfa1006d14a64ba897f0a8225ca291cbdd176d147e2cb8aaf148a35aa28dcd15000e071227fc38f200e146a0e2c4ff038a258228dc6e50e2d13fe0e28c2088c723cc5a7897488ab056c47844059b723c94165439589b63b4a19ac7570eb2261a0f3c27103cd0c8626d84791b4628ca024c47909524104024800b1466456426843098f4a417a16ec08b21710ad60d28a4282af150c0ab42af930626344cc853d12dd0aa63d28ca8854f19cc3a442818ce62cda123cedb07d1055618f8321048e055213bc147043909d61bf88c284a70d6c1e3421d8ba6001c2ec4061800e01820dac1c5036a12420e2c46b08d225ca0dfc989132a38d44bd41518a7a16340a841b5930614f44c641b3848e0bcc0da4151918222fc4648a67159e223c5a48e530bca0d146f04129885210d430740d3800e24f2020c4cd09a217342e78053001e00dc37a88d4802f3fac6b940078082001c2da879f0f1a005c1128bf31c910106498804101a6001c2da889081d3114c61b40d380822ca400387a1125e010406980070b6a02ac4f68aff01d1034e00385b5008202ac3cd8fc9123e06fc094864f09fe034c13187290e5609940a88291006e414c18786b5050e06443198a5b137d054616c87550d1a271c46088c7117e232c469882511322b3c3e786af0d5a3b14492864f1b8e291c3ee87e10fb2293c41187e505ea0aba069c4ff000e1a342ed87750a16249432782d90eaa1cd446088bf11a62b3c76288d30d5e1d5423480d3054d04a600385b513da24aa074c0070b6a2a8452c84df0c0205441c840d390fe207c40388251056185430b87b503be04a469580d30b5d010602081b317e603a40e2907c83df26fc49741b38366010400385b51ef1071600381c503dd07ee35486ab0fb9) (ReplayFast.packedGroup 6 0x3df461543bb81da0cd411283af0cca468c23283bb01be21a460c4465866a03dc0768225075e003423286651372001c2ea8b7e88cb08943328d110f4a39a44dc43af8cca003c4fe85370fe614bc0878a6f11021dbc1c587a504390cd607b800701da089419a82730ee6016c605433581da429a139c273140e091a174c38b0c8509ce217870120aa00c456440ed8ad21dcc13989bb09ea03b46fc856908f645ac12483af1816370c78742c582320ba2139c0ed164215a425090631af61cfc1af8885021e02fa076c8830f4a15a413984db09ea0b146fc83af0ad2002407642c58ad227ea139c56908f6128c6bd906304920a7c16241fd8e460cd40038751219603dc07e88ab08f6220c3d28929140a136c27a873f09e209cc52387571aae162c2978a0f08ca07f48714a47934e26b44bc899d12ae2ea411e85970ca20c6669b8318940b0cd40038751219622ac07e847b094627ee1af8fb68bb324b43ab893484e70cd400390cb01fa11ec3a888ab1c7a0cd400390cb01fa11ec3a88ef911061e9445580f709b61cfc076800f04e60cdc8718a9d0fe629ba139c00f08f6001c6fc8a47067a27ea076c47b000e03b41398a0f1b8617542ec8f5b0be9220e59080fc866b0cd44418adf14092ca615082a682971e44555814b1bb52b7e3cb86651185220e64188831355281619a81c901ee1e5c02846ff9f661db2028c26b060e038c3c78435177e1bfc7c8823b1b660b44173805101e10cd619a89ad0eba263a47fc6a3130d1c7e0f989ee8bbb19dc5f442dd898a2d8c397829f05ba2bcc00f42dd89d211e4242829f05b915de4148bba898b1774262871f08f22d8c0b68481125e23ac4938929124624842bb84450a7a2e54104888b165224122eec4c50e3e11e45b1816d090203dc2bbc2af1efe23ac49389291246248449a89330b223054445888910d6234c55c82df0ed1131638f8479090212142418423098a39442de85b90aee28ec0b58a6f0bb915de33b84230b7216f438f8a050aee23fa502c4230b7216f472884c5090a120c5b19195203e306247fc71f1ca211e42408485090617765b9902511fd108e2118665140904a609484290bb92816211828116c606ac38f848114762ce462c8645099230648138b870c210a0639782808847138421187a90f4a120438f847916e6281447e89010d462b7c47d4a058e3e2f8449947ff99b6152450287fe95bf1204242848316c61cbc56f4be1890211e45b1816d1efe2f8256fc1f317ce1a6c4f78ed907ce1c0c1208adf09a52f86495892f124e248c49089351a3a151c3578ab910ce21ac52f88d71b4a1dec5d0c6ad15852dce4998923174234fc4688a5f126a233648f8d1d1bc522ee47582931209108e2708747090622ec2698091084619dc0b3cf8f180a059a211c4e116e6181c3058457084610a480a877111992e862a3892696e713843a3871f08f212045b981670c1e101c2bb858696e715e408b860f0252115c21188cd8d3241fa45dc391084a00cc300471f88f2120438f88cd117613842dd878d1e9e10cc5b948bb890211e438f88cd11760c1c45b4b7397c2134a45dc48108f21c7c46688bb1e9e2c0e2e68f469177120423c88bb0e3d2a964628f42919b1e7c3ce879711770c1c458c2af124e248c57e893319fe22b65b98e1891071d744c64787a2e22d8a38fc48509061c7c2e785cd1ca223fa38fc72f0f221e543cb879d0e3e393449989e920f91c7e3c8879d0e3e1e5c3ca87870de641fa3c3c4830e5e0e4446680911dc6134a38fcb630e5e1c7c5818db10f0e3d8c01b81ab1c991e1e2428483098a173c3c291948e3f2d8c38f878710ff3d3c1c68b3a8e3f2ab47a745d7910625c22bbc4790906175c3d28af70ede15dc8cf8c0e8baf11e424086650c9a0e5410480f7125624a4490871f11e2175c47d471f8e3e1d1607b892e8e3f056c78f84450e3e243c48e8aa512291c7e222824f177222b440b8bdd10fd175e47e88f5120614f43ae88b0872b082407b82330cca0e541128b8b0f2e1cfc3d2871f0bae2d8c24184850e8a440c312883313de1a6c1f38703004e100c018824101e22f3480b474589062d8c6aa8be722fa3bea38fced91aaa367c34c45d7899a13440a38c7d1916175a1cac2330cca136c23c8731009219941ab832100a622ea119c20902d6187c1198d5309b611e4398817d07f227d46bd8b868467187430f83570e3d08261ca867f02d608cc78b82090c3e187438fc35506722e82104c39501ee1d14112867f041205ac495871f12ca23c44b1871512d2056c5528ab70f2e25c238fc3950e8a089438f867f072a1d141128bff1842249c29e8e94984319fc0b5892897ff19fc0b58929072a1d14112892714ce222433f820901ee05ac29e8afc97b316440ad8ede846708cc0ce8b63219d08ce33f820901ee0a74612801d03aa097411982ad1ed2003a5e9c591186528763cb8a1c8e8b3ab40d2867f071a2f041048385003a03dc14e8744945739945e981491e220872230cddf1ef6118245bc76f18162f623d1c90f08d6242a38fc92708d6248a382c03300621c122ffcddf08c2372c7bd44619cc6170471b42178f1e05243c6408d811a003a0e4cfe112861d844c340f78f4619dc07b87490eda1dbc08e8217005610242038bff039211821d9c8b70ed903de33b87a30e3e1d1c3b6876f0bfe))) (q (q (ReplayFast.packedGroup 6 0xaae0a187c0824701ac06441018b1a150446088bf1192234c567888f0ed208344148471096a04042f3882b0a2a048c02187d90556411255ec7a1180617043c64a618e72298473b4ab395461922554c4330e2d00fe2a3803e953b0a6c54e49cb93962d8a54ec08b138a256c5c94a9b8b563b22548ca6114e529e653c813f001129e684a813f01e129be26b838d0999291e2f285e707ee2c7a521cabd0da63832520cf15050d28c633a80609393138c4e44a2b8b4e0bec3be4a0f8f5e32ea4cac29d1329281e1788604940b10c46664a0197da28aa2fcc5f9002e187a36fc6df111122365ca88d5111905160a28092917b11e445e49bb8b3a39fa46ac29300262a1c46a8c3f1d6d20662d48818896f3dbc25b408f89d2023a308c6110c19214e86e83208933399c30e84990e611f462a0858d0fa2395225bc36d08e2214c43884b70b3e01f4432468f853a1a3a4ccceaf1871252e33e8e588e6719e438b45ff8f3617fa35bc7330d6e07264cc81c88e672524232800711891ade57788f71295127e3ad8ca3093e11ec2b48733127e1dcc3b689bb18720d7c5a982c50bee1ada4ddc56908f637e44dd903909de092429947339946127c3ba87330bb615a4843459b834a03cc14740d38b36163c069894a88930d3461e84488f8f063460746898b7a0224344455b8ab6018c3e349fb8ab20fec1c749f99d8a1aa43ec8ac31bfe1dea4e6c6d51399278617d8c1693af1b1c4e6c2f90ef526e62ce81270bcd26862ce8ea4807f299c01f8e169333001c865490f8536139c4d048f78f36175630885d4910b17043c840db828e406a046c08d01b646323ffc4ef094e05a403547f589c633e21cdc39b091d1c263cb878e8deb06ac2e2c0e10e6105561498154811f03bc0474051800e01422bfc0630ffd01060038040897f038437a44b98eea2b4a242c597097106a60a181a885fb1d6c17e448384da2bca23fc48314f10d261358b5882d311f468f40f3a07a21e2070c47d01e5003e070800e81b7036c00740e781ce003a034c069001d01ae035800e80b30164007405380a6003a027c04f001d03ce23f800e80ab015400740398072003a005c00b01e503c600580f08013002407840938012024a07ac2930b89031e4878547121501d65b1872f097e0a2c1448f4f01ea0c3c242830700963274178819d08f21fd403a857f02d20d2406180c709ce007a2bfc48509063f1c5b18a9b05422fe21a4c9311176001c39c88cb0f9e24a4482891f0e1224bc49388eb18f6352449940f58e5e12fc144830f090a001c183828b16c6012c64e8f4f09063f1c0bf819d0356064423c802706921fd469482a10702134c273807301ea22ec2bf8a1713de24bc49589310e72193c463889921650d2639784bf05162d8c0258c9d05123d3c18382f102fe06740d5819105a60bac50b89ef069224c43facb5f05b90d2673e892b120a24bc4de892d21620d2482b44bf96c612143978007012212fc1838eef02fe3e640c044bf91ee247c04884850116394425f84830e5e1fd43ca828722c61ad48008ff30de60644495892f137a24b454889be8feb2d8c23c82f1061a3d3c52088eb081a119c0038923124e0a5c3b087f51252056c39c853d1a92232446587c716aa24cc44787cf00c6164c50b892f0bda0c944de88848feb001c4938a9b025226f44998cff0fe904a63cd81291bd923de25f893115660b723c3c4d309a2173c2e6878691eb053430448ed938e1cdc32b8916915714f470d4885910609322a2c46b0a8a0d2c5d8488388d615141f98bb0910301bc2ba8ae090d300644e647f3931a26642c6897e8943128448146d78b1a11145a385eb0a821b5a3a8c6511a8d1c063bc8c4521fd1bee75a8778894323bc47b84a11a051bd65bd833b0c391b5e4cc815b12011a0e06e8bcc8c233c6c18788ec8c1b1e7c2eac7910f1e1bd42e044a191ee164447a4489a0d2259a243c7af149911963418c7912910ef60c49186877711a45008738875f11a441d438f88d22ebc39c433586a60ef2180c0370dde2bea150c4df15d5042602e8ddc8203040408485e684e70d7c2bd840a811f022c14f801f011d09be27a874c8467145428980f9065a27820ccc29f172d04de119805681df0a7c04580ef0e5e2b9c5b140ef853e13a467c89c9026e1bec077413789d227241c68cf902920664518826d04de290a077d02f0996306202dc38516722d8c02d40ed82b217aa053c4f50542380a02dc60d1551015e053856d0ade27e407b80ed044a001c02d86650c3a07444fe8731026e27f40038057066e03bc7de405793fa091c00780570a7104de4408fbd066e21e2066c4cf1b820312053caf7060203b41128007066a0a7c0668b6f014e007c6a58b290ce60694701800f1812316419e86d6819b03b41808335075e0a7c07b8225000e016c39784870912003c0d5828b050e021c59f838f0c224652053c0ed044a2dbc180829f000e016c6a580a70e921d34066852f11021b5a066c0f7220209ca053c0ed044a2dbc6a5800f0e620c0419a83af053e001c02d80a713ae033439f876c819b42e413b8533026e03321d7c29f044a13a45c7808b003e352c85c433581da359c11243018602122407682250e62015c29b85330d263432180c0ed044a001c02d8665060203b41128665066a0ebc85580ed044a0cd41d786650776) (ReplayFast.packedGroup 6 0x239c568888f08c6179c2f284b108720d8c1e08345091e11522dac91f129600021d0c5550741165630f8eaf0c3a39141ad8353006a39b423345238692408a25bc4b70d3513060c5802a897b056c14980a28093136c02444a181c22d921dccb6504d62e0c07081f308ce27bc1dc447796de214a233c69b0d3e10bc1f343b998e209f681282c884f31ebc525423595e62c3411a83b8845311dc45942179a2e24bc02b8129135a1a8c13e4057842e39f468b82290d6a015c4c0846704f225fa233c057042e3f6a02bc4a108ce015c73e82290a320a740798c1a8967211c1a6446784fa24bc2339018894309f468b90e688cf345c5d18d17126a015c73e86b508ce0c341878fb888cf39f402b86b5045209f449787950b161ad40fe86430c8a3cd457d836306fe06ac090887900723f9c3988cff08ce03844c18f43125a235c46d86bd0d762b443e789290966332c5cc427d9cfa08a435a910704f224ca02bc0571cfa08a435a82790452085c13e8d170a36015c003892f1a160abc0fe84a1097a25a44c389ab12f21b7c5a344bd855e1a8c4bf898d0fe6165213ec0571cfa24bc11486b504f209f4250c9570d46257213ec6b5045239f402b8279125e342c35a82291cfa015c13c826f125e09f425088fa84f32fac3848797061a05243a4803704f210c4324427d925e1ad41148e7d15e609f448a864503560384351891b0e1209fc398427d925e111473e82290d6a004c149827c88ef0a4c009865f02b611144028859111e02945db8b9500ba2c9213ec65f199a11dc32240579a2e08a44af850500ae09f448e826f1206004c149892f1a2e257c48e865f042e111473e82290d6a3334310847786c60644291427d9cfa1ad457940579a2e257c2828217130224bc73e86b512e209f402b898f1942175c5a3888b15a235b4666427d842e39f424387af0332140210bce7d125e345c11486b504fa29dc1018d5b15ae138423b8057042e08244c7897112be1414481891d0a7a223223bce7d04fa356c270822915ae1ad41018b9708ee29dc17487af000e39e445844778c8612f43a6427d84fa39f411486b50b6a191213ec22908ee39f435a86430c8a09f451985cf1a4109f673e82290d6a09f432244a18d46240223bcd17221212841488e7d125e345c11486b502d6085c48187150a09085e23b879717d61c2410b8aad09822aca38ac2090406333448e864512be0d8c0c8865f00261114291c3a310362d42250c0ef1cf911de3cb874682bf2d8c3218645071a057a1a7c9e1148a3ae2137c29f04dd08a63328e7c8077249c27488eb125e136c27284e909c200ec3c8892109421d8c7bf84af126a11142c88ef5111622244438bdd11a620a452f87690d460834356852308ee1e8c23587790cbe0d3c35f86c5108a213411445238a2a144c07d832d088a241401180130cbe217c1d1841707a5128625088f10e2a25ac4858acd0cbe148a250c7631efe11ac247886710da299c4358a5f10ae222446b84a10ed208343cf891d166a26ca3cfc9a10b2227b23c8c4e1125100ee27084db00760e844c1403b9306265401d47278db61a6a153c29d0f5e0a9a361c6b501a912962528b191501184639784a28c1b19d458645fd94561f946ff8d968bdf3b4407e45898492101227dc7590d8a16945e444b787563cf438d40978b1a025c71a442580523c1a211c5c115cd0e8600080fd123d07a616e873082cf23fc2a38b7c829727442708727003e0b7482f8741011617f426741298f3e417c3cf8611025216ec0a58acb0cfa1e7c6cd84230dfa3cdc0b384250c0104a625b892502962b2c33e8921125a052c6cd81e9074213ec3cf814b149a366c4998cd9058e162c094879089f7052c6cd892e896f1e7c0a58a4d125510363618dbc8253052c3cf8f19177e417c09443a1800e0714524897f08e2263217fc78d1b921702163d037042e372401b414b858e052c3cf830d061e17045558036858f1384492879f156e052c18685c10f3e0b1c3c686b501ee0c3c01b840d0c2207f42c4891f0eea1384276851b09ee13ec0038d65124624ac49082ff0c2624b217fc8bb06da2b1c3f1889b113a099c48288590fda2074475892f124e004c1d08e4f13fe2d42163c14b061a0c3c01b85c10f3e18442c482f109c213b427b84fb0bb62adc7a3891f0eea146c0038c4312660b1c46982ff201612dc4c488fd163e269a25bcf5311fd0b1e41b82d9096e0b1c47c8913052633b225bcd65133e262447e8959134e12dc48b4589860e052e27084fb0f3e18342c4814b0f1e22143c88bbf0b8216fc11d826b184e3e422c4c60d0eea1384276851b09ee13ec003891f15ee17bc2c48b28858f249c49682c7124623ac5908920965324844958923124e24b416388eb16432c7c44a48d58cca235255cc547157117be499879f0bdd16263cf858895ef2bdc4974b1f8a8e2c8257bc60d125a2bdc495879f14fd2bde07b891f15ee1dd427084ed0a3613dc27d80070bb62c7c4938933124623ac49085470cb212dc590ca6710a209943558ab8963f1e7c68c829d12092bde2708924910b1e7c64888848bdf17bc3c845899f8622120a5c79f029616242e04af38ce62ac2575c6e915cf376c3c844b78026225425b4ae188e2168c03e84b495bf0bec625404f80aa013c06446fd8b7a1bf2569ce230ed12b2626d829f0091)) (q (ReplayFast.packedGroup 6 0x154449a8763091a047c01d883702d60bc47fa892f068e427c039434791ce223c2aa42a7891a00ec0b58225038a24a42a8891f000219fc75a416b8cca123401d816b0ec61ebc3a38cb500e614020b5c763054d00ee3d28763007605ac3d78d0080771e943b183470f7a00ec3b184868f7b12342e5c30920f905ae2468073091a08944938929126a05ac2e589588f4b0a7461289951242172e4948935091a089449385910ec6047c2a8892f154e24aa2aacb5d12410c261848224898b00f407c80d68743179c0ad803e86cf001c1d0434789ca283a184c0fd1332440c686410588d6299c46988291d82123c3b486a3068e04143ee87d90f7a0bb42e542a992a61d7c4ba423391c621ac44b81930d5e2ae20b5c7530a8e1c1c6b2848d08d6142c3b1859102d623e44aa8913088a2d74009888b11122f7407d83a282d716442a3875308d61afc553877911de242447188e110d6225c414848f0922064c35686af00be08ca050c93312960aa44f98a4912420c244758923025224d448f82f70f4a155449388d5072a05ac27084c5041224b43268665120a24ac0098e4716b6238c1b1836706d6134403c80a091ab23ac49a891f05ee24943af8e39156e24ac47288d5120927ce3a2893285530aa4499494b929624ca451c0e705951fee515891913a50ede4518b8d16c219c41db478d82922a8a0a7cccd10ce1ad452f8e7681430a4c40088170142028c5a8805f029e33da278c4f1151d191e0bc81ae84b704a437189f31452096a25ec013097916663ce8a7e861700c418585f486730ce430e457b8fca1abc3ec45258cca1bb46668c5b0b3111360878a7885030a040d28f6b0a4a191a1acc349006d06ce00389268103004c0d981d501010d4668e8e76842b15ec608856913ee3e9c0f341d58ff61fa2091c01905360d640158f0906a2074c0ce89b70245074e0e9821503a90d661ac844d078d04f664c8277043a04f406542ab8f3a0a94155878c95971b144e944e99ac613a4769801f0226023a564c7410c3d1b7e3d486de8fb720cc3ed4abb82b62dd255ac20901ee1b7a54bcb65123d1d4644b8ad10ea11e3648f8c9115d61e32155c30720ee3ccc0a382aa85770aec5404903960a240a38fc71f16c528a601a803104391f2e8588ef08103056c14984bd01020292213ccc50e2d09b63e58920828b09b40a2425b8f3a28a412d84270e2d0f4e54b83d2951f0d7455a8d590cfa36fc2568a8f017911de23b8357159111de23c8477159114ae0ac81530a552ace2e68e84955b11e46bf45af805216ba54eca65056d1fb626e87ec952f21044e94a6581c211e419fc1ab067d29362678de91b2502f605e801a8cbf2414490865f125d28ce0c68a649407367438d49ff86c603fa4f6ceaf0c49272e3f28d2c93572ba450f89a19e6a00da4c7c879051526361ae88f31aa9262e6be89349313054c126498782b60a5c54b873c930b1ad406a823c93032a3c781495d84d6257401b495f806209ac4aec3050be9251e1828db890371aac35487d88ba7265c4be8f010b1a001c4c54429810a133a06cc0d90fb1105e21485d281f720a446982af0d461da428a85130d5e1ab407d8331082e008c40d491d87b61a6248dc92508e2249a481cce90cfe2e2a480c925124e3b3449048ff86da28320a2c28b028a0a1a47ecf8113b523ee7a78286918b251c49d83bb127122ce53c84d0916323143b448ab909e0dda44ec9890a8e25aa44dc90d0cba25ea448c6691539221e1c282030cce1bdc323864113b1019e1c286751396019a442c297138d120e14d84828e67116c399486d96a22a1c46388a490bf13646ba48599cce1cc2429c7991ee921364fe919d2319211e3908632906f2fcc494482d9052365206ec1f303d6039c06e83db00552076019827c9037217c1e947f38a260f245d547ed993a41623f1cce316c51e8e3cd83b31991108e3d08abd18061ba4211479f951e2aea3c8c00f00551d3651a89f68e2b20b443c470990f20d4430844f58cf2187a089c47909ea33ec5b8813d02251b7e66780728ca7164458e45f998c6222a2dac213181d036e1c5864b099a036c268452d8caa1cd2292c2b7067a0cdc5c44523931238644b542ff8f421b7417f45218dba1a6a233c54d0e7511961358803229207ac29283e30a460b42179c43f0b1e1792116c5931155076646587cf1532092c10f82f30d7a076411642eb81160a3c60c81ad05d600da180d193180e0a22175c4e316c61bf20c5c00d08cd058610c81190055047e7bf80fd08c901ce13d907f1ac609ec33e83a1044a03f42fc82eb1872332403989fd1066062c757835b16721a6c015852d0a420ea4378811f141e058418043a18cfa187c1d0861c88ab261c2a3896884a7116412943c39cda00d472243a190660d6c1a9846684f724d41d085b508aa358c5af84e50cfa175c68b894b00362f8c49483c312d625a448589670dbe225c13d43c3920a19f44a585d703fa345c2728b5f00362f8c4948709112e24b4497892b04f709ac30986530c620d8c44884d3078a0f0c13d844d13ee2ef2384c88b11c61c243bc85910dbe261a384c8f917b2261236fc8e317a6249a22ac9350cfa0e842eb8d1703fa252c6b184551252248c29e89268baf187c419861d170a1a7a2e7cb49068a17946e68d6a88ab32840e2801b12521de4501877911c6) (q (ReplayFast.packedGroup 6 0x1f643dd84390eca1d9c4068863064e0534092815d044e2f2404d8a270a8e06d4208843d1ad625444b985bb09be18220dac1b50fc9089e4318dad082606d611381b5088d026e14a824f114a232c3e788c7115e197408182330ece0c9c09286ad150e1abc3dd880d10fa05740a687650d4611543ec8db7117e2b3c3b18bc9144e09b40e28961096212d4208809b0fca089c5a8426d88720bc4157853b0b76182482e84df0912253421e801314321f92081c2e1020508ce14a88a50d5a093c46587cf046604943b38326846708ac1788295046615ec4b18763055e108436086c5083e1aec2448a270776115482e85bb12e508ce14a88a5117e2b3c32e8763055e151c35786a30fb21eec22a87e5081a13ec210841f0912289c82e85bb038a12c44b041b58532344a0ccc54d0a962c2c35f88e311c2225c412832f03261abc3ec80d1103e1ed41338cd30ece077a0c5cb3908fe2d8c87d416b810a1352091c123009a00da0aac9f7029f1dcc3e3861e823f243c082c48316c503ee464888f117e297c4dc40f98b12129c25484090b0a044450840d789da3b4c09486df1495032e0f98c3118e2062a060ca2b1b4a1f9203acedb0181017e0b18087019500ee07c892700ea00ec094893500be199433b80d712422494497875f1255035e03a805f0cee00ec0a582dd0cfe199432680f9124e04a449a8921120a23ac497892b1a3a08cc6f18a9680bf03e4493854700ea00ec09489350ec6017c27082dd14762fbc7698291120a24bc1278b65123e34fc67f82f71c49017e01d89d101f2249c02f854700762adc3d4892f00ea04a449a8921124a1d7c2d0892b10b62cdc135891e80bf03e4493854708d601d43b1848d007604a408f893511762484482892511d6004c2d0834f0afe216c07d805f01ae219c77e40d78b42297c405883b0ff6145440480d681f7168423588ff141a12444958363029d03e603a8763091a00ec094811f126a089407e83090cca247c07c8cff13a203ec31081ab0c3a2dec19b8ccd0d6a2414490892d124a23ac17b8de315b211a41a788e311d215643558ad10f9e381c0aa40fb80761234112866513a201d407c80fd123e04a449a8a3b0c3e24bc475818704da241207cc03b165612342e58075891a00ec09484f71b36308c039403d8bca118c21c8b411ad500ee01d803d00ea0a7c07c80fb0f122e5a07dc03d00ea00ec07c80fb053e04141358a050601041603a803d007604140778837000e249c3a989290aa205ac552846b11a2202c3f9416b998e00ea082c03d033201d207dc0ef053e1e145d98cb50c7a40c207cc03d007603e437186ed20f903e601e803b01f63d3c555803b007a1e7407c40fb8f2a00ea03ac03d007601d407d8fe9193903ee01d803d00ea041407d8794820b1bdc37c902d1e9e00dc60c864116c639344ad84d481f73d3c43f838d16c6412426a40f9800e149483e40759252154401d803d00ea001c4938e1905a603e4552829d088236ca03ac8d9111e123401d803d106e001c49389290aa21d8c231866500ea0e6436b850117d224ba03ac03b1252154446c888f106e001c493875308d6234440585130bca103c46b886b091e0cb41f784490e0e0e8201ec16b007a1d0c39f803b00ea03ec003892708d624a42a880f91d66235a07cc0071c322a94169826b060e130c50a403d807601d407d848d02d614041cc8837000e249c4948551020a0a741b3803d000e2a94155907c807b1d4c235855111ae23444358ad110161244247892b125a144c28a803d07de0cb41a6861301f232e4422872d100e099447589251c9e035a082c07501f612340b585010cfa1d2207dc16b09fa248403a88370076001c493892901f60a9c2a888ad16b903ee03a88370076001c493875308d624a42a882d301f61e744978b5d0aaa222207dc16b09fa01d441b803b000e249c3a9846b125215442468763211a24bc5ae888b11122b4444b81b501f62adc1068d6b1aca04145fa8976854f0a7c364892e82d70a9c03a816b007620dc003892708d624a42a885cf11120e822e7c2d3000e249c3a98555905214540678a1519fd0e8641b89290aa224bc5ae8b4f0bd22482153c16b007601d400389271c3223644478929106e15444978b5d11ae2b444358925124219f42e7416b80760aac03a803b0f3a33fc41b8007124e24a456d816a80eb13a41d0803b054e01d40f4836720f907a613581e880eb0a7403a8b64854f24a41d084af0076001c2a88aa511b2223c49782a7053a309457e42a7925200ec003891f124e0a9c1b38f4a874312bc01d8007124e24a4814879d18023404155891f054f24144908cff0aa22a9446b88d911b6200444787cf02d608b42c7808111d505ae3a985511a722dd201dc929126a05ac493803b0ec6123408f82a70aa2164442d891f0e0e121c47088e7111e0e82243c26b0efa1de417886b51eaa323484587310d36273c02c81f100aa1f02153c03b0cd624a42a8893502d6249c2c8885b123e09ac2358763091a047c59b82a70d6a1bea153c03b0cd6123407f8f5f0356187419b83a71406063c46e416b925224d42a8848d044a03f448f80010d862b6201dc9290ec6123408f8551007620dc0b58225124e0714243855511c20a9c469882904d61da428a82d31be5155601d883702d6123449a8763023e34743bc44879252) (ReplayFast.packedGroup 6 0x23ac00389271caa21d444c885706da056c3e8893301ee1e5c6b2891700260e8c4818ba9042e2daa065c007124e163401e891f0ec2032c49982d90a8221cc55d88ee8197001c493879712421634657887281270204497808f800e249c495801f0142023c08980cb0f2e24cc4828929124223ac2a080f4811f001c04080a1011e024c06bc797014200f445b40cb88ee29d2040c92b01ee24cc040803d123e136c2ee80a10001020601d84af014200f448f8965121608944a6887d0cb22a2446b88d911b620045ee888f0f9e023c4788293002610ec09880808143028401d89230e963b5427680d7019624bc482865f025211ec6a7855f187205a4398817d07f104a61278129126a12bc01e891f01420b6417b8755124e246c2d08e3911d21f3c18f82911ab63474495819915b1032e06b8925029622ec3a5814b007a247c0948935014233fc482892111d624bc32f8013049e0bdc18f8839106a205c52f8b511bc6064435a8bc11a3902d60bd8450812724cc157803b016a259a02bc1eb05920b344fa914913c60cf445940518d32273c1ed88cf005501264908bb9120900f62f7803d0942024c0248051060e04a401e826b042a16bc0658057028e28540d481110011051e08e82ee819730c40f98a36812701241838b230126032c250803c812700f413585c500920144183826b00ae024c147804b03021f0408781a90011024e0248b2300a20c1c01e826b01fa3bbc14f8589028e2fdc0494147977e051c50540fd82fe0f5c0c04057809204a4183803d04d630640d58ef71dde3eac13b840d01c605ec5644049807a09ac2e28049126603dc01e826b001a0854398847901fa13c40f481f313de015c34d41e9926603dc05090ba81fb2eb43328a9c80e71dfc58e40498ec600f41dc876300e603f401e804904f21ebc55b8f0b126a249c67885910a821d8c3d78cc10972239c4478fd30ec624d44938d6519e2164425c88e3112e1ebc6608b2f06c607a423c84db09a201e413d41e98ec624d44938d6519e2164425c88e3112e2cbc2e886a30a490126039803d03d2012449441e98cee2702024c935124e164433b80fd007a012414e8a7703d1012601e867704de03f40fe8049064201e412e827b91c6200448288eb097a248212ec935124e164407e8759090d07f607e8935124e16440f4c9270eb224ac2438a45120103f601e8665175a299465b4073807a13b43b18d9b077241f202bc2b90e0501461838599055500f60e2803d01fa249c3b180f7014207a412e874500ae25941ca8051132224d403982a880af07a412e874501ee1d8c050805703fa03f41358347160e0c2c4b080fd0ec6028465580f7007a24d416e827b0ef2259c4a6875111c50d1e0f4825d0e8a03dc3b180a100ae07f401e80fd124e14f41ca8051126a32843bc8073068d0e5612e81e90ec6028407e826b072a12fc185c797060e1e3c1d0830b17650e863cb80e2872b03f458342b986060e8212ec1e90ec6028401e80fd04d62c1c48185d70e621d043328c1d051601541a0833b1aa907a63b180a1007a03f427481e90bae19f41ca41e983d2287402841e9956a07a205ac90b12d625944a680f511e1020e2c88aa71241003e00782ce807b071410481c50ec602843b580fd0eda3b4c39f826b010600f43988b07185e015201ec1c50ec602843b58555164603f401e876d1da61cfc14e826b0169020e0e2876301421dac2aa8b2301fa00f43b68ed30e7e03dc227829d04d6140404180b585120ae430e408384d602d412e819d0105155614e80fd124e09ac4ca81a5144a2e4c77782f100f224d44e184bf12c110de6d287fa838b24cc01d8922807b249c49a87590ec603dc05085831da6082433f8b07194217440e28b1d0aaa248c473888f11c220a44718ad110d6113c49387590a7a24bc28a8513091e17941a380cf07920d1421c8d6112ba00f41d884368aab1d8c0508928897f00ec499848d05b9016e338805a85bb09ac07b86650e622cdc13d82dd160e12fa028c0f70f2e0142292c36321323f944bd442f8d3e1a6c217827c89fb17942588411148d13de34d8ba70d323514830447388e60112270c19702e200141e8431d8362195c1518cb3164d080617b8e89063a20243dd82011aa1130e17b8a510bbe31120dec65d037912ce25989d2895318cc31b861506e9122606e869888c722fc52f88c711321afc3c0886f0ef20bc403c872116260a3210ac57d04291156714861e889b043c004430b82860c2a220c6bf117e297c463889923721102082c1050fe9110635f881906da2b1c40a8636887b1f943e9886488430ff42ae441f8d0228ca207c45b0f422772206c26b04fa0f5e22682d081bb07c40f580dd006e0f5c72b8790824713cc343812287df17043d943a184d608ec11f8349059211341474021804205721b3c739117e1d3c41d89fb13cd09c61388dd2869f2d8c26a434d943e3d7a184c65516d50c0635e89d282032304414875d0a8233bc08042a79dee1e5434d82c308f21a6c34c8fa303063b641ab805309a90a6625384a300de0d7c05f426d8d0a3b9a119cf73142d089e5818c03006e327482341b58dc6198c38b4125863e0494193410394b2258204dc295114a093c46587cf0c760a5412788a511961f3c081865d118e22bc3568a87117e2b3c43e8763055e14ec11986af1b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x148400380710cf2187c1e1861c80e31b7434c85211a8a01c432686dd0d32031c0418d45008e0f2429090610f3220dc0408007124e1cd446088bf11a620a456780cb0a2611c4737897e8197001c493852908e2459c2a089911502254a02cca13191a07c401b8b63193a0162063c6dd018e1e5418386dd018e1e5479086990a4239b430f862511ba19e41539102818f1b7434c8521000e32742e689eb1c8a031c33c861c818f351438d867b1169026e2a08928810703fc331807480b30f84215816a808f00744984035860e09ac023828f006a06046d98a15046e02d439886250676016201ac26b060e011c147803502fe08dc16085f4806b031c02380d7006a09ac183828f0c7a06b40414035803a011c063826b060e035c0e382d1021e0b4c1448291051e24cc00381a90d16032c07881af00b200d411f8f9114161ecc2f989f10135035e063826b060e0b4408782d3008e0a24148828f032224cc003808101ae159c0d2819d03520bbc04180f1006e1ad421a843300b2135406c841f003a360439c88c71132402c06d89a7133e0c244bd40db8d46196c3e5899c81b3001c06c87391182234c3b481670a45035e063826b060e0b4400380db0352032c06b409b8136036206dc26b060e011c60c80d78fb6187a063c26b060e0b44023828f1266001c06380db01c6035c64e800d183205e40658e290c4e00cc3f184d5099e0ea41c840e3808e09ac0258b6881b7108c1358307051e036c06b823f1452282a06dc26b060e0b44147800702f2032c0a1845481af06bc37180ff141610c47f38036818f00740878423019e0b4c135830705120a3c00380810ace06940e3829b033a070431382ef068a031c06b80e1083e141c07c40d7800e249c3ba89830a361da446b88d110d6202c2478cab0a29031e64e8b63099e282c26a83a90dd22afa023c30704d6001c02383d70591011e00e8047060e09ac00380d7006a08ec11b822f14163bbc06382cb01b62af451490dd098e132c0458c7105460fac33d834306a6338206dc01d04d6001c183804701ae08ec5c08237018e0b2c1698eef0522282c2c581e300f224cc3ba80810f6617cc2fb85bb01b60a6c20282851ca22a3428d8739118222fc4698acf0ed212d408140db803a0a4400380a1136e05a4142809b81021ce446088d30ed2026c29140c7800e09ac183804701ae08ec50580c71d4e28a2063c047000e29e40889095019e09ac18380d7046e3bbc148823b1702282c2c58933124e1dd404084230bee16ec0b48ff10a36036439c88c11052145444e809b8136031a06bc5f503ee009453c4047860e09ac00380d703da011a06bd06b0195011e0eb8047084641fa023c01d01ae282c0718047012200dc37487b281b300746c040479266035c505826b000e0c1c07e8eef052205b403c8081008e1ce446088bf11a61f9c56780db12f214a406c40db8d6a01e40038927194e38d44c980d90a1a1a5430986a313221b8c0df40d980f2001c3b486a305a606fc50a86e9027e00da023c01d000e249c4d4897d193e174c4cb8471194e21c456888290a2a144c355869110562f6c02383ca81af00741358007060e03f4777829100f2162c64e8931000e249c39c88bf159e329c49240cb8592113416840a78116028600e82a2810302044938753126502764fa88a28127122434d408f860e3794041c01d0f1e0fbc3ca408192661d3c5d1407d80321a1c14d800708b613e42e0805f0c1e181c1e381170812048c2c3405b834a03cc520403d929e1ce201dcc2b124d0076050803d123e020403e84e51846000400e848d00b6089401d80d7126501f600e8113091a016c11289270a7a00f448f8761010201f449580a70106023c49a407d8102007401d82091265016e04080ef132a007402d803b126601f43328137124e24bc089853d0cca2484482888d11d5007649180931256020403e80ef003a006c1db84790226032c10b809c819711e426d8731056e0e2c06d828309a1029e03e892e812718a4491808109b6028401e891f1da6333c049800081030204491803b1266052c0508837124a02044918113007a247c49a875b05ee3114000851f11c6239c1b18ad1111e3024495822515f2249c6b0853d2109020603e8113014202047f1801d014e249449788371242194422280cb126a347418c40cb822601f44978445124a028441b8007124e246c0f982bb1266056c3cb889311d5029e040892b003b3f8c053801d053a01f4339823481030204065826f198204c400389270f2e24ac49980a1106e01f4497892502261504439867d1241032e0988081199e03d2040c131175a1994065879701021bb432180751755032e24c8746813b241449088eb125e08a40244081a0fe01f60e2807d01021e743358fdd19fa40a40cc4081807a247c050800100fa19ac140407d81ee071404080cb04da028449a803d126633fc48f875502261a3c7f184db106e24ac4758921124a262c17b815b15aa0db447088e70fa21cac23a848511a62094447807d10f602741588cf301b1032e0508129010307147ee879d0102136c74880ca81031e740e28fdd17d21a1404080cb8226330406541c581ee07120f9c1130a8221cc49741e982b226220ccc66b04b5052e00380d682630284094c03d1e7d044e050892881eb028449480cb9256249405080cb1242) (ReplayFast.packedGroup 6 0x3c49789bd137e017c4638935113234744238b7880bf001c4938ca5034a0a5c475800f137a24bc00c892b032224a414889bf1182231c45f88c914ce2264567888f13ca38d44968079009e0a241878d6f09e6248c29e8b3d02122b92027c00704d61a042ca4045852e23ac043829120620a34022892b060a262c4718a99035a24ac14b88eb001e07ba022c4af052e23ac0438ca5052206945c99031051a1cbc079893505e205040a48ead0cd20d8c03a89af008714e449340178caa14b41b688bf159e350c02286d30daa0752007cca50d0e013400c892b0522013c007801700be116c63487a7155200da00bc291194a013c495800f002e24d4034811f124a24a45f980190d0e247c4c5875b05ee238c4738ad1111e2e9c491851f179e0d8c03c83c510d210e461440178d0e013400c8461023e04f463d400f801e214c49a400f89ce2494279892308d213e44948837012a1c1c1cc8ca50eea005c49685d9186631fc669883d11c6239c021886b15a2223c6b5855306e2003c48f82650f721ed43fc87f100fe019470f89bb0926153c224400f86e2098c343804d054a09a40b6861d17f6187c1a989f7076a02d40074017994a0a4400b806980321a1c30f861d17f606241a989f7076a26dc3b98069022e030a00bc77509ce2494279892308d213e449488370d0e247c4c5875b05ee238c28f8ad115322f3c39a80790c5a18ac30f878317f616540c4801704c60ed4034884c809f24cc0308071126a013c27c84e709e624a404fc0b11249013e068806100e224d4652804f123e027c4c582f7124e162c71c8877124a041449440d180c201c449a8933194a1a1c02680d11252047c4928ba701630c54491404f80c201c449a89330102329400c86870522013c494811f124a04f45f98315165a2abc49186b506260c5c5ba809b06f2249a027c06100e224d46528687009a0064148808300be116c63480b1124a00dc672837b085610c40858a2d05e2013c71c88df124d027e0308007194a1a1c0268019052203a44c5858b013e20dc02f8365006d03a64998081194a238406888d312523d0c2a880e882630694079860d03a638ac60d410d8162329414b88eb00c2020c4928933010224ac003892700e21704505891b137a1e5467f82f1026213e4086413199fe247c49789211b12129446088d3104a22c42878135056504365ce891f11623d4c07440d18162329414b88eb00c224ac14888e311c223a44358a9911a61f3c2968921003213e402f803701a201c47c440e98a761e7c49140d188a60a5c47584f9194a00640308083124a24cc14889350d02326407483c5068a0dec21580d1145a26dc064805d00d62a2c491410b90f20a4464689b7019201ac2f140d1923e33fc69f82f70a76181c3048131029a1c6c12283228163329414b88eb12560a4400580b111c62a642968921003213e4340805f082e00da005c06112660a5c4758291000e249c03889e9125e0c3c0438ed705121cbc1358879123e002c012810d20063e2c49188c111a63d4a058c6b5194a0a5c47580610106249404089350ef61de46f18e7705e2162c48f892718ae00dc1f1846517ce448a041c08b09062d8c3fa89c9181a068481f817f0472090443c833d0d4101864998081052e23ac4958ca5052224b403089270162042c045848316c61fd42c585bb181a24d475581a1207e3ca451c817f05e2247c67f88e104c62b6441280830e4902c6030892712660a5c475892b194a02c4755803501b223042968921023e066449240b180c2249c04d8929125a24cc14b88eb12563294068893517a6164447380b1111e0c6c2f340d1924e026c4968081006a036443888c101a2047c0d6c52d124103467a188d11016247c49489270c26249448d88371ca6229c28a837104ca1aa435580d08333026c49480811d5600d406c8cff10e229ec3168e528217018448d8925124e24ac496861301020a5c4758ca50362042c7558e7d0d9a1b2c01a891f00fa248432a852d06da37c446388bf04ca226456786351502168c40940619266018483e410b924a24cc14b88eb12563294493891b021624d401a8cff0332225444c88d3118e386483f852d0352248a0ccc29711d6042c49a892d0612248483f807d8d0e01343d0807c821724b43098e770b42238c7898ad11242006427c8c4906c61fac83e4061925a24cc040829711d624ac6528007126a3aac0cc8925035a0184490830914b614b2030c061003231a422d84f91d260f1c2d9842b0866339440185350c12042c7fd41ad924a24a46b4831511c6248c44b830903532e9c49041998116120c5b18e27023e248432a8735118e22fc44c8a5f18822cba0bfc08b05360a2a0b5c64f0c6503f604089b101fa2de44d1401d803a0c720b3c01d1461052e00e88c480c300740304143803a421a09bc01d1f8104c600e87aa825300744cb4123803a1ec2089c01d0a05044600e89a8820700743d640fd803a26d207cc01d0f6503de00e850681eb00744be40f1803a1422077c01d12d9038e00e868a81bb3b6434c409b813624ca06dca6b01b3234c003892719fe295c49440d787020df47a7913e81972ba401b40c78d0e006427c8e9281071444158407185fe01c418380710a421b74646869901ba020c30e86250cf6086a041c0710dba1a640038e45085a282a038c6dd0d32)) (q (ReplayFast.packedGroup 6 0x12e03180b1008e24bc03d805d0036241400885db000e21b40c8808b01ae13442698b630096327202ec0110366033402385db000e006434088eb02b61cf445f88c9159e201444780a3014a01e402e809d01a2248c29e8b910b160214267409d8bb6249441b8e531b9a17aa03dc063002206cc0588047019a176c00383b100f61cf400c88c911d62014447815b0146029403c805d013a24940898ae50a76260204ec04703661364491853d1722162c26a80858bc22d8a031c1b30162011c49780cd0bb6001c49580850e7a231c46488cb1132223c3e7807b0d02054427384d911d6248c0ad853d1fda08b45c882f30bda018c2c5843908860f04126836306fa0c941938b6d05e20b5c169892d0f2a247c4f48c3101390546464888f117e2b3c2ed8925106e394c0a8836312460f042798439162a23aa03dc0b1008e24bc2ed80070e7a232c3e788c9111e22fc56788c7150e0e6449581b3120a093c0be8925106e394c71a859f06e2060427988eb02b62a7c4218ae11722055c03d85eb06660b5c67b8541040a0b8a0c0c92508e2176c41b80470e7a232444788bf159e248c089853d1fda2d145d885531106025469e8cea82fb24bc482824f0162011c2ed80070e7a232c3e788c9111e231c45781b3019a1dd427384d9052623ac0508923087e2a7c421822d05e20b5c169891f105e3bbc0c08e4a810b06cc0588047019a176c003892b010a0a3439b892f016224ac46388af150e22641498439077e0d8c1c0837d16da24b44978905049e011c0038905036618946aa8187106609bc0db869b084a06444f4817d1c990a4e4828047125e36dc35a88b91cf90a3649581b30162011c49780cd010a24142ed89252122231c45f88c9115e2b3c4478e5306c60efc21c83ff1b6e2d1473e898d1245021602385db000e24bc0d986811aba0f1c21c84070f3e248c4e3853d02a22324492888f0bda021469c40cd808e0d141ae892308d614f45d840858d02011c2ed80071b5635741e3837d004e101c313879f0312248c5b180851fda017406641019252249441b84710d520402142cc9d012243742668387006d0a0e551834c85031cd44608a6708260fd444187ee84ff0fdc385427d84121db213dcc0d020902e621680b88127323404941318b7204c213cc50b0b0d09de28585808013142c00442758a16122a137c50b07cd09b629b892684d314cc49342639c62249a12ed19d124d096e1ef8926848b15ac493423f8ade249a06fc0df124d0396072892681d703ac49342378a4e249a11ac569124d08ce1ec8926845f15b449342298b8e249a112c5b7124d086e2d98926842f16c449342158aca249a104c563124d07f62b0892683ef157c49341f387c6249a0f8c5c3124d07be1ea892683c70f9449341d787ba249a0eac9fd124d074e2408926838f11ec49341c58ec602043b441c18eb220c2028c47d00a106fe3ac87fa836b1d5c2fe41af87321292020c72f008106b627f8392817313e405c41a18392423a0ccc759086d05fe3cc823281831d64060416d8cf60ed20b3c3f30891023643c808c829b198452941498eb228aa0a0c7590f8504f63cc81b4826b09ac13e413188f229ba08bc4f31101042e333833482131b941c140f58cce09d2074c47d0c310136343804c81a311e442f40c3913603d205ac79b058d02c64de804680eb0cdc1d3406989062d8c4e4405f803219d4098404f9f2e1e340bf40458a5e249a007c535124d001e6528291052e23ac03a8925106e017c0228069124200640038935009e24ac007892f137a34744df8b79186a118c3ad807902ce247c705828c809f19d40988da90a61001e0348921194a0a44003892b01e619d428c8c1a800f01d4003891b124e329414b88eb00d22484492805f106e0a44314800f125e26fc46088bf159e12d403c828b04c6013c428892c80d301d4492805f00d101d614b88eb12523294148808b09062d8c08f892100ea24ac32a80b50322068406886b501623e5c074826b10f2226448f863706c6030c7fe82f71269034665280b5034224840688109126a32743ca4109994a0a5c47589210522022c2418b6300ea24ac05a80d101d222647cb826b123e064432a82f7164e030c06e892c81d3231c29640d1994a0644148829711d6022c2418b6300ea24ac32a82f104fe030c1b1852d118e22fc44c8a5f01a2269449a892d060e24f2068ca730075030e65281a10522022c2418b6300ea24ac26a8c9d223214b449a8a91124d02d61488ca5052e23ac045848316c601d4495892102fe0a341358879016202d426a8a2f0b1614b445f8a5f13160c3481940b585e221e44908291194a0a5c475808b09062d8c03a892b0caa0d8c1c38ed91e9e24d45ad8699125902c61788291194a0a5c475808b09062d8c03a892b0caa1ad480f84d506c610cc2968a5d1e9e22fc3908a6d126901d60d28b93051a21e41c59021203e1352034c929194a0a442578837008a01a44958075117e3624497807f943e035203ac4af194a0a4452f8acf00ea12c425a836300f20a345c9826b1ba23f3c4c54075994a0a44391891b000e24d44c58b0f0ef901a6257852d169a22fc03c8a5f159e0a3454082f10e46246c5578ba280bf12bc41b8ca503220694495805f124219541b68735118e22fc44c8ac080bf32940d2892b03220a5c47584af106e) (q (ReplayFast.packedGroup 6 0x2cc404d4015805a24b402385db000e06cc32d84450e7a231c46488af10ae223c020853f0f922b14076853d02a6056c35380350f76008c35d87d510962ee400a8c4c8083163c2c980470cb61cf446587cf1192223c46388af0d4624cc22280350bda018c63240358d4e1a940ac852b0f760c02016c0470732176c003800b03661a34038892f0cb6111439e88c91196223c3e7802d01f21d8c01a858b17e641741788ea30082248c29e85450bda0564649404180163c84376807108f23bdc020853b0fda2bf2020c69b0ee63c8415e40358bb601c401680f9008e001c497865b0e7a2324447800b0dda1a3431481b30f922b1429d853d02b6248c4758035124a2ab477b84dd0c221a6c4e7818300d500d632d873d1192223c56281530f9214ec22280ed036614fc46587cf117e2b3c46388af0eea394c1b480990db208ac750402d8bb6280400540118a7a011c7f685db124a20dc1dd80970aa60ddc03287f7109d002e49580470366002c3838071125a1d7400880350bb61e84020893300c233fc0258923174e248432a87370e76231c45f88cb0a96153442b8899159e1f3c35581fb0f7621244138863005a23ac02c844b189a01f4009807b13cd01f6309821f20c9016630986cb14a900b6413880d0bb6025402c822102ba00b403dc2510249016602386550c2606cc7b78e83124a11c41b68ac70d9612c42d189d2809724cc67f8047123e06cc2a38e191786235c32b8655153224144908b5700fa23aa020c5ff006b011c4948007036600d43cc8b331662302c08e8739005609dc5fe88bf043205fc5678da71242117472a871d124a1bac64e8c7a806b011c00380db12650046495800b00e200d438380471f5a1e645988fb5000e24a4113853b1246249441b873907760dcc1b6838f11920dc444781670bc9002e03d893320fa010448f807b126602040088929008e24bc49581b3060e09ac04786f313d2002c4e388c111a620a4357804b12462e0c73c80e118621a0c63882ef04de4522025c3070d1a06cc23585471c323b1435682d30fb2285461882ed019e039c28a851706521722020c07b1266011c05881b305b201044918b9d1c310106497807b206a24b40088929013a02ac02089251f52135c51e8b6f0509010603d8933036602c40238011125224bc16c9035125a02740428bc30a9a152c49589c711821abc3f08823118e2264412853b01560a940408041095e11c402c892100960db4563850f17ea1ca40ef4059836613ac1ae88f30e1201640b48625095a27b432389ef072e09bc47d8459017a288a04ec011125224bc03d9035125a011c2ea892b0366162c2dd85bf0bee17cc3c485fb124a05a4025839712420d7447983bf0152006a03dc041002224bc058892b125223dc49681b30f3632a448f876f05a6011c5428bcb1506248c10c853b00f6329414b88eb1d0624947638b1b068a37ec490407b88d61d844e381d91f36230446388cb04ca099c5338829115e22643e789e516da01ec0cb88110f720f3c1b785130a2e04b4409407b849e36dc13f812508220e6c4e54041802224a435a8e7d00821e6c0ed8bca808301042c58e7d002224a4023892f1256021403d89c6810b011c055810c80f7232c3e789330082162c73e892f0d6a004449480470f2a0bc404780ab19fe043454940419cfa1ad40088929125e02c449581b3008201ec49285bb0f2a37b40408933013a2304042892315663d3a04ec047110a424408288ea810b151c235857680f7010473e86b5002224a405880470d36016449187351182299c0d9805d068a2d2429d8547150624ca02ec61d0c4a1a04419405986ba23cc45a40419cfa1ad40088929008e24ac0d989210082016434c8ed90d3616ec15384cd220628845b14041925639f435a80111252248402381b300820166492804b88e206ba020c69b0d3216ec26b879522063e8c1618c8d16d10046023892f016224ac0d985db000e004449084450e7a231c45f88c9115e215c567888f1caa2494020804b0d6a39f402c858b16ba17ac29e815b1246137447540598d361a64153879501e2440c02c8fa2809711146db870b0496012c1b5805d0b261fa43eb806303d2056c1fd83a480c717b477085430499012e222870b0496081c6db83a3073e0fec6c2807a808302c4023892f0bb6001c00889210e7a232444788c710ae22bc22281b3009606c403183a3073e0104103870b07f63614125807b958a17b42c9858f0a86279a020c047125e176c058800700221cf446388991256018c5b6892d0d6a0374020406383660044490892b0162011c49785db000e1cf445f8acf1caa2494464888f118e22bc1b1836b0082111402382070e16092c02e858b0b262e944e989231a1215140f485ec80bb11142f5853f03d1010602581b30022248449580b1008e24bc2ed80070e7a22fc5678e55124a232444786b51cfa1e1c0208625162e06245b184cd0e62162c0298b5d00a23d42025c1b30022248449580b1008e24bc2ed80070e7a22fc5678e55124a231c42b88af088a0a4c02483450d6a39f41cf83630083273c34c910308023ea402087308023011c2ed8007125e02c449581b300c6004403d805d120a093c0258925106e11c439e88c7117e232446588af150e2b3c44787cf037606f47298e35032a18bc6db820b09fa02cc2a1812f1929) (ReplayFast.packedGroup 6 0x1cd445f8a5f03b502be4968735117e297c49782091686162c70282f10d72231c4578b6504d6075482d81ab18320a1c05080b7015e182421c8db7120902760ea80ce802b011c008801480e309ac7d84015802a001c49a8929022e247c07b8117002a043c0388235038e1dcc169811906ba02746d34119838e24d448f82f7125624a400389210caa1cf44c388bf11d6297c4c5858b106e09a402284dd155a325c09f8ed909a5045e00a810f125201c40038035035224ac32a873d117e2b3c72a8fa916c9043e0388015126a048c58286ff0392001c497892b123e0bdc5314071975a045c00a8007126a24a4038891f05ee06543318ae311ba36645d68235038e1dcc05f82190232043c0c087270db609a47398d310c9101c65d6801500e1045e00a8007126a048c58286ff022e0bdc00a8007125229440a14117927e250c4a289370d72196c0c182350ed9000e0018331025503de528887681d31c5439840b983ae09b4039c17d01d63e92035c0e5036612ac251806f01ed00562b98a830029017e4968921124a24ac23885a11fed00f649285a1131500566c880150ae6135c45e40158ae600542758709007a03841ae84ad1a5e017c08b90170056126c22c817904e6462405c902480bf0054275857306ba12b401e80e1093a3bb2020c29b00bd00f63588015808e010439781c701c23ea400a803d126a01cc4718a9900d60a6c0ce818905160a1c0c28087167e08e401b4073893e07c42d081a30d6a1c0434c8d41167500f600a80411f5215cc039806b117e297c01e893480e703840c4849a80d700b4848403d838e16843ac84ef01c2003439780731c7239dc37a82f10d6a192c60c82871f8a401c21880af0c11005602081c7007a1cbc00a40418ae62d9402084ef01d2275414c84a310f201ac037861b06be04dc538818503c24624188816305e901065b28041007b24d401e88bf14be15cc0d181f10ee61ad434c869b1a82084c698864b03bd01060e7857316ca2c1402081e3056d08166f181bd088224ea0e7cb650ae60adc1ab90170956046412481cf0ee107c624f8e770ef607b617b893a8083010402285f7094d07a671c875914c625da0efc93506a224920edc925126a24b472e892e83b329440d14119838e046408781b30955073e0e38269036640e20e1c99b05ee24fa0dec9b305ee25120ddc25f136506de4d98e3912f506ce136869304d106b60d685ad1325050e0a18934835f409460c41ad8b2206820d3c93f0a0a378a0d1c1a312f225ec758893a8347168471c8c45229e39744a2411384b6044a0cdca731c7225d20caca5114e5060e3ac8591179106060158c11093a129a0a1ca73046a1dd40a1417f83e601120bec169191a098a0b4c1e30d310566534804482af06240cf8270821b138c6068b63021a10a20a9d18b17ce00dc0ea8225008904b60f9914917ce04b20a8c6c71595051634c8f5903ae00aa06fc0df04d104f600c868108a613e46308c99188d04b605481d5024b07cc089c21b00890436271847e8203075c02240f981ca09b2078c35b08b2102c119805d04d60b440758263006e17840d38261048503b64fb82ca81cf32fc71f40dd89be035a06dcc19069d03668c98aff0511035e3408af516c6134461790dc81a31fd45d384d713b61bf40b484cd1ec20e4422b8608819f098c13440b38e5e2d8c0f691ad055a022c05940cd80ea2e6a065c6631cb603fc10780750e3502f63318a1f1cb603fc79a8afb21b20e2480240b58cc62e9c5718a9c805300a4012827881670ef405040ad8cc626aa055c5710aea15cc5848a08815307f410a802a814b0f142198e9281470d145cd409d858a12aa04dc04304d2100c123406393ea00dc0f283ab00c5016602c8b008133069451f40978cd21b9c0d182570c921c6c03a861c811f1db43b7822f13ed0216334889e80fb15442ab8b4e80f7074c5b2401581c2126c00681790312028400a40718dfe048c3318a6516c9018e13182d080b3012c3738f34809708a40f88036808301148af826c806b071c5b2402d8336245c3308958802b051402a828a8023002c0088929002a00b401a905317560cf41f082db006d00d6011892f015a00b400880b5125100b6011892f002224a400586f90dda1bdc2e0892d206a1e6c0e1402380161b8c00a86631c6603fa00ac00b002224a400a892f081e00444948015125e1e8400586e30cc603fc0d68793071a3d3a00ac00b002a008c37680d480471c1c83f800b002224a400a86690f3632a43b78c0b15b900564828047194a1c1c0088929001606cc45288c111a600545d68923004624cc83e8f530dda023c48f40238cce1e8a00ac011125221740238905194a229446587cf00161c1c0088929036624cc83e86ed17561a6c4198015039e09ba00ac6ed0e0e16fc80882f120ae023c67f40118016005449080470bb6001c31481b3175a248c2358fed0a7a1ce446088bf1192299c567888f091e008c2f28887124a394c69e832b08220042011c0151242002c4438bf2802b011c2ed80070016005449786e30046162c5f98bd112661ce446080d91426286c33180ca8047011c2ed80070bf20054497802300161b8c0d9802d125a011c2ed80070bca179c21c815b006a24cc39c8101118200fc06c89230cc63bdc17489f4806b002c00a813d125d008e2ed81b30a76)))) (q (q (ReplayFast.packedGroup 6 0xbe148894f194a2e4c043807e8043396c0d286b5051e01e40a040138f4e3eb43b7876d0042302c0098c0e80431e9c3b685b50edd004e10c89ef0d3e12ec137400988b61ccc00c84f901490016075822504d1000e0238003002600240028021125e24d4652892b0d7e07e447640058012000c0098681000a02bc30f80dd029e3abc1be8381181609ba002c0db126a00b41cc8005125500b626f8291129e022c241801900d2041406482a106fa0fe40274005925e193c11e81c9095e176c53189c71792453c09988c7117e162c309889914be04140b58a43000a1a5a010c4df0cce0e140c540098006004c016812700ba41d40048f2116ca1c7c3814009804202dc26f80090ee630c4607857916c6015a004c9f705ce0d6c2128009179900b60178ca5005e000c009807b04d600b449a826b095e0e642ed823d0eb2016c02a89c70c9e298c4638bc909f60bc4099889900ea0644053828e80eb12a442782f90f89016e11e826b134e245c4cf865711da231c45f889914be06ec5eb819105e202cc00e40558eb22674489865d021d00be001801300f609ac0168399005e00164a78935036212bc11e892f0eb224ac4e3864f14c6231c27d82fb05f222643e2884f0952204c002817506ea18c2017c26b1f2e0c0c13d402d8cce0e1459c8b688007011c00a801300aa000c017802d126a347402d402f808e00bc49a823d00b702c457880ba80ab000c0098021194a011a017c2910cce016c65240038006011a016c0750059000e001893480431a0460f81548007004c001802115de00bc02a80750e7222fc52f81e90e0216840f640758cce332430f835b06a63abc76d826e80ab06f408c402f8042000c0098015005a1ce445f8a5f119900b6104802f022e199c664861f017e0d4c757811510f21cc40ea823716720ea403a86088043000c00983990bb609ac05b875900ba1ad40108739117e297c73b877b05e2030c6298681214a009c0aa402194c225ea001c00303b2000c497802d12f224ec35c8020805b000c5778015002600b449785db08d21ce446088c7117e1f9c457889914be0ebc08889d70fca274c43088211082015411e878b1bc6453c85186130c9e3e6c197816b0d4e0f440b981dc80ab24b41cc86b91c0a0bc402a845f0cba093c6db827f088d015633380f301aa3ab404c859b0e6208ec1bf83bd00a900b60e68a510e25000e15280130732176c00a812b025a038c00189790d72030c52881b10d7211ac1cc82a500061d640a489d70ef61de417885a50fd2293c078873912ee230446386130c9e214444c802d0c6503c65b28ead0b3609d41bf805481871d64061890d0e722f2427d824f01ed038e00980e30b061ce445f8a5f0bb2038c10480f0825b004c4d3897b0eae1ce445f8a5f159e04b42d08e7718922c7435a83631d7d04b64d3875700260824071858301e31e2c178811705ca27dc22c835b01e207bc205412b802a248a017c45906b600ba02ecf590d36303c730805c824f004c3338cc90c3e0d6c1a989f702aa27d4419842e800711ac3ac87390b422de446088bf077620a452f83af13c21df44eb8002823329440db40e3822e2ddc6644083929e020c65240d983a6085c26640b384d6022c1509025051d00be0eb840a805b05cc0cb40038f8a000c455402194a2378a009c047126a00b400a892f02320bc417b8013004224dc6c488bf14be02ec35a86bf0d321a6c4a091030c0a22d2010c013005a0464178826b16ca1c7c5b180b3006e323406c9074802700b408c82f905ee0bec497868d0bb600543b181271182231c45f88cb105222bc5438a5f159e1f3c0959009127624dc3268e990fbe1fa4017880f149e22840968e77022e0b4c0098629040a06c407140138c9a25043348907052a093c0b7827f064e1acc0098020825b1ad435f86990d3625048818d410c9618941088d308257005417c82f705f602dc0958e77124904ae05b868d0d6a1afc3628151191a1a647ac88412206303c312861d0ee6063c4fb866907da24744bb80390381036637886ef01b200dc17580a101222c42057c2170412074c057826916de1cc40f190f6823324bc0168015023204ac4718a99024d04ae6f1877b0eb202dc35b41279b12248208cc6b50d321a6c8818625042205ec68e8b9f031d04462d589e1188a1ada05bc12d0412045c0a981d713ed00b62ed8015005a072405b8111135a255c4d3894312d2453c32d8d89211222fc4658a5f0f9e1dec4eb8a95130a245414a824f20ae0c946f782d5024e279c3ef834b0502203c0a6815c816f02dc49a411784121dca06dc66901aa18141208098816f011c49780b7005a24bc39a88bf14be033e09c8e04805b00b402340af842e08240e98044805b24b449a80af005a24bc0578015124624846c488bf14be2d0c2c580cf01b63294082894e81b7362445f8a5f01b636244608a67117e297c5a185a508d6381409986b9118e22bc35288990eae1a9c4eb81b512561f648588b6d10a215240b98813073636da087c8a5049e13ec31f80f7918e22fc2d388af14be09fc6db89d7139500b6016871120b62f5206dc26b0eae2d945b4905b035603dc32586b50ef618fc178858b01b6029e053828681ef0e3426481ae819f08240e982bf04d102be0238935015e24bc05bc65b124102be39a88c7113202dc0578b4a816f) (ReplayFast.packedGroup 6 0x448f81250e7222fc4948a5f007203dc4958123020603c432b87df0ffa2e9c0938acf12ae25e41b6859708e5049e6b489248073024c01c80e11aee032a092c0d900023b3c48f403989ee1ad4051858b0b2201cc01c8e78824724546b4890c81b3024c06c8935011e24a44928c5f0d6a13dc7aa411d9252023c48f8cff098640aa06cc67b08f2216202fc70f0c11013e0e381f7008b0014039812506b100ee26b847903ee085c06c87f5008a017c76c4029809e00ea001c003005103f600180fc80c3000c03041198006051a08bc04f040103ee02780fa822b013c40c4111809e2f12087c04f15a5041e0278e00820b013c5214103809e3ba2080c04f153503de0278ade81e3013c4e640ef809e2782076c04f13ad038e02783ae81bb013c4fc40db809e2152069c04f0e75033e001907e8197013c3bf40c9809e3142061c003212502fe0278bc8817b013c6fe40b9809e3b1205bc04f107902ce027869c815f000c63940a7809e1052052c04f14c5028e02787788133013c3bd40938006040a047c00312650236001896e8117000c4bf4087809e1a52042c0031291020602581f3008501fe0278737117e297c06087d905c2119a03ac6db08b619b425b40718c2e36dc0cb40698a76151c10b817700bd019602785ab211204bc5a6405f83a6085c26f845b0c122bb4134405d809e1ce445f8acf14be2a6c1b3405b842e074c3fa40558d1219b46918a1f02bd013e00180808077165c1dd873906c622fc5b38642805b074c025802c8073078c021402d82fe09a40758036802b248c2348924802711ac62a40098262135c23c8b8d1499000e0088015000600b4004803b002604a4077853d126a1d642c8804f0eb2164443b8039123d013e23588e311c221ac414848f0a260d141e4861d0cf6355201cc7790efa1ad4178804f00b9004e0018007007600b400480150e722304533801312e2266c235853d091e0d1430e86250cf219ec41990e91aaa016c4f7870d0e9a04d2009c0150006001c39c88bf14be00ec01680090d1a1c1c3ac80550b2229cc3bc82f10d6a013c02e80130a7a00e202ec26b012603b2027cbfb18b619ec02d40398b2211ac3ac88c1117e232407d8a671052297c20d888f0072123c28989191b4a0cb41e9403b801200b4001801500ba3cfc02f803b00ba19ec57a90090c3e18740ea8bfb1d5e06341a9816d03e608fc12e8773009e0584046821c80bf017443c816903c61b8434f8eaf057a371430f405d80e6017411781d701722f9c0ea405d869209ac4fb8aa105960b3c0ea830503d600dc01581f3047e03e2027c05d04d208fc01540098012011a01cc54f0275002649a805f009e00b40018015002600e429e800908d6230445f8a6714be123c05181ac8073000c004800300be070c49f8993009e0054009846b005a230445f8a6714be06b46f18149033623743318b9b0d6a37fc0c383451562191410182e90fe2123c2498911032206ac4a980390a9206e4032401392ca24e4009887680bf24d4152804f005a1c1c001807f00e20154034899d002614f42c8875914e606640a4880900be222446085e7062e1ce202fc46b14ce017a034c53d0b2211ac3ac806911c62384473886b153220a4447848f00ea1cd2034c53d0b221d643bc89190d9e052403489d30e723fb440488c1098a20b2038c00300e224a203fc04f0eb2000c00a89650b2201c46f580130ef101c602785910eb209ac0168003002a198c5cd80070e7222fc52f8a730ef20bc435a8f350195013e496802d009e184c0388085125501c60388003000e1ce445f8a5f126a24a45f98d7c80e301ec0278613005a24ac03888dc809f24d4095802d00061d5c03f8085000e1ce446088c7117e226452f807b0342162c0438001120e24fc0fa894101a616743bd865705e2064c4e687e70eae274c3f48841149e11b47c1804e810f074c016867b007621e430e8355067205b411f8044810b074c01d80ad10f208a40488a7c80ff000c03f80070e7222fc52f8837186624aa03fc757005a000c00a88dd000e1ce445f8a5f00e220dc3bc8c45029601e635a89fe80e32e6c3318b6503aa06ac0e8817b1672191405e8c1300e101d628985e5065a0f341ce816680d314f423587590ef21df40a48c450d9e0c5c0df85e71012222c444886b00bf20a424884c51b29013e3ab81d314ba42c41b184e1009e135202ec22f020100b60238003024600b402f86b5118619340038737117e297c49a89290306378c02e405f8eda1dbc08e869b0d32084c51a802a80b71a6c34c883322061892016c047005a000c004402d917e297c0018935005a08f40918de300aa016c02ec08f123d016e3ac865280ab000c494402d80060024497802d000624d445f8a5f034e033c0168003024624d48a7894314e61db4117823f00560214000402d8006048c49a8007011e1ce449788bf14be24b45e389288027238c54c8009800e1ce2001c047000600243d3801304f9002649a80030f4e09f402a8fad0012017402d873919ea24ac016810680b722fc52f81a10b16016c4a086550cae24dc483845b0e66137c08287050c01017639a88bf14be247c02dceab1bc5013e045801c8013013c4718a990e6a1ce467a864d129e002402f4057852a368202ac7a70cc60ecc5cd404d809a09ea027c1a10b4225e449d915112ed)) (q (ReplayFast.packedGroup 6 0x2ac400ec6b5140e026200dc45b09be0e140339012803316f4018866300aa138c0b18089021a416c30f801f02f203147af88a90236017c30540138cc62ba450f803713b208c433180cd0e35003e23c84d70dfa198c57481e516d2198c57481e5143e135c23f847907f2014c47e89db099e17c45014003808e00140018013126a24ac490800f1249004e001800507322e9c0098935011e24ac49189250a8e16844fd8f8d071e0eec17c82fb0035003633c845b09f200fc4ef8019053610cc1298ce50056059409e4003926a0014001800d011e24ac49089230caa151c39c854501a622fc16f8a5f00710036016801d0001000e000802d001a001401d8003014200c404883051961000e26f8ba70cf2116c2de81630112379c30484d300060464019881d075a20cc311403b89be09ac37e8091060a14745b1403384a63414062402d926a0034002802d011e24ac49086550e6e230445f88d314be03c401989231c32151416f807e80671cdc46388991256000423c80331d5624b405f8b2f0b160d8c05580d08067135c23c8fa50066323447e8a7100a201b201cc0f100fd00ce7d28f58805b00341528005174e023c49589230a8e11ac01689050cae015c06988c1117e0b7c1708a671052297c0788da5029201fc4e983fb07e2202405e8494805b00140008ba7124611ac495808f005a24b401988eb0ab62d5c45f8a5f01e2030440d4033809a0002016c4df0cf2116c27a8fa51ff21a6438d80370856072c1e2401d88f2135c37e400d808e023c006853b0f6e34fa00dc0b706e212ca007c6550f9a3b32006c00d000a1c1c49a808f1256247c490865505ee1cdc5e188bf119603242a58038801b1c1c5d3800d126a00ec48f400d80022e9c22d800509be24d4047891f124633fc2a382f710b600340874005800a011a006c58b11e900160068663000200b4025801d008a0894075800f00b2001402181f714d1003e07582250066116c39c88c111a6003c29d81fd0152023c0e282d303ce0754021804f003601d407a83e8809f198c12c818d17ca2fc4313400f81d608943318005001e07541a08bfb048e055c03a4045803a012c3318a1f008a016402781f7015201ac042803680b3198c031404f808a287c037866308ae086c0ac82691b320394501802a808b287c331845b009e01a4022404f821201ca022c45b143e198c022801b01ea2fec0408a030056039407c805904d101165d6804f1f42086c089819f013900760258663003a011411280eb010e018c5348042810f058c075822508b613e4085860913ea251c0544045803a287c022806b00dd021612a87190c061c6a039c1e503a901be50f8663134101ae025866308ae086c031815900d3280c0544063867e0752022c45b09f2042c022405984360fa2022c1090089013e04b80368097198c10b81d315d2016402280eb000a026c10a86db02890116331828300c500b649a800d0002176c383808f123e00b417b803b091a1ce446088cb0192234c3e78d3f1d46108201dc2f7124a023c49189fb0e72230445f88cb0192299c46987cf00763a8c69d403b959e297c04786ab124a248c00a89fb01c60444080836719861b4463b402d811e247c2ed84af0e7222fc4658a5f0f9e02b40908cff01760bdc18f8223020d00766cc81c703ee13bc25388dd0ffe01bc260400d808e24d4016800d0002248c047892b003a249400a8739118222fc4658a6711a6297c56787cf02220404078836703fe02a43558ea3125a0bc4039804b00890076495800d124600b4000803b1eaa24b439c861303a6085c257808f0bb6230446388bf11a61f9c44c8a5f017203c404c80a305e20bec13587f50fde007420c841d010e18e40fd81710f7d012e5e681d4807f116c063403b80e6085c0e982690086085405481e3028a07ac4fa8dbb1f4900b649a8047005a003404789231256247c492801505ee1ce406488bf1196297c3e782fd1d460172016c00d0e0e023c01689231256247c49082f70caa1ce40648bc3117e232c2ac803994be1f3c7518e471a7500b600084df08b6085c0068cff124624ac48f82f7005a3d544968ad9107e14ec47a402d923e000401689050cae01a45e1402d83a6137c06b86fd1f4a03a2006c047126a00045d3800d00761ce44638899009e24ac49289211eaa0c24496400d801a1ce446088bf1196234c4128a5f0f9e023c48f892519fe34fc07782f71c120ff40648117063d003601d8001808e24a43838001001a24d404785910a821ce44608b55005300fc491400d926a02bc5d68d990002024c33185910e7222fc52f80a30d6a109c07f4001926a02bc02580390cc600b4046802900020034042402d815e012c39c88c101ee027c006c1d30cc600b405682290019012e01c81c716ca3cfa01cc9350072023c39c88c101ee01ec04f4039926a02bc6cc816d048a071c5d6804b0e7222fc52f8103007201aa025cd9902da09140e3866315d23a3402580df006d0036075895f001a026a014c02901150206393883311b900b603981d30692020401640af808e24d449480d9124602cc047402d84d60d240168037015e0c1416540b38e72232444788bf14be23044698a670e0e154407d81c50166083449580b901e203743f28d3b0fe20fec770848f092e056c23741038e72230407bc8d302390366023893501b2) (q (ReplayFast.packedGroup 5 0x1f3c00389050026005c0048925000a00244928001125e004449a8737117e297c07688c111a6023c49180150172003a002c26b002224d401a80050e610026000892f002224d439b88bf14be03b446088d3011e002449180b90032052470c82df0019006639b88bf14be232c3e78007120a01ec00bc011126a0004497808f131602ec67f877720ad002600087371182234c0088935125e023c0048ecf17be247a009c001019d00260018011126a00d408e805b0011001e39b88bf14be23044698007124a002e000892f002224d408a808f0006035435a8c770d5e39dc05d80351742248a003c737117e297c00889350006007406a400581c2168406540038016011c49a808f000e000c0008013000a24ac49280b1125e347400a89230e6a1abc05b88c1117e234c52f86ad158631da009c007000202c4495892f1a3a248c39b86af014a0be446088c7117e234c457889914be1ab405c8ac30fba029c08280db149e01c2003c003000202c4495892f000e001414a8ca5124a23cc39a80171241001e000892f125602c439b80a5117e0bdc52f891f04d63b3c0ef81c70e61000e0238007126a004c39c8003117e297c00080188027004c00d8935011e001c0008739118222fc52f88c9111e234c494892f124623ac35786ad01da01f200dc007126a1ce446088d31d9e0472009c9350026006c001c001000624d2009c013126a001c000801f0e221cdc46388af125224bc68e8048803f001c00080b1125234740c180bf0b1605da009c001126a004c001801b800e000439c88bf14be00664948d1d165a249200bc8bf14be019407684408027001c0008935023e1c4439b88c1117e297c009826b1f2e0bc468e80988027001c07b400f8d5e0172004c217000207dc00489da801b13ec5da4003818603f2000c0470002000c0178ca5129e03cc33781a51122271462c90d91735000e01180470002253c49a800f124a24ac00185db00021c1c04a8ca5052a0034490836d0caa14b40328013118e22fc2d4885714be03c421e401380ca005a007c04700060004002c08300c1000e02380070003008c0008003000a004c135800f124a00640508935008e33d47c688bf05e22b3c073401984d6198c5588ead1826008449a400f8026000c00780010cc6001404a8019126a011c3838cf5118222fc52f8acf0052022c73b8079189100665588ead0536304c63a40138002001400988e315321ce40234013807a24d2007c0b5000500060008003001e004c00c86630b7a006c023801f160202840128091131d009600f80a10fc602440d58879051244c403b8027004a0d840c78626803f24d439c88bf14be) (ReplayFast.packedGroup 2 0x11c0018001125e0014652894f0082224449089251b12230445f88d314be002a002c011126a0004497808f0006001432d8921175a248c0038925002a1ce446088bf0d5e234c52f80b901da0172003c003000224bc002865b1242197415a8904800b1cdc45f88cb14be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314744 : (runProg 6 (evenMask 217) (s2314744,get4 s2314744 0) p2314744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h32 h44 h54 h58 h59 h64 h90 h91 h113 h114 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have good : Claims4 f s2314744 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3434,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1060 6),(R u70 Z1938 70),Z2473⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3754,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u91 Z1360 91),(R u121 Z2102 121),(R u114 Z2689 114)⟩,⟨⟨(R u6 Z647 6),Z4030,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1560 u27 27),Z2271,Z2856⟩,⟨⟨(R u65 Z832 65),Z4131,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1777,Z2377,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3519,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1118 7),(R u7 Z1978 7),(R (R u114 (R Z2590 u113 113) 114) u118 118)⟩,⟨⟨(R Z551 u44 44),Z3816,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1421,Z2161,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z686,(R (R Z4051 u26 26) u90 90),Z686,Z686⟩,(R (R u32 Z1610 32) u64 64),Z2307,(R u57 Z2923 57)⟩,⟨⟨(R u91 Z929 91),Z4155,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1823 u44 44),Z2394,Z3298⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3620,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),Z2022,Z2639⟩,⟨⟨Z569,Z3859,Z569,Z569⟩,Z1462,Z2201,Z2812⟩,⟨⟨(R u71 Z726 71),Z4084,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1684 65),Z2332,Z3096⟩,⟨Z979,Z1848,Z2418,Z3323⟩⟩,⟨⟨⟨Z428,Z3689,Z428,Z428⟩,(R (R Z1215 u72 72) u96 96),(R Z2061 u72 72),Z2667⟩,⟨⟨Z612,Z3882,Z612,Z612⟩,(R u32 Z1497 32),Z2255,Z2836⟩,⟨⟨Z769,Z4113,Z769,Z769⟩,(R Z1741 u66 66),Z2357,(R u57 Z3124 57)⟩,⟨Z1031,Z1890,Z2444,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1074 6),(R u70 Z1949 70),Z2483⟩,⟨⟨Z507,Z3759,Z507,Z507⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2109 121),Z2693⟩,⟨⟨(R u6 Z653 6),Z4036,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1575,Z2275,(R u54 Z2863 54)⟩,⟨⟨(R u114 Z875 114),Z4136,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1784,Z2381,Z3247⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3559,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),(R u71 Z1994 71),Z2594⟩,⟨⟨Z555,Z3825,Z555,Z555⟩,Z1433,(R Z2167 u122 122),(R u54 Z2761 54)⟩,⟨⟨(R u7 Z697 7),(R (R Z4055 u26 26) u90 90),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1640,Z2315,(R u57 Z2927 57)⟩,⟨⟨Z937,Z4159,Z937,Z937⟩,Z1827,Z2399,Z3307⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3635,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1170,(R Z2034 u8 8),(R Z2645 u123 123)⟩,⟨⟨Z577,Z3863,Z577,Z577⟩,(R Z1476 u125 125),Z2211,Z2817⟩,⟨⟨(R u71 Z732 71),Z4088,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1698,Z2336,(R (R Z3100 u122 122) u123 123)⟩,⟨Z988,Z1852,Z2422,Z3333⟩⟩,⟨⟨⟨Z448,Z3708,Z448,Z448⟩,(R (R Z1237 u26 26) u27 27),(R u57 Z2067 57),(R u114 Z2677 114)⟩,⟨⟨Z619,Z3886,Z619,Z619⟩,(R (R Z1528 u90 90) u96 96),Z2259,Z2840⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4118,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1751,Z2361,(R (R Z3181 u58 58) u64 64)⟩,⟨Z1037,(R Z1901 u69 69),(R Z2459 u64 64),Z3385⟩⟩⟩,⟨⟨⟨⟨Z141,Z3500,Z141,Z141⟩,(R u70 Z1089 70),(R u7 Z1965 7),Z2487⟩,⟨⟨(R u91 Z519 91),Z3763,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1375,(R (R Z2140 u44 44) u58 58),(R u54 Z2706 54)⟩,⟨⟨(R u70 Z668 70),Z4040,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1584 u96 96),Z2283,Z2902⟩,⟨⟨Z898,Z4141,Z898,Z898⟩,(R Z1795 u67 67),Z2385,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3611,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R u71 Z2002 71),(R Z2615 u59 59)⟩,⟨⟨Z560,Z3830,Z560,Z560⟩,Z1451,(R (R Z2191 u44 44) u59 59),(R u54 (R Z2776 u50 50) 54)⟩,⟨⟨(R u7 Z704 7),(R (R Z4060 u26 26) u90 90),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u1 Z1653 1),Z2324,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z951,Z4163,Z951,Z951⟩,Z1834,Z2409,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3652,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1186 u8 8),Z2040,Z2653⟩,⟨⟨Z590,Z3873,Z590,Z590⟩,(R Z1480 u125 125),(R Z2220 u123 123),Z2821⟩,⟨⟨Z746,Z4104,Z746,Z746⟩,Z1721,Z2341,(R u57 Z3110 57)⟩,⟨Z998,(R Z1874 u5 5),Z2429,Z3341⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3718,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u121 Z1260 121),(R u57 Z2076 57),Z2681⟩,⟨⟨(R Z628 u69 69),Z4021,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1534,Z2263,Z2845⟩,⟨⟨(R u1 Z804 1),Z4122,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1760,Z2366,(R (R Z3207 u122 122) u125 125)⟩,⟨Z1045,(R u54 (R u6 Z1915 6) 54),Z2463,Z3412⟩⟩⟩,⟨⟨⟨⟨Z187,Z3512,Z187,Z187⟩,(R u70 Z1100 70),(R u7 Z1973 7),(R u57 Z2505 57)⟩,⟨⟨Z529,Z3789,Z529,Z529⟩,Z1395,Z2145,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4045,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1595 32),Z2302,(R Z2907 u118 118)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4145,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1799,Z2389,Z3292⟩⟩,⟨⟨⟨Z368,Z3616,Z368,Z368⟩,(R u71 Z1150 71),Z2011,(R Z2620 u59 59)⟩,⟨⟨Z564,Z3837,Z564,Z564⟩,Z1456,(R (R Z2195 u44 44) u59 59),Z2808⟩,⟨⟨(R u71 Z717 71),Z4079,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1673 65),(R Z2328 u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z975,Z4167,Z975,Z975⟩,Z1841,Z2413,Z3319⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3658,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1202,Z2048,Z2657⟩,⟨⟨(R Z602 u5 5),Z3878,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1485 32),Z2251,Z2832⟩,⟨⟨(R u32 Z755 32),Z4109,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1730,Z2346,(R u57 Z3117 57)⟩,⟨Z1019,Z1883,Z2433,Z3372⟩⟩,⟨⟨⟨Z474,Z3733,Z474,Z474⟩,(R u91 Z1353 91),(R u121 Z2093 121),(R u114 Z2685 114)⟩,⟨⟨(R u6 Z638 6),Z4026,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1543 32),Z2267,Z2850⟩,⟨⟨(R u65 Z821 65),Z4127,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1772 u3 3),Z2371,(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z1054 u69 69),(R u6 Z1923 6),Z2468,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3436,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u54 (R u6 Z1067 6) 54),(R u70 Z1940 70),Z2475⟩,⟨⟨(R u91 Z503 91),Z3756,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1362 91),(R u121 Z2104 121),Z2690⟩,⟨⟨(R u6 Z648 6),Z4031,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1571 91),Z2272,Z2857⟩,⟨⟨(R u65 Z835 65),Z4132,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1778,Z2378,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3524,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1120 7),(R u71 Z1988 71),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R Z552 u44 44),Z3817,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1427 u90 90) u96 96),(R Z2164 u122 122),(R u54 Z2755 54)⟩,⟨⟨(R u7 Z691 7),(R (R Z4052 u26 26) u90 90),(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R u32 Z1611 32) u64 64),Z2309,(R u57 Z2924 57)⟩,⟨⟨Z931,Z4156,Z931,Z931⟩,(R Z1824 u44 44),Z2395,Z3301⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3625,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1158,Z2025,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z574,Z3860,Z574,Z574⟩,Z1465,Z2203,Z2813⟩,⟨⟨(R u71 Z727 71),Z4085,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1687 u113 113),Z2333,Z3097⟩,⟨Z980,Z1849,Z2419,Z3327⟩⟩,⟨⟨⟨Z434,Z3690,Z434,Z434⟩,Z1216,(R Z2062 u72 72),(R u114 Z2674 114)⟩,⟨⟨Z613,Z3883,Z613,Z613⟩,(R Z1506 u26 26),Z2256,Z2837⟩,⟨⟨Z772,Z4114,Z772,Z772⟩,Z1746,Z2358,Z3158⟩,⟨Z1032,Z1892,Z2450,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3467,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u54 (R u6 Z1076 6) 54),(R Z1952 u118 118),Z2484⟩,⟨⟨(R u91 Z510 91),Z3760,(R u91 Z510 91),(R u91 Z510 91)⟩,(R (R u91 Z1372 91) u123 123),Z2112,Z2698⟩,⟨⟨(R u70 Z661 70),Z4037,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1576,Z2276,(R Z2884 u64 64)⟩,⟨⟨(R u114 Z878 114),Z4137,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1786,Z2382,Z3257⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3591,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1130 7),(R u71 Z1997 71),Z2597⟩,⟨⟨Z556,Z3826,Z556,Z556⟩,Z1434,(R Z2168 u122 122),(R u54 Z2762 54)⟩,⟨⟨(R u7 Z700 7),(R (R Z4057 u26 26) u90 90),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u1 Z1644 1),Z2317,(R u57 Z2928 57)⟩,⟨⟨(R u91 Z939 91),Z4160,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1828,Z2401,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3641,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1172 32),(R Z2035 u8 8),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z578,Z3864,Z578,Z578⟩,(R Z1477 u125 125),Z2214,Z2818⟩,⟨⟨Z735,Z4089,Z735,Z735⟩,Z1704,Z2337,(R (R Z3101 u122 122) u123 123)⟩,⟨Z989,Z1860,Z2424,Z3335⟩⟩,⟨⟨⟨Z451,Z3710,Z451,Z451⟩,(R u121 (R u91 Z1255 91) 121),(R u57 Z2070 57),Z2678⟩,⟨⟨Z622,(R (R Z4016 u26 26) u90 90),Z622,Z622⟩,(R (R Z1529 u90 90) u96 96),Z2260,Z2841⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4119,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1752,Z2362,Z3200⟩,⟨Z1039,(R Z1902 u69 69),(R (R Z2460 u44 44) u64 64),Z3386⟩⟩⟩,⟨⟨⟨⟨Z161,Z3501,Z161,Z161⟩,(R u70 Z1091 70),(R u7 Z1967 7),(R u57 Z2499 57)⟩,⟨⟨(R Z522 u67 67),Z3784,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u32 Z1392 32),(R (R Z2141 u44 44) u58 58),Z2712⟩,⟨⟨(R u70 Z670 70),Z4042,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1588 32),Z2297,Z2903⟩,⟨⟨Z902,Z4142,Z902,Z902⟩,(R Z1796 u67 67),Z2386,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3613,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),(R u71 Z2003 71),(R Z2616 u59 59)⟩,⟨⟨Z561,Z3831,Z561,Z561⟩,Z1452,(R Z2192 u44 44),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨(R u7 Z706 7),(R (R Z4061 u26 26) u90 90),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1659 1),(R Z2325 u125 125),Z3052⟩,⟨⟨Z957,Z4164,Z957,Z957⟩,Z1836,Z2410,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3653,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1190,Z2042,Z2654⟩,⟨⟨Z592,Z3874,Z592,Z592⟩,Z1481,(R Z2221 u123 123),Z2823⟩,⟨⟨(R u32 Z749 32),Z4105,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u114 Z1722 114),Z2342,(R u57 Z3111 57)⟩,⟨Z1001,(R Z1875 u5 5),Z2430,Z3351⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z3719,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,(R u121 Z1261 121),(R u57 Z2078 57),Z2682⟩,⟨⟨(R Z631 u69 69),Z4022,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1536 32),Z2264,Z2846⟩,⟨⟨(R u1 Z806 1),Z4123,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1763,Z2367,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨Z1048,(R u6 Z1918 6),Z2464,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3514,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1105 u118 118),(R u7 Z1974 7),(R u114 Z2583 114)⟩,⟨⟨Z532,Z3791,Z532,Z532⟩,(R u91 Z1409 91),Z2148,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4046,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1599 32),Z2303,(R Z2908 u118 118)⟩,⟨⟨Z925,Z4146,Z925,Z925⟩,Z1800,Z2390,Z3293⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3617,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),Z2016,Z2626⟩,⟨⟨Z565,Z3839,Z565,Z565⟩,Z1457,(R Z2196 u59 59),Z2809⟩,⟨⟨(R u71 Z720 71),Z4080,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1675 65),Z2329,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z976,Z1842,Z2414,Z3320⟩⟩,⟨⟨⟨Z417,Z3661,Z417,Z417⟩,(R (R Z1210 u72 72) u96 96),Z2054,Z2664⟩,⟨⟨Z607,Z3879,Z607,Z607⟩,Z1490,Z2252,Z2833⟩,⟨⟨(R u32 Z758 32),Z4110,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u114 Z1731 114),Z2348,(R u57 Z3118 57)⟩,⟨Z1022,Z1884,Z2435,Z3373⟩⟩,⟨⟨⟨Z478,Z3735,Z478,Z478⟩,(R u91 Z1354 91),(R u121 Z2096 121),(R u114 Z2686 114)⟩,⟨⟨(R u6 Z641 6),Z4027,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1544 32),Z2268,Z2853⟩,⟨⟨(R u65 Z824 65),Z4128,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1773,Z2372,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z1055 u69 69),(R u54 (R u6 Z1924 6) 54),Z2469,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3437,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1071 6),(R u70 Z1944 70),Z2480⟩,⟨⟨Z504,Z3757,Z504,Z504⟩,(R u91 Z1365 91),(R u121 Z2106 121),Z2691⟩,⟨⟨(R u6 Z650 6),(R (R Z4032 u26 26) u90 90),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1572 91),Z2273,Z2858⟩,⟨⟨(R Z840 u113 113),Z4134,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1780,Z2379,Z3245⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3539,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1124 7),(R u71 Z1991 71),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z553 u44 44),Z3823,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1428,Z2165,(R u54 Z2756 54)⟩,⟨⟨(R u7 Z694 7),(R (R Z4053 u26 26) u90 90),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R u32 Z1612 32) u64 64),Z2311,(R u57 Z2925 57)⟩,⟨⟨(R u91 Z933 91),Z4157,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1825 u44 44),Z2396,Z3302⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3632,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1163,Z2028,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z575,Z3861,Z575,Z575⟩,Z1466,Z2207,Z2814⟩,⟨⟨(R u71 Z729 71),Z4086,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1693,Z2334,Z3098⟩,⟨Z981,Z1850,Z2420,Z3328⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3696,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u57 Z1234 57),(R Z2063 u72 72),(R u114 Z2675 114)⟩,⟨⟨Z616,Z3884,Z616,Z616⟩,Z1516,Z2257,Z2838⟩,⟨⟨Z778,Z4115,Z778,Z778⟩,Z1748,Z2359,(R u54 Z3166 54)⟩,⟨Z1034,Z1895,(R (R Z2456 u44 44) u64 64),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3470,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u54 (R u6 Z1077 6) 54),Z1958,Z2485⟩,⟨⟨(R u91 Z512 91),Z3761,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R u91 Z1373 91) u123 123),Z2117,Z2700⟩,⟨⟨(R u70 Z664 70),Z4038,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1578 91),Z2278,Z2890⟩,⟨⟨(R u114 Z884 114),Z4138,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1789,Z2383,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3602,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1132,(R u71 Z1999 71),Z2600⟩,⟨⟨Z557,Z3828,Z557,Z557⟩,Z1440,(R Z2169 u122 122),(R u54 Z2767 54)⟩,⟨⟨(R u7 Z701 7),(R (R Z4058 u26 26) u90 90),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u1 Z1647 1),Z2320,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u91 Z942 91),Z4161,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1829,Z2404,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3642,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 Z1178 32),Z2038,Z2647⟩,⟨⟨Z579,Z3866,Z579,Z579⟩,(R Z1478 u125 125),(R Z2217 u123 123),Z2819⟩,⟨⟨Z739,Z4102,Z739,Z739⟩,(R (R Z1716 u2 2) u50 50),Z2339,(R (R Z3102 u122 122) u123 123)⟩,⟨Z992,Z1866,Z2425,Z3337⟩⟩,⟨⟨⟨Z454,Z3712,Z454,Z454⟩,(R u121 (R u91 Z1257 91) 121),(R u57 Z2072 57),Z2679⟩,⟨⟨Z625,Z4018,Z625,Z625⟩,(R (R Z1530 u90 90) u96 96),Z2261,Z2843⟩,⟨⟨Z792,Z4120,Z792,Z792⟩,Z1754,Z2363,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨Z1041,Z1905,(R (R Z2461 u44 44) u64 64),Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3505,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1095 70),(R u7 Z1968 7),(R u57 Z2502 57)⟩,⟨⟨Z527,Z3786,Z527,Z527⟩,(R u32 Z1393 32),(R Z2142 u58 58),Z2726⟩,⟨⟨(R u70 Z673 70),Z4043,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1590 32),Z2299,Z2904⟩,⟨⟨Z905,Z4143,Z905,Z905⟩,(R Z1797 u67 67),Z2387,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3614,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),(R u71 Z2004 71),(R Z2618 u59 59)⟩,⟨⟨Z562,Z3833,Z562,Z562⟩,Z1453,(R (R Z2193 u44 44) u59 59),Z2806⟩,⟨⟨Z709,(R (R Z4062 u26 26) u90 90),Z709,Z709⟩,Z1661,(R Z2326 u125 125),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z970,Z4165,Z970,Z970⟩,Z1837,Z2411,Z3317⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3654,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1193,Z2043,Z2655⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,(R u32 Z1483 32),(R Z2222 u123 123),Z2824⟩,⟨⟨(R u32 Z751 32),Z4107,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u114 Z1725 114),Z2343,(R u57 Z3112 57)⟩,⟨Z1002,Z1880,Z2431,Z3352⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3721,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u91 Z1349 91),(R u57 Z2080 57),Z2683⟩,⟨⟨(R Z632 u69 69),Z4023,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1537 32),Z2265,Z2847⟩,⟨⟨(R u1 Z808 1),Z4124,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1768 u3 3),Z2368,Z3211⟩,⟨(R Z1051 u69 69),(R u6 Z1920 6),Z2466,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3515,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1110,(R u7 Z1976 7),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z549 u44 44),Z3792,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u91 Z1410 91),Z2154,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4047,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1601 32),Z2304,(R Z2909 u118 118)⟩,⟨⟨(R u91 Z926 91),Z4153,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1811,Z2392,Z3295⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3618,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),Z2017,Z2627⟩,⟨⟨Z567,Z3854,Z567,Z567⟩,Z1459,Z2198,Z2810⟩,⟨⟨(R u71 Z721 71),Z4081,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1679 65),Z2330,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨Z977,Z1846,Z2415,Z3321⟩⟩,⟨⟨⟨Z421,Z3663,Z421,Z421⟩,(R (R Z1213 u72 72) u96 96),(R Z2059 u72 72),Z2665⟩,⟨⟨Z609,Z3880,Z609,Z609⟩,Z1491,Z2253,Z2834⟩,⟨⟨(R Z761 u8 8),Z4111,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u114 Z1733 114),Z2351,(R u57 Z3122 57)⟩,⟨(R Z1025 u5 5),Z1886,Z2437,Z3375⟩⟩,⟨⟨⟨Z481,Z3746,Z481,Z481⟩,(R u91 Z1356 91),(R u121 Z2098 121),(R u114 Z2687 114)⟩,⟨⟨(R u6 Z642 6),Z4028,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1549,Z2269,Z2854⟩,⟨⟨(R u65 Z826 65),Z4129,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1774,Z2374,(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z1056 u69 69),(R u54 (R u6 Z1925 6) 54),Z2471,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3441,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u54 (R u6 Z1073 6) 54),(R u70 Z1946 70),Z2482⟩,⟨⟨(R u91 Z506 91),Z3758,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2107 121),Z2692⟩,⟨⟨(R u6 Z651 6),Z4034,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1573 91),Z2274,Z2859⟩,⟨⟨Z845,Z4135,Z845,Z845⟩,Z1783,Z2380,Z3246⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3546,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R u71 Z1993 71),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨Z554,Z3824,Z554,Z554⟩,Z1429,(R Z2166 u122 122),(R u54 Z2757 54)⟩,⟨⟨(R u7 Z695 7),(R (R Z4054 u26 26) u90 90),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R u32 Z1613 32) u64 64),Z2313,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z935 91),Z4158,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1826,Z2398,Z3304⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3633,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1168 32),(R Z2033 u8 8),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z576,Z3862,Z576,Z576⟩,Z1468,Z2209,Z2815⟩,⟨⟨(R u71 Z730 71),Z4087,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1695,Z2335,(R (R Z3099 u122 122) u123 123)⟩,⟨Z986,Z1851,Z2421,Z3331⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z3707,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R u57 Z1235 57),Z2064,(R u114 Z2676 114)⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,Z1517,Z2258,Z2839⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4117,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1749,Z2360,(R u54 Z3178 54)⟩,⟨Z1035,(R Z1900 u69 69),(R (R Z2458 u44 44) u64 64),Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3472,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1086 70),(R u7 Z1962 7),Z2486⟩,⟨⟨(R u91 Z516 91),Z3762,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2138 u44 44) u58 58),(R u54 Z2703 54)⟩,⟨⟨(R u70 Z667 70),Z4039,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1579 91),Z2280,Z2893⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z4139,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,(R Z1794 u67 67),Z2384,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3610,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1139 71),(R u71 Z2000 71),Z2613⟩,⟨⟨Z559,Z3829,Z559,Z559⟩,Z1450,Z2170,(R u54 Z2768 54)⟩,⟨⟨(R u7 Z703 7),(R (R Z4059 u26 26) u90 90),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u1 Z1650 1),(R Z2323 u125 125),(R u121 Z2944 121)⟩,⟨⟨(R Z947 u67 67),Z4162,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1833,Z2406,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3651,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u32 Z1181 32),Z2039,Z2652⟩,⟨⟨Z580,Z3868,Z580,Z580⟩,(R Z1479 u125 125),(R Z2219 u123 123),Z2820⟩,⟨⟨(R u32 Z745 32),Z4103,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1718 u2 2) u50 50),Z2340,(R u57 Z3106 57)⟩,⟨Z995,Z1869,Z2427,Z3339⟩⟩,⟨⟨⟨Z460,Z3716,Z460,Z460⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2074 57),Z2680⟩,⟨⟨(R Z627 u69 69),Z4020,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1533 u90 90) u96 96),Z2262,Z2844⟩,⟨⟨(R u1 Z795 1),Z4121,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1758,Z2365,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨Z1043,(R u6 Z1912 6),Z2462,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3510,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1097 70),(R u7 Z1971 7),(R u57 Z2503 57)⟩,⟨⟨Z528,Z3787,Z528,Z528⟩,(R u32 Z1394 32),(R (R Z2143 u44 44) u58 58),Z2742⟩,⟨⟨(R u70 Z674 70),Z4044,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1593 32),Z2301,(R Z2906 u118 118)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4144,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1798 u67 67),Z2388,Z3291⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3615,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1148 71),Z2005,(R Z2619 u59 59)⟩,⟨⟨Z563,Z3835,Z563,Z563⟩,Z1454,(R (R Z2194 u44 44) u59 59),Z2807⟩,⟨⟨(R u71 Z714 71),Z4078,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u65 Z1670 65),(R Z2327 u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z973,Z4166,Z973,Z973⟩,Z1839,Z2412,Z3318⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3656,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1196,Z2045,Z2656⟩,⟨⟨(R Z601 u5 5),Z3876,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1484 32),Z2250,Z2829⟩,⟨⟨Z752,Z4108,Z752,Z752⟩,(R u114 Z1727 114),Z2345,(R u57 Z3116 57)⟩,⟨Z1004,Z1881,Z2432,Z3353⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3722,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R u91 Z1351 91),(R u57 Z2081 57),(R u114 Z2684 114)⟩,⟨⟨Z633,Z4024,Z633,Z633⟩,(R u32 Z1538 32),Z2266,Z2849⟩,⟨⟨(R u1 Z811 1),Z4126,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1769 u3 3),Z2369,Z3231⟩,⟨(R Z1053 u69 69),(R u54 (R u6 Z1921 6) 54),Z2467,Z3420⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3517,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1116 7),(R u7 Z1977 7),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z550 u44 44),Z3803,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1411 91),Z2158,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z682,(R (R Z4049 u26 26) u90 90),Z682,Z682⟩,(R (R u32 Z1609 32) u64 64),Z2306,(R Z2911 u118 118)⟩,⟨⟨Z928,Z4154,Z928,Z928⟩,(R Z1820 u44 44),Z2393,Z3296⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3619,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),Z2019,Z2630⟩,⟨⟨Z568,Z3858,Z568,Z568⟩,Z1460,Z2200,Z2811⟩,⟨⟨(R u71 Z723 71),Z4082,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1681 65),Z2331,Z3095⟩,⟨Z978,Z1847,Z2416,Z3322⟩⟩,⟨⟨⟨Z425,Z3670,Z425,Z425⟩,(R (R Z1214 u72 72) u96 96),(R Z2060 u72 72),Z2666⟩,⟨⟨Z610,Z3881,Z610,Z610⟩,(R u32 Z1496 32),Z2254,Z2835⟩,⟨⟨Z766,Z4112,Z766,Z766⟩,(R u114 Z1736 114),Z2356,(R u57 Z3123 57)⟩,⟨(R Z1027 u5 5),Z1889,Z2439,Z3376⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z3750,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u91 Z1359 91),(R u121 Z2100 121),(R u114 Z2688 114)⟩,⟨⟨(R u6 Z644 6),Z4029,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1550,Z2270,Z2855⟩,⟨⟨(R u65 Z830 65),Z4130,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1775,Z2376,(R Z3235 u64 64)⟩,⟨Z1057,(R u70 Z1935 70),Z2472,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314744 ok2314744)
