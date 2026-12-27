import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2473922 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8892402629997261095088) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 128654135607336) (lf 3422855203) (lf 3422855203)) (lf 12685107357) (lf 47834259308566)) (node (node (lf 647185) (lf 3293473) (lf 647185) (lf 647185)) (node (lf 97318121808009) (lf 131956428636256) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 6510338135)) (node (node (lf 118208171548823) (lf 3342703) (lf 118208171548823) (lf 118208171548823)) (lf 11879702699) (lf 128106595147973) (lf 59380406698052)) (node (node (lf 6241361941) (lf 819207) (lf 6241361941) (lf 6241361941)) (lf 855785096552431766) (lf 7449731147) (lf 68727060930605))) (node (node (node (lf 1089541) (lf 901182) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 105565599039546) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 4228341791) (lf 123159866687640)) (node (node (lf 927837191354318982) (lf 3162419) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 16107143280) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530236715075) (lf 122610245099727)) (node (node (lf 252219172996694036) (lf 12214255621) (lf 252219172996694036) (lf 252219172996694036)) (lf 62125695672361) (lf 58829979623499) (lf 131407143297191)) (node (node (lf 4228128799) (lf 12214255633) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 53331750412361) (lf 62129856897071))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 126456722931776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1581121) (lf 121510733373595)) (node (node (lf 5570224147) (lf 3342661) (lf 5570224147) (lf 5570224147)) (lf 3288703019) (lf 47834058006599) (lf 141302345490653)) (node (node (lf 7969822190145161576596) (lf 15435874309) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132504104607913) (lf 129207314768067) (lf 61030211084387)) (node (node (lf 12819095703) (lf 15435874321) (lf 12819095703) (lf 12819095703)) (lf 34638710399003) (lf 132505178579145) (lf 131407411994799))) (node (node (node (lf 368669) (lf 3326223) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 14362116182) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389089) (lf 6510321741)) (node (node (lf 702645114753925252) (lf 3195229) (lf 702645114753925252) (lf 702645114753925252)) (lf 15906250925) (lf 127007486173379) (lf 9445746397716005126304)) (node (node (lf 102815008776339) (lf 11274616839) (lf 102815008776339) (lf 102815008776339)) (lf 103366442385556) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 106113677910173) (lf 119856968712216) (lf 106113677910173) (lf 106113677910173)) (lf 103366643761306) (lf 6241804357) (lf 141303419363565)))) (node (node (node (node (lf 548899) (lf 811091) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 102266795671606) (lf 6644097059) (lf 6644097059)) (lf 1564735) (lf 122609976533143)) (node (node (lf 385055) (lf 3227941) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 15704342628) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 6376087639)) (node (node (lf 118209782145171) (lf 57349) (lf 118209782145171) (lf 118209782145171)) (lf 11745452199) (lf 128106595147913) (lf 59380406452260)) (node (node (lf 10537361557) (lf 15704342535) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 14027448523) (lf 110016824881924623630434348))) (node (node (node (lf 565253) (lf 141303419248833) (lf 565253) (lf 565253)) (node (lf 11611218085) (lf 123157785346106) (lf 11611218085) (lf 11611218085)) (lf 106115691405495) (lf 1794139)) (node (node (lf 401425) (lf 3309875) (lf 401425) (lf 401425)) (lf 129204227498147) (lf 55530505183301) (lf 1004422578034032798)) (node (node (lf 88520954929301) (lf 12885426181) (lf 88520954929301) (lf 88520954929301)) (lf 91882494582086001678942224) (lf 12175256455500821782594) (lf 127558852591782)) (node (node (lf 6375596059) (lf 12885426193) (lf 6375596059) (lf 6375596059)) (lf 12416639129) (lf 62128917192781) (lf 61030076833839))) (node (node (node (lf 79790579942186610048679940) (lf 3326217) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 12885917760) (lf 100617059377319) (lf 100617059377319)) (lf 35738222010401) (lf 122060556427418)) (node (node (lf 10403094675) (lf 3260743) (lf 10403094675) (lf 10403094675)) (lf 3288703013) (lf 56630687883331) (lf 141302345490641)) (node (node (lf 1269787) (lf 16107044869) (lf 1269787) (lf 1269787)) (lf 3959873587) (lf 1053962173263995074) (lf 61030076801067)) (node (node (lf 1318945) (lf 16107044881) (lf 1318945) (lf 1318945)) (lf 279256166205636650) (lf 8855378520966094717072) (lf 1080995317645164718))) (node (node (node (lf 1286289) (lf 3162391) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 14362280022) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744801) (lf 68725987057693)) (node (node (lf 30238650343447) (lf 3211615) (lf 30238650343447) (lf 30238650343447)) (lf 1433647) (lf 8486430125394151096454) (lf 7181475939)) (node (node (lf 837756402579759250) (lf 12482723847) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307680279) (lf 14832771277) (lf 62129722712165)) (node (node (lf 106113677893785) (lf 128653061865496) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026781) (lf 6174687300) (lf 132507192074417)))) (node (node (node (node (lf 1597573) (lf 68726792364093) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 119858981978166) (lf 11476967587) (lf 11476967587)) (lf 4362592315) (lf 118761685827734)) (node (node (lf 1433745) (lf 3227943) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 128658296356966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570650179) (lf 6376054863)) (node (node (lf 7896026205551422750854) (lf 139269) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16040452263) (lf 128107668971721) (lf 61029808136231)) (node (node (lf 12684894365) (lf 983047) (lf 12684894365) (lf 12684894365)) (lf 35737953558553) (lf 13893198023) (lf 131957302050988))) (node (node (node (lf 1613957) (lf 3162371) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 131953878499386) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372703) (lf 52232909905995)) (node (node (lf 1450129) (lf 3178813) (lf 1450129) (lf 1450129)) (lf 129205167055019) (lf 112713432342723) (lf 53332689952801)) (node (node (lf 88520954929289) (lf 14362001413) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783085) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 3468267126628559306774) (lf 14362001425) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12953526441) (lf 101553901350691461298487312) (lf 7449927727))) (node (node (node (lf 6198790635083801870468) (lf 3260685) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 13422592072) (lf 127005338427555) (lf 127005338427555)) (lf 292768064666468384) (lf 6510321755)) (node (node (lf 1677893651) (lf 3244363) (lf 1677893651) (lf 1677893651)) (lf 7315234853) (lf 98531217821735768159698950) (lf 141302345474265)) (node (node (lf 10404368998033204142098) (lf 1015813) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959840787) (lf 7315497035) (lf 486447590205374506)) (node (node (lf 35736342732825) (lf 1015825) (lf 35736342732825) (lf 35736342732825)) (lf 279255615845777434) (lf 745555) (lf 62129856946225))) (node (node (node (lf 1417349) (lf 3162395) (lf 1417349) (lf 1417349)) (node (lf 252227970163589128) (lf 126458467762266) (lf 252227970163589128) (lf 252227970163589128)) (lf 106115288670369) (lf 123709890977997)) (node (node (lf 47832447049751) (lf 3178861) (lf 47832447049751) (lf 47832447049751)) (lf 7449485359) (lf 44535120453641) (lf 6913024067)) (node (node (lf 2214830107) (lf 13422362631) (lf 2214830107) (lf 2214830107)) (lf 279253966913945622) (lf 15906611405) (lf 59930565189709)) (node (node (lf 7084274890716363292816) (lf 100066832859176) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311917) (lf 6174572564) (lf 132507057856689)))) (node (node (node (node (lf 1335443) (lf 68726725247036) (lf 1335443) (lf 1335443)) (node (lf 24741763391523) (lf 128655075131446) (lf 24741763391523) (lf 24741763391523)) (lf 4362592303) (lf 123709622509721)) (node (node (lf 1695879) (lf 3309867) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 131957099724906) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 123710025195727)) (node (node (lf 31337759301653) (lf 10200743941) (lf 31337759301653) (lf 31337759301653)) (lf 35737416622121) (lf 8560262138234951729288) (lf 60480052314150)) (node (node (lf 8117414157133615939732) (lf 10200743953) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136281) (lf 16040714439) (lf 62129856929895))) (node (node (node (lf 319495) (lf 3227907) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 117660629778496) (lf 56628540137507) (lf 56628540137507)) (lf 864796144299327646) (lf 423388948615217178)) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (lf 1053944579064430763) (lf 112163609419908) (lf 53332622835744)) (node (node (lf 119307280490633) (lf 15033171973) (lf 119307280490633) (lf 119307280490633)) (lf 132504104607919) (lf 129207314784459) (lf 131957033582760)) (node (node (lf 14966595743) (lf 15033171985) (lf 14966595743) (lf 14966595743)) (lf 864792845495894168) (lf 123709085573321) (lf 132507192090799))) (node (node (node (lf 368657) (lf 3211535) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 13422755912) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421873) (lf 8389369947)) (node (node (lf 86321931657363) (lf 3211601) (lf 86321931657363) (lf 86321931657363)) (lf 12684992683) (lf 118211393167559) (lf 123709622460577)) (node (node (lf 120407194837147) (lf 1105937) (lf 120407194837147) (lf 120407194837147)) (lf 12684927125) (lf 6241755205) (lf 130307900137643)) (node (node (lf 87045020344130017658339344) (lf 102264782405656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911211163) (lf 5839151171) (lf 508967238280806448))) (node (node (node (lf 1679533) (lf 3178785) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 14630748250) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545760) (lf 1826911)) (node (node (lf 87421443301523) (lf 3162479) (lf 87421443301523) (lf 87421443301523)) (lf 4228243495) (lf 40136872591368) (lf 59930162520133)) (node (node (lf 2214830101) (lf 14630469639) (lf 2214830101) (lf 2214830101)) (lf 105015777091751) (lf 6376005711) (lf 68727060930661)) (node (node (lf 8265006124671490523280) (lf 119858042454056) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12953559227) (lf 47834326425623) (lf 141303419314353))))) (node (node (node (node (node (lf 548869) (lf 9445818464107209818288) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 131952670539816) (lf 6644080675) (lf 6644080675)) (lf 12953559213) (lf 51682885550102)) (node (node (lf 253959) (lf 3326241) (lf 253959) (lf 253959)) (node (lf 128104984289445) (lf 15033368672) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 53332690001951)) (node (node (lf 118209782161559) (lf 3252619) (lf 118209782161559) (lf 118209782161559)) (lf 11879702695) (lf 128107132035271) (lf 59380406698020)) (node (node (lf 6241624093) (lf 1106020) (lf 6241624093) (lf 6241624093)) (lf 104465954168998) (lf 6375989319) (lf 68726792429645))) (node (node (node (lf 73733) (lf 770110) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 109963645616186) (lf 95119098552483) (lf 95119098552483)) (lf 4228309039) (lf 119311374549144)) (node (node (lf 1187857) (lf 3195187) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 1015928) (lf 102816082665643) (lf 102816082665643)) (lf 5167947843) (lf 122610245099679)) (node (node (lf 252215324504653832) (lf 12214902838) (lf 252215324504653832) (lf 252215324504653832)) (lf 62126769446957) (lf 50033081278531) (lf 130857454854342)) (node (node (lf 6375612447) (lf 12215001142) (lf 6375612447) (lf 6375612447)) (lf 11511056563710617518104) (lf 62128917192783) (lf 7584211023))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 128655746220096) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260913) (lf 122610245001371)) (node (node (lf 3422773267) (lf 3162439) (lf 3422773267) (lf 3422773267)) (lf 3020251173) (lf 56630151028807) (lf 123710025179345)) (node (node (lf 7969822186296669536392) (lf 15436128358) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7084346957107568115856) (lf 981897982156300482) (lf 61030211084363)) (node (node (lf 14966579351) (lf 15436226662) (lf 14966579351) (lf 14966579351)) (lf 33539064487979) (lf 132506252353741) (lf 1080995317913796814))) (node (node (node (lf 630813) (lf 3178773) (lf 630813) (lf 630813)) (node (lf 31338833174565) (lf 126458199326806) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744825) (lf 8389402717)) (node (node (lf 1237015) (lf 3277149) (lf 1237015) (lf 1237015)) (lf 15906218149) (lf 127008023044291) (lf 9445746397715736690848)) (node (node (lf 120407194820755) (lf 11275395112) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 14832738507) (lf 129758144315562)) (node (node (lf 106113677910169) (lf 123155503644696) (lf 106113677910169) (lf 106113677910169)) (lf 104466155389082) (lf 6241804309) (lf 132507192107217)))) (node (node (node (node (lf 9518817198302440767492) (lf 811059) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422904355) (lf 105565330604086) (lf 3422904355) (lf 3422904355)) (lf 35738356244535) (lf 122060287959238)) (node (node (lf 647199) (lf 3309861) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 16107044964) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 52232909938719)) (node (node (lf 118209782210711) (lf 1105925) (lf 118209782210711) (lf 118209782210711)) (lf 12819226795) (lf 128107132035269) (lf 1892455)) (node (node (lf 12684861595) (lf 15704580202) (lf 12684861595) (lf 12684861595)) (lf 104465886920854) (lf 14027448519) (lf 132507057873101))) (node (node (node (lf 1122437) (lf 17248944352) (lf 1122437) (lf 1122437)) (node (lf 774711505958748292) (lf 12483067962) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115691405487) (lf 52233044189267)) (node (node (lf 663569) (lf 3178809) (lf 663569) (lf 663569)) (lf 129205167038635) (lf 6778593349) (lf 1843297)) (node (node (lf 84122774184073) (lf 12885991488) (lf 84122774184073) (lf 84122774184073)) (lf 91882494649641645491191824) (lf 12175328513094859710530) (lf 1071984270166769830)) (node (node (lf 4228112407) (lf 12886089792) (lf 4228112407) (lf 4228112407)) (lf 106115288719529) (lf 62128917192777) (lf 7449960527))) (node (node (node (lf 79791760533807327459983364) (lf 3178765) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 117661166649416) (lf 127005338443943) (lf 127005338443943)) (lf 35738221944865) (lf 120960977551514)) (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (lf 4094042157) (lf 56630687948871) (lf 123710025113761)) (node (node (lf 50031738724379) (lf 16107217008) (lf 50031738724379) (lf 50031738724379)) (lf 3691405347) (lf 1679437) (lf 495455339820105802)) (node (node (lf 35736342749209) (lf 16107315312) (lf 35736342749209) (lf 35736342749209)) (lf 279256166205636634) (lf 8855446076609906966672) (lf 1076488969238724782))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (node (lf 2066251531580122365960) (lf 14362312790) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115557105825) (lf 8389369933)) (node (node (lf 47830836387863) (lf 3244383) (lf 47830836387863) (lf 47830836387863)) (lf 3288719403) (lf 8486466157489704943750) (lf 6778806339)) (node (node (lf 981871590655615122) (lf 12483354682) (lf 981871590655615122) (lf 981871590655615122)) (lf 30239992635415) (lf 15906513101) (lf 68727060930667)) (node (node (lf 123705863938201) (lf 131951596797976) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311931) (lf 6174687252) (lf 132507191877809)))) (node (node (node (node (lf 1204359) (lf 8389492828) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (lf 35738356211759) (lf 999917878962077846)) (node (node (lf 1695889) (lf 3309863) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 131956831289446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 3615931174303144902723) (lf 6376054815)) (node (node (lf 1253401) (lf 1187845) (lf 1253401) (lf 1253401)) (lf 16040583343) (lf 8560262142083443769540) (lf 60480052543558)) (node (node (lf 14832378013) (lf 1106040) (lf 14832378013) (lf 14832378013)) (lf 66524816023607) (lf 14966972619) (lf 130307833036972))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 12483231802) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 52232909905947)) (node (node (lf 1712273) (lf 3277117) (lf 1712273) (lf 1712273)) (lf 129205167022243) (lf 918844288368394372) (lf 53332555735073)) (node (node (lf 119307817394327) (lf 14362386518) (lf 119307817394327) (lf 119307817394327)) (lf 132503030849709) (lf 129206509478091) (lf 128108608430249)) (node (node (lf 10805829787) (lf 14362484822) (lf 10805829787) (lf 10805829787)) (lf 12953526425) (lf 101553901350691461164236816) (lf 110620845065368920025317422))) (node (node (node (lf 7379382255801213173892) (lf 3293453) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 126457259802696) (lf 127005875298467) (lf 127005875298467)) (lf 292768064398032928) (lf 68725987057755)) (node (node (lf 1946329107) (lf 3293515) (lf 1946329107) (lf 1946329107)) (lf 7315365933) (lf 113812943986883) (lf 123709890961569)) (node (node (lf 10404369013426366930962) (lf 1089660) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11289668611578869858322) (lf 5436448837) (lf 495454789460115498)) (node (node (lf 53328528777241) (lf 1187964) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559979) (lf 680003) (lf 62129856716849))) (node (node (node (lf 1679493) (lf 3195163) (lf 1679493) (lf 1679493)) (node (lf 252227970163572744) (lf 128657491050586) (lf 252227970163572744) (lf 252227970163572744)) (lf 141300197695665) (lf 123709890977949)) (node (node (lf 84022336846697872777953286) (lf 3195245) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3154468903) (lf 44535120437257) (lf 6913024035)) (node (node (lf 1946378261) (lf 13422878792) (lf 1946378261) (lf 1946378261)) (lf 252231819058266134) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 8264866511433774596240) (lf 102265856147496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311901) (lf 1761367) (lf 141303419347153)))) (node (node (node (node (lf 1597587) (lf 68726725247036) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 131953610063926) (lf 55528088969251) (lf 55528088969251)) (lf 4362592287) (lf 119311441666201)) (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 15704457322) (lf 58827831861283) (lf 58827831861283)) (lf 111063963566275) (lf 123710025195679)) (node (node (lf 18143619768329) (lf 10201636888) (lf 18143619768329) (lf 18143619768329)) (lf 62125695688745) (lf 8560262142083443769480) (lf 131407277777095)) (node (node (lf 1302559) (lf 10201735192) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 16040845519) (lf 7584211051))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 119859653066816) (lf 56628540203047) (lf 56628540203047)) (lf 864796144299262110) (lf 414381199000682522)) (node (node (lf 3422724115) (lf 3178821) (lf 3422724115) (lf 3422724115)) (lf 1053944578930204834) (lf 1630279) (lf 53332488618016)) (node (node (lf 119309428007061) (lf 15033475168) (lf 119309428007061) (lf 119309428007061)) (lf 106114751766697) (lf 120410416439491) (lf 128108541313192)) (node (node (lf 10671579287) (lf 15033573472) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 132505178595529) (lf 132507192058063))) (node (node (node (lf 630801) (lf 3244303) (lf 630801) (lf 630801)) (node (lf 8486322021408760414342) (lf 13422788680) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691421857) (lf 6241869853)) (node (node (lf 10268876947) (lf 3244369) (lf 10268876947) (lf 10268876947)) (lf 15906218155) (lf 127007486189767) (lf 9445746397716005191888)) (node (node (lf 102814874558611) (lf 1187975) (lf 102814874558611) (lf 102814874558611)) (lf 1548453) (lf 7315497029) (lf 131407411765419)) (node (node (lf 87046200935750735069642768) (lf 105563317338136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466222637226) (lf 5839151123) (lf 62129789599792))) (node (node (node (lf 918828892453732484) (lf 3211553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 15033204832) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595480224) (lf 53332690034775)) (node (node (lf 100615582834835) (lf 3211631) (lf 100615582834835) (lf 100615582834835)) (lf 7449468967) (lf 43985364631560) (lf 59930162520101)) (node (node (lf 4093911069) (lf 14630838362) (lf 4093911069) (lf 4093911069)) (lf 105015777091735) (lf 7449747535) (lf 62129722662989)) (node (node (lf 1335331) (lf 123156577386536) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 52232641372183) (lf 132506789224625))))) (node (node (node (node (node (lf 286739) (lf 9445818464106941382832) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 11275272232) (lf 2886000675) (lf 2886000675)) (lf 12953559197) (lf 122610110881943)) (node (node (lf 385031) (lf 3178789) (lf 385031) (lf 385031)) (node (lf 128105521225897) (lf 15033401440) (lf 128105521225897) (lf 128105521225897)) (lf 5033730115) (lf 6510338127)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (lf 12819243183) (lf 114912455614601) (lf 55531914428452)) (node (node (lf 3394471143134332141588) (lf 15435874311) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 104465954168982) (lf 7449731143) (lf 68726792429613))) (node (node (node (lf 172037) (lf 7382745150) (lf 172037) (lf 172037)) (node (lf 11342749859) (lf 117660227125306) (lf 11342749859) (lf 11342749859)) (lf 4228309023) (lf 1008925627905540248)) (node (node (lf 139273) (lf 3227955) (lf 139273) (lf 139273)) (lf 129204361732267) (lf 6778560579) (lf 1008928926708908190)) (node (node (lf 252219172996694024) (lf 12482723845) (lf 252219172996694024) (lf 252219172996694024)) (lf 62126769446953) (lf 58829979639883) (lf 130857454854310)) (node (node (lf 2080595991) (lf 12482723857) (lf 2080595991) (lf 2080595991)) (lf 12953526455) (lf 53331750395977) (lf 7584210991))) (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 131954281152576) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260897) (lf 122060556427466)) (node (node (lf 3025491222364862709779) (lf 3211591) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094009387) (lf 56630687899719) (lf 141302345490649)) (node (node (lf 7969822190145161576584) (lf 15704342533) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8855234388183685070992) (lf 1053955576194228418) (lf 61030211084331)) (node (node (lf 14966841503) (lf 15704342545) (lf 14966841503) (lf 14966841503)) (lf 34638576115755) (lf 132506252353737) (lf 1080995317913796782))) (node (node (node (lf 630829) (lf 3227925) (lf 630829) (lf 630829)) (node (lf 22542605918217) (lf 128657222615126) (lf 22542605918217) (lf 22542605918217)) (lf 106115691323553) (lf 6510321693)) (node (node (lf 30238247673875) (lf 3342685) (lf 30238247673875) (lf 30238247673875)) (lf 15906349229) (lf 127008023109831) (lf 9445746396616225063072)) (node (node (lf 120409073901723) (lf 12214255623) (lf 120409073901723) (lf 120409073901723)) (lf 34638441930775) (lf 15906480331) (lf 130857655943338)) (node (node (lf 123705863954585) (lf 10201366552) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 5570600981) (lf 141303419363561)))) (node (node (node (node (lf 1204357) (lf 679987) (lf 1204357) (lf 1204357)) (node (lf 3615787041520735256611) (lf 109963377180726) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738356244527) (lf 999917878962077846)) (node (node (lf 9961593105864873607174) (lf 3162407) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 983140) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 6376087631)) (node (node (lf 6715326495144419672198) (lf 1089543) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16040452267) (lf 128107668906181) (lf 61029808365639)) (node (node (lf 14832345243) (lf 16107044871) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 14966989007) (lf 132507057873069))) (node (node (node (lf 1220741) (lf 17248944320) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 52233044189259)) (node (node (lf 1187977) (lf 3211577) (lf 1187977) (lf 1187977)) (lf 102816082649251) (lf 6778626117) (lf 53332690051153)) (node (node (lf 101715094462613) (lf 13422362629) (lf 101715094462613) (lf 101715094462613)) (lf 91882494649641645356941328) (lf 12175328519692063703115) (lf 130857387475110)) (node (node (lf 6375596055) (lf 13422362641) (lf 6375596055) (lf 6375596055)) (lf 106115288719513) (lf 101553310987325458780586000) (lf 7449960495))) (node (node (node (lf 79791760605864921497911300) (lf 3195149) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 119860189937736) (lf 127005875314855) (lf 127005875314855)) (lf 292768064666533936) (lf 122060489179290)) (node (node (lf 84672462880915) (lf 3162443) (lf 84672462880915) (lf 84672462880915)) (lf 7315267629) (lf 98530627489893313900199942) (lf 141302345490593)) (node (node (lf 50031738707987) (lf 983045) (lf 50031738707987) (lf 50031738707987)) (lf 3691405331) (lf 5167996997) (lf 495455339820105770)) (node (node (lf 53328528793625) (lf 983057) (lf 53328528793625) (lf 53328528793625)) (lf 279256166205571098) (lf 8855446076609906933904) (lf 1974385))) (node (node (node (lf 1679505) (lf 3227927) (lf 1679505) (lf 1679505)) (node (lf 252227970163589156) (lf 123159932829786) (lf 252227970163589156) (lf 252227970163589156)) (lf 141300197728433) (lf 8389369885)) (node (node (lf 47832447000599) (lf 3318163) (lf 47832447000599) (lf 47832447000599)) (lf 3288719399) (lf 1646665) (lf 6778806307)) (node (node (lf 981886983952629915) (lf 12885426183) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638307581975) (lf 14832738501) (lf 62129722712109)) (node (node (lf 123708011454621) (lf 10201530392) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860077) (lf 5503483924) (lf 141303419347177)))) (node (node (node (node (lf 1335431) (lf 8389492796) (lf 1335431) (lf 1335431)) (node (lf 93469629776035) (lf 12214632502) (lf 93469629776035) (lf 93469629776035)) (lf 35738356211743) (lf 122060220711062)) (node (node (lf 1302663) (lf 3162411) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 15436021862) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 105784551419033653416149022)) (node (node (lf 18143619768341) (lf 1089553) (lf 18143619768341) (lf 18143619768341)) (lf 8781505959783715651750) (lf 7969930299079227113608) (lf 60480052543526)) (node (node (lf 14832345237) (lf 1015815) (lf 14832345237) (lf 14832345237)) (lf 31339772715033) (lf 16040714443) (lf 131957301805228))) (node (node (node (lf 73735) (lf 3195139) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 12483264570) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 423388948615282762)) (node (node (lf 1204243) (lf 3277119) (lf 1204243) (lf 1204243)) (lf 837765199746654370) (lf 109964384813188) (lf 53332622934096)) (node (node (lf 88520954912905) (lf 14630469637) (lf 88520954912905) (lf 88520954912905)) (lf 106114751783081) (lf 120410282221763) (lf 132506789159081)) (node (node (lf 10805829783) (lf 14630469649) (lf 10805829783) (lf 10805829783)) (lf 12416524441) (lf 114912858317001) (lf 132507192090855))) (node (node (node (lf 7379454313395251101828) (lf 3326221) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 128656283091016) (lf 127005875364007) (lf 127005875364007)) (lf 292766964886405152) (lf 53332555816989)) (node (node (lf 1946361877) (lf 3342667) (lf 1946361877) (lf 1946361877)) (lf 11879686315) (lf 118210990497987) (lf 141302345474257)) (node (node (lf 87421711769747) (lf 139271) (lf 87421711769747) (lf 87421711769747)) (lf 1548473) (lf 6241787981) (lf 131407546245323)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (lf 105016045559963) (lf 679955) (lf 62129789829200))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 131956025983066) (lf 97318121824421) (lf 97318121824421)) (lf 7121298999747529801888) (lf 121510666272924)) (node (node (lf 84023517438318590189256710) (lf 3309933) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228243499) (lf 43985364631620) (lf 7181459523)) (node (node (lf 4093878299) (lf 14362001415) (lf 4093878299) (lf 4093878299)) (lf 279253966913847318) (lf 1695823) (lf 68726792478797)) (node (node (lf 8265006124671624773776) (lf 105564391079976) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11658630518499585654812) (lf 52232641470535) (lf 141303419347121)))) (node (node (node (node (lf 1597603) (lf 7449862207) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 12214796342) (lf 55528357437477) (lf 55528357437477)) (lf 4228341815) (lf 123709622395033)) (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 15704490090) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 123710025162959)) (node (node (lf 18143619751945) (lf 11274616837) (lf 18143619751945) (lf 18143619751945)) (lf 62126769446959) (lf 8560262142083443753096) (lf 131407277777063)) (node (node (lf 2214846491) (lf 11274616849) (lf 2214846491) (lf 2214846491)) (lf 66524816023593) (lf 8781650092566125297862) (lf 7584211047))) (node (node (node (lf 1122439) (lf 3260675) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 123158187999296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 864796144030826654) (lf 423388398255423514)) (node (node (lf 1812127763) (lf 3195205) (lf 1812127763) (lf 1812127763)) (lf 1053944579064422562) (lf 47833655337027) (lf 123710025212121)) (node (node (lf 6789122479188201341064) (lf 819205) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030833321) (lf 129206509461699) (lf 131957033337000)) (node (node (lf 12819095707) (lf 819217) (lf 12819095707) (lf 12819095707)) (lf 34638710399027) (lf 132506252353743) (lf 132507192058031))) (node (node (node (lf 237573) (lf 3260687) (lf 237573) (lf 237573)) (node (lf 8486322024707295297670) (lf 119861129461846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744829) (lf 68725718605901)) (node (node (lf 10537312403) (lf 3342673) (lf 10537312403) (lf 10537312403)) (lf 11879686309) (lf 127008023060679) (lf 8302034753247350751392)) (node (node (lf 120407060603027) (lf 10200743943) (lf 120407060603027) (lf 120407060603027)) (lf 1548437) (lf 7315628109) (lf 130857723322570)) (node (node (lf 87046201075363972919820304) (lf 109961363914776) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 104466222637210) (lf 6107586627) (lf 62129655382064))) (node (node (node (lf 253969) (lf 3244321) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 126458870415456) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933327044768) (lf 6510338139)) (node (node (lf 118207768879251) (lf 3285391) (lf 118207768879251) (lf 118207768879251)) (lf 7449600047) (lf 43985364615176) (lf 55531981545509)) (node (node (lf 6241394717) (lf 15033171975) (lf 6241394717) (lf 6241394717)) (lf 101717107859607) (lf 5302214727) (lf 62129722662957)) (node (node (lf 2617548835) (lf 11275108392) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 51682885648454) (lf 9445818464107210014928))))) (node (node (node (node (node (lf 548883) (lf 9445818463007429755056) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 11275305000) (lf 3422871587) (lf 3422871587)) (lf 864795044787617948) (lf 119311441649815)) (node (node (lf 647175) (lf 3195173) (lf 647175) (lf 647175)) (node (lf 128104984289417) (lf 15435874404) (lf 128104984289417) (lf 128104984289417)) (lf 5570601027) (lf 6510338079)) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (lf 16040468655) (lf 128107668906183) (lf 486444291670442020)) (node (node (lf 10805813403) (lf 15436144742) (lf 10805813403) (lf 10805813403)) (lf 101167352037526) (lf 7449862223) (lf 110016382146554406048989228))) (node (node (node (lf 303109) (lf 7382745150) (lf 303109) (lf 303109)) (node (lf 11611185315) (lf 119859250413626) (lf 11611185315) (lf 11611185315)) (lf 96111964126363120197550110) (lf 123159866572952)) (node (node (lf 270353) (lf 3277107) (lf 270353) (lf 270353)) (lf 102815948431523) (lf 5167980613) (lf 1008928926440472734)) (node (node (lf 252219172996677640) (lf 12483338298) (lf 252219172996677640) (lf 252219172996677640)) (lf 91880723694654925561987088) (lf 58829979607107) (lf 1071984270166769830)) (node (node (lf 4228112411) (lf 12483436602) (lf 4228112411) (lf 4228112411)) (lf 12416639145) (lf 62127843418185) (lf 7449960551))) (node (node (node (lf 40134926082057) (lf 3293449) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 12885884992) (lf 127004935774371) (lf 127004935774371)) (lf 35738356162593) (lf 999920078253801626)) (node (node (lf 10134659219) (lf 3227975) (lf 10134659219) (lf 10134659219)) (lf 7315234859) (lf 56630151012419) (lf 123710025179297)) (node (node (lf 7969822190145161560200) (lf 15704563818) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8855301943827497320592) (lf 1053962173398221003) (lf 59930565173323)) (node (node (lf 8191210140627843104918) (lf 15704662122) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115739) (lf 8265082710607389065360) (lf 1080995317913600174))) (node (node (node (lf 9887797121271134814212) (lf 3277077) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 131955757547606) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744817) (lf 68725987057741)) (node (node (lf 47830433718291) (lf 3162463) (lf 47830433718291) (lf 47830433718291)) (lf 8707709976289488486564) (lf 7896134315035445444742) (lf 6913040483)) (node (node (lf 120409073868947) (lf 12214919222) (lf 120409073868947) (lf 120409073868947)) (lf 34638307680295) (lf 14027432133) (lf 1941613)) (node (node (lf 123708011454623) (lf 126454038577176) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026797) (lf 6241689621) (lf 132507192074449)))) (node (node (node (node (lf 1335429) (lf 6577340466) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 117659958689846) (lf 11208532131) (lf 11208532131)) (lf 35738356244511) (lf 122060287959190)) (node (node (lf 1302673) (lf 3211559) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 1015908) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644359235) (lf 6376087583)) (node (node (lf 7895918115861830975622) (lf 1106053) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819226791) (lf 128106595131529) (lf 61029808365607)) (node (node (lf 10805813397) (lf 16107233392) (lf 10805813397) (lf 10805813397)) (lf 35737953558569) (lf 16040730831) (lf 131957302051020))) (node (node (node (lf 1351813) (lf 17248813248) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 128655343566906) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372719) (lf 52233044189211)) (node (node (lf 1319057) (lf 3309881) (lf 1319057) (lf 1319057)) (lf 129204361715875) (lf 97926681079912863791333380) (lf 53332690051105)) (node (node (lf 119307280507029) (lf 13422862408) (lf 119307280507029) (lf 119307280507029)) (lf 97318524526761) (lf 113813212455107) (lf 132506789404873)) (node (node (lf 6375858207) (lf 13422960712) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 101553901283135817486237712) (lf 7449927759))) (node (node (node (lf 110512261243017) (lf 3244301) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 123158724870216) (lf 100617059360931) (lf 100617059360931)) (lf 292768064666533920) (lf 1810525)) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (lf 4094009381) (lf 98531217785703672605851654) (lf 123709890961617)) (node (node (lf 10404224882845128286226) (lf 1089656) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959840803) (lf 6241755211) (lf 495455339819909162)) (node (node (lf 53330676293663) (lf 1187960) (lf 53330676293663) (lf 53330676293663)) (lf 270248416591036442) (lf 712787) (lf 62129856946257))) (node (node (node (lf 1286277) (lf 3277079) (lf 1286277) (lf 1286277)) (node (lf 252224121671548936) (lf 14630551642) (lf 252224121671548936) (lf 252224121671548936)) (lf 141300197728417) (lf 105181121531399715726917660)) (node (node (lf 47832446984211) (lf 3342687) (lf 47832446984211) (lf 47832446984211)) (lf 4228259887) (lf 44535120453701) (lf 7181492323)) (node (node (lf 1286173) (lf 12886007872) (lf 1286173) (lf 1286173)) (lf 279253966913945638) (lf 15906480325) (lf 68726792478821)) (node (node (lf 123708011454617) (lf 10201563160) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860061) (lf 50583038361620) (lf 132507057856721)))) (node (node (node (node (lf 1597575) (lf 8389361724) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 126456051843126) (lf 1351717) (lf 1351717)) (lf 4362592311) (lf 123709622509769)) (node (node (lf 1433735) (lf 3195179) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 15436054630) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 123710025195735)) (node (node (lf 13745439023113) (lf 1187973) (lf 13745439023113) (lf 13745439023113)) (lf 1450033) (lf 8560226109437932765320) (lf 56631426072614)) (node (node (lf 14832607389) (lf 1106044) (lf 14832607389) (lf 14832607389)) (lf 66524279136297) (lf 14966972615) (lf 1957999))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 109964048269376) (lf 56628540153895) (lf 56628540153895)) (lf 864796144299327662) (lf 423388948615282714)) (node (node (lf 1543675923) (lf 3309887) (lf 1543675923) (lf 1543675923)) (lf 1053937981860438178) (lf 112163408068740) (lf 53332622934048)) (node (node (lf 119307817394325) (lf 14630821978) (lf 119307817394325) (lf 119307817394325)) (lf 132503030849705) (lf 129206375243971) (lf 131957033582792)) (node (node (lf 12819112095) (lf 14630920282) (lf 12819112095) (lf 12819112095)) (lf 106115288604825) (lf 132505178595533) (lf 132507192090831))) (node (node (node (lf 237585) (lf 3162383) (lf 237585) (lf 237585)) (node (lf 6715398561535624495238) (lf 131954818023496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421881) (lf 6241869901)) (node (node (lf 10182728842672787832836) (lf 3178833) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11611234469) (lf 127007083520195) (lf 123709890896033)) (node (node (lf 102815008792731) (lf 1187847) (lf 102815008792731) (lf 102815008792731)) (lf 1515685) (lf 7315529805) (lf 131407546245291)) (node (node (lf 53330676293657) (lf 100065759117336) (lf 53330676293657) (lf 53330676293657)) (lf 103916399583387) (lf 6107619411) (lf 62129789829168))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (node (lf 92919941079177) (lf 14630715482) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545776) (lf 123160135041180)) (node (node (lf 84023517546408279781031942) (lf 3342701) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7449468971) (lf 360328107062231048) (lf 7181459491)) (node (node (lf 6241361947) (lf 14362402902) (lf 6241361947) (lf 6241361947)) (lf 279253416822489110) (lf 5436465223) (lf 68726792478765)) (node (node (lf 8265006124671624741008) (lf 117659019165736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 11658900734477227884572) (lf 52232641470487) (lf 141303419314385)))) (node (node (node (node (lf 873787397950718084) (lf 901214) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773096719422698307588) (lf 12214829110) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 4228341807) (lf 123159866687688)) (node (node (lf 1695919) (lf 3309873) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 16107110512) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4899512387) (lf 123710025162911)) (node (node (lf 31337759285257) (lf 11275378728) (lf 31337759285257) (lf 31337759285257)) (lf 35737416605737) (lf 1663051) (lf 128108608413863)) (node (node (lf 2214846487) (lf 11275477032) (lf 2214846487) (lf 2214846487)) (lf 66524816023577) (lf 1712209) (lf 62129856897103))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 12885721152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 860289795624386718) (lf 122610379350171)) (node (node (lf 3422740499) (lf 3227973) (lf 3422740499) (lf 3422740499)) (lf 1417261) (lf 56629748359235) (lf 123710025212113)) (node (node (lf 7969714099905612644488) (lf 1089636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607917) (lf 129207314800843) (lf 1925227)) (node (node (lf 14966579355) (lf 1187940) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 123709085556937) (lf 131407411994831))) (node (node (node (lf 368645) (lf 3293455) (lf 368645) (lf 368645)) (node (lf 1384489) (lf 123159664394326) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 68725718605853)) (node (node (lf 10537345173) (lf 3178845) (lf 10537345173) (lf 10537345173)) (lf 12685025453) (lf 118211393151171) (lf 9445746397716005191840)) (node (node (lf 120409073885339) (lf 10201653272) (lf 120409073885339) (lf 120409073885339)) (lf 1351829) (lf 14027432139) (lf 130857723322538)) (node (node (lf 88521357631641) (lf 117657945423896) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844155546) (lf 6107586579) (lf 132507192107241))) (node (node (node (lf 385041) (lf 3277089) (lf 385041) (lf 385041)) (node (lf 128104447402121) (lf 128657893703776) (lf 128104447402121) (lf 128104447402121)) (lf 9445602263833815416992) (lf 53332690001999)) (node (node (lf 100615985504407) (lf 3309935) (lf 100615985504407) (lf 100615985504407)) (lf 4058562945784431853606) (lf 119310502125765) (lf 59930162274341)) (node (node (lf 4093878293) (lf 15033491552) (lf 4093878293) (lf 4093878293)) (lf 105015642742935) (lf 6375989323) (lf 68727060930637)) (node (node (lf 2885984291) (lf 126455112319016) (lf 2885984291) (lf 2885984291)) (lf 12685107373) (lf 51682885648406) (lf 9445818464107210014896))))))
set_option maxRecDepth 524288 in
private def p2473922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fb64ab89130146034406a8abe97d70d244074be98f2e1c8a5f3c6e917cb1da43804be388120e2a41ac90710692f8620b89aa97bf075442cc85901192f765e7875097b70b3c164845497b31d4c3a685510a512f5e3d38b7697ab1e9c38a4bd381c618525e8c769177d2f2639987229097212c0334bc388122082419c76f10250f0e4e989c7137e1dbc1e189bb1033198c40943c393a6271c1e189b30c2e2f0c4d743c397921b1440c89c713a6244c05185cf137e1ba43b787010e06203c4098815095a0b3c10086590cda26dc03386451096147c4198adf0ea222541e18bcf85ee0a725e6c40907b520c64198830979710241f2847a9793206405980af0dc219e44e380b100da01ac40f87970f36272c5e3c79310052f1626285fc9033271c4e989571226028c03680690c9e19dc5e289af0c2e18744d9899b0b9e26fc374876f0bd217ac25684a501aa03444078703103208041678abe978b271c5e1c9bf0dd22f063b78bbf89561c0214dc08d0f66217c47688fe829b0a5c14d86370c6a052c0a685270a422afa466c90511992ef624b8561096d2eee1d58bb9849a0a425dbc7bd04a21c925dac3ab07052e2e2728b8a976715c43c94bb189c62ec439186150f7a1eec08580a09763007427187230e521ef412b4baf8ada12da5d6c7bd10092eae0238126975316542c48804974f0edc0f78144974b18743714ba389b61c8a5d0c69d0db52e7e33c8b9a973b1cbc3924b9b8f2e207a5ccc34108ed2e5e1128b9584860a3a5c9c4d90c212e461228386971f1a745c6c4d90c252e2e3dd872297132ce41c54b8789ba18425c2c22d0e592e0e129838696f719ec35b4b49969225445aa8001123218645bd4b81883a2cea5bfc9450ede24f25bec2f108a52d264a88b5501c62d245bdcb2d12712dde20b882096e708b43924b55966624c25a7c68110752d2e20b844c962b19e441dc417104513de046842710ba23f445a426b8dde0176262871280032ccc4a6826b124213dc49480e3074a0e1c00083a1123a0934588400184d6248427b892901c62c84204805d1222009401180011212208c09381ad16ee03dc0ee8869120a21e227bc83b129a0e7c49880e30052009401181270392075c49c85f116922bbc3278617126a24b434b84f6907725341cf826b124224c40718025004600044848127033e075c07b893910da20ec42d8b1512822d243628b550c292c7e2bc8b4a962b2c54204838b070a08b41d38b1e96330ec459a426b969e09aa473c3b1163109ae0118025129a0e640748b731252049c0e4805d122209ac41088230b0e2ddc0ee88791066239c577869484d7009c011840906da107449283f908f611e418b83b104d52dd648288e689ef185437084bb0b3e13da5a7c93116ea2d3a5aac029004612ec26e84f912592d3e0118025129a0e64093892901d2038c02e8911005224245bd893903ba20a443c89491066215c5a78821103e108c0468b230b0615e430b8b54969f24444848b4e96f7008c012894d0732049c0e480270d5620ac5bb882308120db420e892507f22de4137891c96f30ec41a0847496ef00a401286af0be12dd6074894d16e70e6401480250046049c0eb85ed15de20344888909082e2084411836f0b0e1a5417d886191de20fe046883f10c12dc641284530fa61ae25b7c5ab0d712db60b3864c965b00a40128b2c96d71ebc40f4b698d0a20925b3c76710292d963ce8b638dce1c4a5b0c4c516bf1b9c38b4b5d8dce1e7438a4b5b88520e125acc24d0e492d5e3d8882096ab13dc4964b5389ba1c8a5a8c30f01412d3e3d187a501192d3634286b9169715ec40f4b4995de24d45a3c6970c1d2d1626e861290e324144384b43838a10f25a0c8230b0e2082439c90710e52cfe2048b3a967b1de45744b3b8d02208a59cc40910452cde3d1881e966b0d0423e426b84d62472599c029004a173c2f64b3187d6205a597c6a10a7e1932596c6630be12cae33c881e9653138c30a4b27849a0e1a592c67d10452c8e33c860e963f2c7c48e4b21874a0e1258fc027004609ba58ec6a30c292c564888909104620842c38b14963719e44114b19868211fa58bc79710410e061d38380962b1ec40464b13874e0e1a588c93d160a2502587c6ef161b1e9c3894b0b8f3a2082582c6e716092c263bc893c960f20242f64b058052009c3824b0389861c4a580c6e70e092bfe208844c9123240c4484afd85f6208257dc5fd15f3161440f4af7899617f42c3871295eb13743944af3804e008c13948c79206231a578c6ef101d2bbe01480250ba217b2576c029004613e42bb84fc95d712ac3824ae98dce1c0a573c5d1101d0bae175829c95bb166456e4ae585661d92571c6e90ed21d32570c7b50ec92b7e374876f0e952b7618980a095b71504159801e95b31ba43a94ad781e203bc56ac23904762abe557800a95a7055c1ee4ad182ce1922567c4a50e012b360768370959708dc1b74ac98ebe1d94172856500f52b1e30d8610958b0c3c10a484d80ce076c426890710f5216642c8ac380ce20de41b884c906320c40054ac18a821d8a55fc00b00ce20c4482884a957b215c48288d695771c5c53e4ab987f20f7255bc41d10412ad626e860a956712ac5274ab18a76126a557c08d106a241c42c4aad90b20232555c4970eb92aa60818610954f282c552c39d13e1) (q (ReplayFast.packedGroup 6 0x7e2029c03d00a50bae16082ea83e702bc0f94add80862b72086c03f0219043e01f810e84af010412b4111807e04421a3c0b1068d07d605781f484b7010412d425d8082097212cc04104b112de01884b6896700c425944b9806212e2115c02f0455336e0578cda992b158464a4bbd80622ef26a0c80b0696087c3814d3f809e051269ec53f0ec534ee2da85149a7313943964d378dc21b6c0f786229a6b07a423f4d338ffe163c4034d318a7e1912697c53f0f7e1d72696c04f0a3534ae29f859c9a53137430b85129a4f137430a4d2588462082691c04f028d34862cd85990c29347e0b283dc9a3b09d43924d1b85460c5268cc1bf07b9345e3c5878d00f5345615583da90af215c0464d1385b60ada688c6e90f65343e17e82fb06dd34362128d0b8d0e208a429c06711da214a684c6890bae17f2683c8090e0134163b588149a071ffc2b588049a03199c4094cff89ba2f2241ac835001533f607184bb0c2520de1938067106e227245fc903117d33ee15883da99f30f941ed4cf78f3a301a67ac80d184922f648388bc99e7013c09e4cf184260f6a677c653102533b6366847499d708e4379871499d319f4673c7a7103d33962d78abd957a0232671c67d103d338615983da99bf185c66ec6790c15335e25d8cd699b706cc0c381f29997332c3894cd9893a335e2cf851499ab0f9440a4cd38ef22052668c7790fad333e26f860a999b14f424d4ccb90121802664c8290b8a2012663c0e307112b261f183db03162b22662c3f908e91e463b3875e8f1f1e3c03c8790918724144614cc3849a0e0a660c24d176932fe1a4841d079532f655b882119771044505443984a60e2a21bc439013610da65cc4c50c0532de334881702f61ada65ac42519671a4c4114cb1886a2b72657c6510cfa30da656c5770bf932ae0e2843a995310c407f8384994f28bc1f58a42994b15ac2e34ca38dce2efa650c34908160dba64fc4ab14992d460208b50993b17446104c9b8382185264cc6e70dd22a4242bc90510ad325624b85449927270c63ec9d3137e1b4432785cf0bd212ac4d788130ef2272c3978c7091f3241447c4c73811a03cc42e88fd10dd31ae3b3881298b308b438b4c53864a1f7261dc0b3015a12ec2628c5897e3173c6104bd18dd22f425f0c5fb09f52b6e32788128da3273c4d989d318762f84034806d0cee193c409881705a61d9c63e89cb18d61af448b895b0da220a4307860b135604240818b311336269c56d84e309ba007c4d789bf03f612ac3c185e917e217c256dc4bb1386314c48b895b18e61c4c3d389c70eba2b6c3af4c7393861e5c62987129877274c63e89cb18d61af405980b1015e0244034891712b6024c036864f1026205c3b38c7507ca200c4e187cb0f2e2084204847b13562cc461d89a70c82059c1ed82b3003e26fc33b86e70dc61c4c30b84bb0972126a5f0c9d318fa272c32789a318e602cc05880af1026205c3b383e510061e5c5f0882098eb02cc058876710061ed464989c698e7268c63e89cb0d7a01a4036864f192a31cc33b86d11052183c30589ab01c6137420b89af06e2203463a85e899271dbc4df4c73934631f44e5806900da31cc20b8c92992f1bbc3d38c42992b31f44e5806900da0e4c649c677105226aa639cc7301c61af4034806d0c1e1b4433b4c7393a61af4048808f0c9e324c4d5843d105e1b4430789a307262cc44d3881707ca31cc1ba89c3016202bc056822d046e267c1da828906be051a649cc7d139601a403688290ced2e163cb8b849923266c08189a2991f2f2c4104c8d881211ea5f0c40908f62f82645c41d06e1322625584f498f331e44e94c878036138c0868614990b1d9c641c7970ebd32062558c7f8ef217a44048bbe98fb274c3278c7898f712ac2f84c7998a226fa63bc3b708e931d625589be98e7023c4ad810d01960f7261ec797187931c605980b10ece1dbc40087b5138d31be1238724987710242088c3a98db16ac27a4c6b80d201b433a4c6988222082633c7690dd21c0a632c36d0e31216e42d808c98c713143004c6181c604f262fc7971005317620e882298b71dac4094c598a2a26ba62bc5d71849315639789c318a71b9c4df4c518ef2204a627c7c90eb9313622286b698972e6c4014c498f3a207a623c7670e0131163738c43846e1c52620c5ab0d6930fe08183ad028930f63cd875d138d30a608181448d7b1af403680690cee1a5c33a46bd8cf2193c049808f0d4e1aa435e863f1852274c4d58823102e102420883e518770f744d34c398b9e2f1261ac0af015a0e341cf8145133530a661a89b3185219e43278c391336173c05880af184a268c1d2847f07ca205c4e94c39815e02b409f80cf182530d6049808f186930de0eb86b6986b1b043534c3387ca205a618c3f9087d30be1928270985b12ec28a4c2b8b9e19e42ff4c298cf2038c4d98c278b9e17fa612c0ed0bfd308e19287d6984312ac2f44c1f8f2e200260ec64f0dc1306e2e785e898331e6c40f4c178976145a60ac6810d69304e2e785ea9823094c3964c0f84a61ca2606c4111649302e3cd8c0698131e5c603c681103d301620b836e980716ac3ea4c018b561f725ffc3a508fd2ff6254870097f717644184bf983ae10442274bf78ba6175455f4bf58dd21dc4256870097e709a40934bf18ba62fb25f7c76f1029) (ReplayFast.packedGroup 6 0x1a442ff4afb8d222bea71ac5850bf938ce3488b6a9bef1a146fb44a390ae128c5564e31895a2162717c0d5024d38b630a8e2b895612ec27a40d390ae2ab46e48e130bd617a425684a51096034c41a4e29895613e2713c72f16a5389670985e89c471b9c5754e2190ae2ab46e48e1d1c3f384c2f54e1d81aa0344251c84b094620d270dc8a31559386626e872c9c2f1bb437588349c2b29f43d38a7e9c27174c2ea88349c23084c15a4b2381c62c8a707c103170d38363408c269c17381c12986150d4237a2704c4bb16c52e1e30d8b869c0f094c2728de89c0b12ac2f64e03814a02a41394e01895617a44048aea9bff0bc417d826c9bfb12244074dfb8bd617c46e384ad109537e642b8aad1096372425685f08947174c25185e89b270dc46878d9301e937de58f86b49beb12ac3844df38f3a29026f8ca8b0f362a226f7ca430f3629126f6c6e914c937ae154875e9bd3005c00980409bcf011c1384de5823a09c26f1c74d0aa21d4a6f0c04709f9377e3bd85a90fa91dc637487710e993776550879d152d376e37886f3155d37663d688209baf195c6c64dd589ba1cbc6e9c7b50e4537463cd8ab69b9f29f43ce8a809b9b154c35d4dcb862e1f6a6e4c6650cc22b0a2f2c8090bca1c126e3c5d30baa20c26e2c6610b49370e2ef88389b83216c43680f69b7f1e2403388f69b7b120c2684dbb8842208a6dcc9c1130a21626dbc0471b6b075c0924db38206183a6d8c5dd101d36be11a8231155d16962d286b49b5b0c942264dab82060e12120c27304e207f41204da9864a259a6d3c3250fb5369618c88589b47162c2e34da186361f6a6cfc421083e21626cec0e30709366e432884e9b3315744254d978156029c35c49b7936e005c009801511c1361e6c3814e9b2b12942674d9390da216a6c8c1d9107a21fa6c7c6611b1b12b42f44d8b8dce29c26c4c4111045361e4398aac9b0b3614536868914bd361633e868114b9360e1a4836e9b0316342cb851a9aff0fac2264d7d85662b222d1c5a90b4621626bdc0ed0c0535e66bc89f10742275a6bcc399072e27526bbc4970c9535d650c876f142935ce1d0804704e535c60dc81f29adf0c3418882149adb09443964d6b943a31745194d698566345c3af4d679a2e1d726b2c72f0e45358e2cb859309353586021803f0c21357e2cb84ea97ab1bbc5ea4d5194fe194c5394cbb997635426aec411083a282a65dc82318ba32ea6adca1b183228626acc7990e95355e0df81689aab32646a9c76f0e013546510883b1411353e48588fd1a9b1ba43804d459a8a2a643b78a8a9a97026c3534d498fca1fb43ae4d478386044202ac0ad00a935163b587791511265e4f080ed1421264e0848384931f0d14170898b85aa1d7a4c3c7250e5a141c39e498380ee05a24bfc04300821cb24bdc6e7046e203c38b85f98bf20dca4bbc75d12d61e524b9c213070525be2a0849a92d71d7416d876492cf075c1cd845492c70d24205838f1595257e10e8ae8803f252c00f495b926625aa4acc92b12cd254e4918962926f254c4af49179276256a487c94f12b1242e4a3890a920f24bc483490592362412481c943120523f649f88fc91e7247c47948ed924e23b2470c93711c1028648b80a091a7245c46948cf922a233a01ec02b007900ce48680329173008445c405580560152028c02b00a1014e0158052809702940254049814a0122026c0a50099012e01a804a809300d4024404d806a0132050c90f0141005e00b80a0802b005405040138026028200fc98f003d25ae4bb801e92cf25bc00f496392ce007a4afc997003d256e4bf801e92b3264c00f490b9316007a483c973003d24164af801e9207261c00f48fd9306007a479c963003d23b64b5801e91c325ec00f48d392b6007a467c959003d025e04b801e812b025400f40438086007a020c041003d00f601e801e806700cc00f48b99216007a04cc099003d00fe01f801e80cf22e403348839172220a424c8b910910236476808c919323b4469488191da2202423c8ed108d214647e8850907b23f441e400b91fa002a454c8fd11912176481885c9073240c41c488992062222436c90310d921964818864908b240c42248a1920e2282453c90711e5229648388e09147241c4674897920e225a443c907110d217e482885e912b241444a488d920a2232434c90510d10d4e45383529143228c1a9485f91420d4a42ec8a506a521564548352811b217c046485190ba0232033c85500cd213e4278066907b2144033400b907a002a41cc83900152ec600b8bb095af00dc56b4ad580722b52643c017190d32c60218cb09a870eb465440f5806e03d2195c0a906550ca60548328865b02a419641d9814e07620eec0a703b9076e05381da864f02a41934221804e088210fc027043d03de01b80f681e700dc079423f807208fa11ec0390479090601c8240899b00ec26644d180761342267c03b099d12be01484ae8b5b02ac2d6404b8046012a024c023009116c605585b08b5f02ac2d745b3815616ca026c0230099035e01280d6994b02cc6524baf80622eba2e6c0b30b9913ae02184ea89cf010c27344e9808613a225ac0310969015601e80548b8f02cc2e345cb8166172a2e4c0b30b91038601680e0868b02c41a2434381620d0a0f8c0af03e107de05781f680a300f402841f9815e))) (q (q (ReplayFast.packedGroup 6 0x1cb426d85910b161cf45708bc69f830f947dfc64f102d3ef63d588569f772c7c2d64fb98b221cb27dbc42506e23ed60d688229f6715644094fb18172053a7d7c42501d20dc2254c4a90aaa13d2765c0310056171430b851c89e7049c27985ae9cab19f44118637081205241ee4d47907a22ca47fc011001e003449b892711fe253c491841d069200b40158011001e00340178ecb071a0e641b0891b07ca07bc78c861d127e04f430c892f0222351c49984ab0376173c2f4864f1caa3da2765c41d069224544868021058e208462e8b4106e20dbc68781ad011a215c44c893f1d960fbc42587831f5b19ac4094ecb87922fbc7654f19805a00ac78c48ff9276249c491841d0692110448a890d005a00440078021001a00bc3318c3306c20e341d883b311e624144098ebb058e34344108b411a1e23fa7d5c4850a513ea6628893e88af00b4015845b08ae04f271dc6831c753e9e07885fe9f4b20f445983f49f470fe41ed4fa1871a0a227b5c0e302063daa685c4211a153e7e3448c2696d31e8c5b44f9d808e24ba7cdc45302f611327ccc5530aaa306a7cbcf95089e05f40bc8c129f2b060c0bf8c129f27186c3074f918f463e3e342881e9f1b120c2674b378d222cda7c5c24b066a0c527c4c249085e0e227c3c4231a1e20827c2c2b10ebd3e0e09f891a9f03145c4834f7f9ef2204a7bec809122a2434010866b0cda178438087050f0a086c5fb4f7b8dfa17b27bcc80f0df217a27bbc5af1eeb074c35d4c85990a242a7b6c02b005e3db27b9c1bf07bd3dc60e0813c9edf072409e4f6d86820a4a7b5cc2712653da632488e09ecf371c442821e9ecb1c9418183429ec71e5c55b4f618e461ca43de82569ebf1bac37688309ebb0c941364f5b8f3a1f5a7acc01f09de240a7abc68910753d56277801e9ea70bf442c4f518e2e03ac6d74f4f8ef2007a7a6c4ad1e97129455f4f498cc6205a7a3c5cf18493d16016802b03c603fc09e4f43837207d27a0c78507e2206a79fc07700ea1e4a79ec4c909962aba79dc49509d53ce60c683e09e6f0f7416c83e29e6b06cc36e42f385e6081414e4d1387ba0f841858d129e670fcc0e884549e630dc478e841510ad3b5e40a881307e60fc42aa8ed69e5f26ec00a8013122d3cb6324864d032e158c03d4f2b8f0a2052277c6e70f3a13bc3894f2780763caa277c79d103e160c277803b10423c9c0d786e70ef23b9c3ea8857107e235c46587010b06120c2a984cd0d0216b2795cac31e4113be3ce86e70ef21f5427787009e53060c1658ac29e4f0be45ae4f25901e0dc41b786f101ca03a456a4f2383760432790c5831e3f06bc5564f1d86e20be41b944bd8bb212f43004f1b802a005c01f4f1983de051a78bc68d16d53c563da87248e831d043c34ba18b7a2e82789c0ab014a13f44d64f118d1a207a787c32b04813c363448a609e17170c3724f098ba218da783c33f10053c16195826c9e0707fc161829e9e03133c3004eff8ef21f7216fc2df06893bf63bc87d49df70f243a288209df319b43358d9e9def197432f8d9e9deb011c7144ef38a0212542594edf9dbe2ab2430c8610d293bc624c859109cd3bbe40f8c190f3a2a42776c8d70b593bae34f869d1bd13ba606785ec9dcf02ac05487da9dcb107c7614ee3894e13d276fce17101d1af676f80af01661af43724c3f83de186461f4ee18dd2203a76fc0af01661b8a76ec03b006e180276dc79b10413b66420804a9daf16b476ac06711b93b4e25386570bd13b4630c8db29d9f21fc0ee4ecd963e160c27d4be197c20492765c205053d3b2630b8ab49d8f198c5984ec58e2620242fe47918f221f72761c7a510413b0642b8ebf9d623aec4258ebd8cce1dfc4094ebb8cd23ae61f788169d6f1e0475ac3210fb93ace65b85a510953ac61f68eaf8f022052756c2f105f609c2755c3ed10293aa63bb88149d4f0e6c0eb84529d4b186c6d94ea384363882750c6f304621c5274fc4970ac212ca74ec845109d3a6e2e885e89d3312f47484e9783aa060435b4e95816e03d2749c2ef04e139ce73981da9d2317642fe4e8f86421e043eb45a38156168a746c7831d171e145614e8981c6309a743c4bb1d0b173c2fe448f891e133a741c0b907a139de73b86449cff225414f46558caa39fa740ca9b0dd22a3273fc14b0c6d39f631b854f0c7939ee295863c9cf3011c27c4e77837e192a73ac1d91ce7214443f4e718d72155435b4e5d808e3972737c2550e5939b612783829cd7161427a4e69808e36f627d8dbd09f9399e37686eb0aba2afa732c4fb1359398e05580a70d750b1e1f68815058e0f22730c1a5197d36863d28da09cbf108420f8aac9cbb2c7c2c284fa9cb71e144af4c8b8692322a72cc823083e108440b88130d6a37dc1f6855710b105461e483cd06a205426f2c55f0b8d23fe3318aad10ae02347108ac3113623fc00280090efe1dd42ab855b06561ecc35d85f11b5e379272bce0109561e0c10d8bf70bd139561e5862f104506960d280bd02a1394e02381249ca306ac0d081249c9f00544794e4d802a243a2d2c6670b49392e30185fd018203ca724c0b70bb617fa721cac31c862ab2723c7a7152939162d086b89c871a146fb8b1f0cce364435c4e41804a008c00081229c7f176c05e85fe9c7b21dc0a84e3b83421ada71cc1a907951d263a4829e9c6f) (ReplayFast.packedGroup 6 0x187c2e784c503de318430044a385f20bb42264073927e0044007800d1f52252c5e389231fbe01cc495802b005e305c226844f062e1acc4838ff51266128c39a8fed052608b41da8fe8894701cc4958fdf178e0044007800d1b36305c22786b3120e3fd44998ff3089a3f8c1668915121a008447983191fe2128c48d861d1276073c6cc885b109e19fc2ab855d0d693666008800f001a248c7ef807312562f1c60b844f1fc6113416686b3120e3fcc7fa893311e60c647f884a30b9e2434010884510ca012c06b85ed0dfe1294137822f1071128e2e78bc712463f7c039892b122a243401080ed039630941ba86010b0608bc42b8d9909453fd66cd807312560044007800d0c36185c48281d712753fce5e389230022003c0068d9b1fbe0d341b880e501de246c30d895a9fe30044007800d1b363f7c5e38073125607547cb893b0c2e256a7f7c34d0baa203a7f1cc171fc53fb6015802f0e6a0a32359cc170d663f8e008800f001a205449b46b380e624ac7ef8bc71246305c227844d122a243401082cd1fc605f42ae884f10962224359837506de067c405834d069620e42508705043e09a418c84fd09f215dc42b46b3922a3f8c2ae80211fbe01cc4958bc7182e1134166844f02fa2b0c46c889d1f520bb41948267095613f427c86b31fd715dc2d84fe3982e0044007800d102e24da60bc9230022003c0068fdf178e01cc4958915121a008449b83f307e23f8c40887831096305c25585f10bd220342f28dc703fa0dba60bc91500e624ac006800f00220f9449b83f300420fc47f187831586236442788651022248c6cd8fa9120e305c49d8feb1236186c49985cf18263de41a680d69fd7075c61b8fe58d7615e42d74fe3801a003c0088937102601cc495800d001e00441f2893707e20fcc4918fdf178e245448680210cc619ac49d884f182e24bc5838bbf10161bb43758371016e20e260bc02d005e0034007801106c23ea44a589231b3601cc018802b0c2e18742e28933120a0ee42e780ed0e6a305c3004fa9978e248c008800f001a366c7ef8073125624540108fa9127624dc7f189070c2e187449989050b9e309407683710c02202c2c1893f0ef2314440a8ed70e021f742f3844b02413f8e49f800d001e004449b877900e624ac4918bc71fbe245448680211fc62efc40586ed0dd62054628837107e60fc433580b7157d3f8e3bc8b06893f127c55f4b0789562c1c5df4fa98022003c00689370cc63ea27a5c4c50b5d366e6cd893b001a003c00889370cc63f926cdc0731256248c20b800d001e00446cd8937127e208c33c8f4b12963f8c7f588169fc700340078011124624dc1a5834d101a202c039892b122a243401083f307e23fb44088fe29fdb24544868031005600440078021001a204c5df864f0cb219ac48388e1109e171428a8645107212ec28f84a509253d2e008800f001a24fc4918d9b126e0d2c1a6880b00e624ac48a890d004231443bc8feb0cda19ac38083f11e953fae006800f0022248c49b866b0cda01cc49584171fbe24544868021102a20845a08823089e113417881a3059a21627f4c9051fcf03b41ba4fe59246366c1a5834d101a01cc4958915121a008440b881307e60fc449f8fe38f06213c41c8fe1894a17a26cdc0731256248c20b8d9b1fbf01cc49589230726253a7c1c915121a008438b87150b0a2ab456184ad16021c0410d855d1c493d0e32c88169b37248c1b880e300e624ac037802d00560044007800d126e24fc7ef893b0cc63d046cd895b0c1e19e47a18c371f05366e039892b1246245401080ed01de3e5c60d8c13095a366c06b4fdf927e00340078011126e248c1b880e306de01cc4958915121a00b4010802f1fbe113c22983e507e60fc41b08fe111c22d1c49980ed01de246c1da88f3045e09847a68e669fc3174432c8f7e9fbf038c016802b0022003c00681c9027e2414076811512b63f745a388e09fbb174432c85ea9fb71c442fe4fd9859211327ebc2b107c53f562c187129fa70c243af4fd1862610f27e7c6891045130634884c10bf93f36255892e9ccf2454486802118361c2473387049f9713145e284f50cf2167c36d4fc98d2e2d1c30a8617097638a44974fc7922a24347e2c823168221827e1c8351e412f1e039892b082e248a47fc779103501ce4a788ff0776248c220802d0022003c006802f07f224dc1b0838d07620ecc49f88f3120a01cc48186e7046e2f1c38a87830f0a1d9c37383bb122a2434008800f004200343cb87af0f4e1ec4485875f0eba0a541588fc3102e196433688e1158614fc556819b01413f0e3c18785122a243401088111f8603540bd85eb0be2048440686ff01d208347098aac978f2054409895f0cd619b47e140739246110447f83bb001a003c0088937005e00b41fc8361071a24fc1d888f3076624147e2894b178e01ca7e2c915121a31443bc86630cd619b440a8fc3043a0b2c7478dff0e061f746b987a3101616b47db8abc9f8724540108fa49a9f1e6c5714bc780e20044007800d178e241c3978d4f056e1ef418487249a9f0ac43da82570e492f1e008800f001a23cc49f84ab008e13e425d845f05621ed412b872c88bf24fc008800f001a251c3b78d4e80e7003c017802d11fe0fe41b083b100e201cc1ed8409085610b4231845f1042095c05087970e4a)) (q (ReplayFast.packedGroup 6 0x3c010800d126e208c410868f0f622ab442b8cd30f0a1e0c4258f5987e63d1632f881699a724fc1e9892b0dce2454010881512be1c0440983f30ab22b0a642c00d00de1c2c491816b001a004400788e107ba24dc1f28f42924701cc007809b0216248a38ec68f10451ace07580e71e790f4e01683a500e500b649f8c850d660f4c008800f001a00b438e87350e663d62016c011001e003449f802d1fd2007a017c3e506c100b63598cd30e5e24fc64283d300e600b4008800f001a00bc1b083e5102e20545f786590ece242c4708fe31e320e0c217843101413c667e9825899a7321449f86b307a600b4008800f001a00bc1b083e517de2054424890b0ece24ec4149004990b0044007800d126d1c7649f807300560044007800d005e334a359c6b3190a24ea359c93f125e12ac80b893318360f4c039802d00561acc7a281ef027a3dac33c864f00de00b4008800f001a00bc1b083f9126e05a432c8f688d6724fc49784ab0022003c00686b3202e24cc60d864f0b9e0f4c0398071005a00bc3118f1906c20fe449b83e508be20543b38779129620a47e5894304aa1c7415a875ea02f24bc0399019070a0e0c085893f09560f4c037802d0022003c006802f06c20fe449b83e502d2117c80b881501421d9c7e9c3111fa5406649f892f09560044007800d07a601cc0378429085e10c40b480a1126e405e008800f001a117c59788e1202b17447ffc6590bd13db623c84750ff220aa78cc073001a0e0c1c38431021d247e3318c508d670f4c49f807300560044007800d005e1acc48f8cd3851e09347b6822d1e32240a359c93f125e0f4c48a890d005a00440078021001a00bc669836107f224dc1f288491ffe205c336881517de12ac49d8f7d0ece1e1448585ed1096405448186e716021acc407821b120a02ec0238ffb106140560398071001e1ed4392875f04aa0ad2809c40920231e9c410500f8b3e403618b880099a70044007800d19a6007a805c4a10dd61c12669c02d0022003c006802f19a60d8466a893699a724fc008800f001a1de449b43d3927e00b4008800f001a00bc1e98cd3003d40262cf851687a70f4c038806f005a00bc203836087a700b401783d306c1401e039843508660282802c031005600442e28ecb0a2e1ff42cc87b509d53e0625d8b5e990716f43fe43d387ca0044007800d127e24dc1e988150ede251a1e9c011001a003c1f289371f02241c6418073006200ac40a8767102e198c32c893b11c217147658fe30a2e24cc25d84eb0b9e18043da80e30ebe0f4c1c24f818f9a320c008800f001a24fc03989150056008401784ab1ffe20543c288170c9e198c32c866d127623840338fe311ba400c27e84f50976374c48184c51f02256c4828697008e192430a891f03760a3c12480a0a0072c7c2d84c838022003c006893f125601cc48a890d00e201bc0168021005e0d841f28407126e2fbc4858fff1906205440b87670ef21e1432c866d129623844258fe3200624bc2558aeb10121bb437586e70bda20c44a180d10f6a246c3af83d305620e1407f80a0a00724fc48a8011001e008400687350e5e240c37390030ebe1e5c4108713103e1064793500380e6003c1e982b104b20e0a641c011001e0034017802d06c20f9449f893717de242c0378071080e0eec6418907127e3ffc0398363122a00440078021001a205440b87790f0a1bec37f866d1296212c39a900111e63df42f64c83927e0f947ff83bb00e60d8c48a890d0022003c010800d095620543b387790df6252c40b864f0cc61964336893b11c21e1442590010bda3df42e78dc7123e256c0fe87310d2e240c324871507ae320a800c5e3101e02ec100885e9fff1e0c335881a9ffb21040244ffb897e13e27fcc41b10b13fde2eb867b0bfd3fd62e78c62929f198c60d445788ae253a7f9c53f0f6e1d7278ccb5d003d115e22b8f1912753fb62e7880e9e330e34642c02d0022003c006802f06c224dc424c3e51e91115e1c6893f00e601c4016802b0022003c006802f1fda252c22b89030dce21244ac86b3120a0e8448f83411eda0d841448735126e0f941fc822d049224bc5f782b50e2a32145df4849927e1b9c4a586ab071a00b4008800f001a00bc1ce839f123e246c1b0893707ca3c6439a892f177e12ac3c18f810e2613d427c857b0b62012442488dc9f0301cc008800f001a12ec262895b1edf040c30c86109e3324fc3738073006200ac008800f001a00bc149828f062e0cdc116871709763c641c2810301fe24cc05084c50b7a3e0278cc073005a00ac204837f1ede114222bc38d00e600ac017845712560e7448f8731049a0a3a22bc38d00e63c64217843101421eec22b891f0e623db222bc073085e10c4050838d005a00bc1d0891b1fe60d841bf84569e3320a4039838d005a00ac008800f001a00bc1c283831986095447983a112360d847a28c3f1e3224dc1f280a10c3a3dac2de8679102e193c69b4ff380e60e1c39680e3097613944998ff18b9e18027f6c93f071a3fa60168011001e00340178cd386c224dc1f28cd28d6701cc0158c3f1e3218743594fe38a7e205c40a864f0ece3f7e322859b0eb93ea60d081a310450d1e18283469b370eb46ccc10316b531860818619168d305e1878258978f0eb40f78474924709641c546b3925e00b401589330c46) (ReplayFast.packedGroup 6 0x3c0088937005a01cc1d2892b07e6335c49f83a711e6245448680210ede20444858e5700e2241a22bc00d001e004449b8cd708ae00b4039893f074e23cc1d2892b122a00845f7890b173a38747998967102a1de43c186ff00e22b0c4978e8b91b2399e0238de11fd613e2038c06f128601cc01683a7074a24fc03887670ef2252c3da872f1eca399a70ec011001e003449b802d00e60e94495893f074e23cc5f7890b00de250c18b832512961ed440a87671c3a399c4834e1d8022003c0068937005a01cc1d2892b127e0e9c4798325173a09a437f8de109f215dc49f878319ae245401088170cc619b476a85b0973b01bc4a18011001e003449b802d00e6115c487893f074e23cc5f7890b102a1d9c3bc894b0f6a2e7418b8e1d0e0a3f34733c02d00e60e94495806f12861cbc400859f0b8a24ec0eb8e318cc61aea70ec45700de250c008800f001a00b4039890f074e23cc49f8bef121620543bc894b0f6a2e7418b87670df2205c331893b1c3a09bc02389070e5e17144004e1d845a099c396872509761cbc27c892e973b0044007800d1ae609b4483822d1739335e008800f001a00b4039893f074a24ac49b8cd38f0a0fc440a49238f6a1d723f1c1bb021d1ace3f186e08caf1cc45ac406f805a01cc1d3806e8a47175c33d85fc881f13a430a43d38bae1a245e2437b81c60e2a037c06f12660044007800d11e60f4c495893f006200ac207893b0b9e1acc482862103ae0dec48385230bfa335c35c452380de24cc20786811275103e008800f001a148c470893f00de24cc2eb8011001e003447983d312561b9c22b86b3120a248c10d8af70d16103c5af87150cae3f7449b4bf986a20f2232bc915121a00840688f3d06320bf4138811d08a5103e49f821b043a24544868021046a09945568857081e035470e865715852c360738600924724fc008800f001a23cc58084a5095a1b9c359890500de24cc2eb83d31256115c48a890d00422bdc3458b0d0e2a32144918dff18262ab432d8ac2961b01bc499893f0d16175c008800f001a23cc3738af7122a24340108daf01ce3e7a345c0eb0d15248e06880d504de09b408b8b0d0d171a2c61346b3805a0ea40394523805a01cc1d4806f1266173c49f86290d560044007800d11e60f4c49586e708ae241457b852312461c545fc80eb01ce1ec4359821b04de09b408b8b0d182619b449b4bf9927e115c1e9892b0022003c00688f30d5618a44828923190a01bc49986e70e2a148c2e78af7184e1a4c5fc81d10f623e0a642c31f043a09b25fcc06f126624fc008800f001a23cc1e9892b08ae245448680210242049406a80d1161a114c13682fd04363cf2586c93f122a2434010831f063209a47188e669247148c03789330b9e24fc008800f001a23cc3738af707a624ac22b823504621acc6138923039606bc57fc12504ce114a491c23504621acc2e7893f122a24340108aad1e7a22940688c130bda103c09084ad04ca07443378e8b15d11ace48a890d00421aca291c06f1266173c49f8011001e003447986e715ee245448680210c022d7c38980eb01ce08d46d78aad094a124c45187010aa21d0c296440f927e173c2f684a50dce245448680210246049c07580e703a236bc1378271043a0c647c1437b898a3bd20c2c79d0fb501be49f8011001e00340398185124624ec630890511e601bc5a38fc90c2e3e72037c93f0022003c006802d00e6115c1e98185124624ec34b8c61081e24dc277894b120a23cc373870b122a01bc01080e306f60df4085852303e22bfc49784ab15d6011c5df8de105a2048c3c1900301aa3b5257fc93f0dce0044007800d0c2e3b2c2e2860b0dc612ec26c87f9161a028418a82b11215248e49187b10f5e0f4c495802d127e01cc48a890d0022003c010800d0752241449b81d70cc630dc35d88131e82205c343855707e62162491cb2b178601cc49f8011001e003447983d312561b9c3858457122a24340108923013e09641c580e3020624140eb89370e2a1c4c410881f024a08d4790826719a63ccc74649238e16248c039893f0022003c00688f307a624ac3738457122a243401080a105d22bfc48281d7126e1c543898821103e08b4790838b19a6038c3c28783024a2b0c1338f3295ff01cc0088927820636cc30a861b09d1148e4918071001e249c04f87b7056e148a493c0a1061a148e1aa83da881f061431480730be60044007800d07a624ac0168457124e0ea44828f6b082231a45fc844f0f62072c7e3418587a624ac64289271ed60044007800d11e6238464289271ed20f4c4958457030a0b3457f41858022003c00688f311c232140c289271ed224fc1e9892b0e1600b422b8073122a2434018802b00420ea44828b01043617442f685e901aa03442ae86511586212c49d88311f96241c30b840f0976145428c85c50e71103e49f86e7122a24345af8493046a09842918aad081e11327e5c0471ff50616493893f0dce06141a78ae6830b249c03983d3125624fc373802d0022003c00683a9030a24127b5c011001e00341f58936830b24fc48a890d0042174425684a5101e0d4441c884f0cb6052c0e880d503093da6008800f001a0f4c4958915121a3624346868f18d21ec45568cd3126d32160068011001e23844798c850812401c2ba83d3125624fc48a890d0022)))) (q (q (q (ReplayFast.packedGroup 6 0x17ac06a85e91e86204c7848635103e208c25382d3034e16047a9503987d6205281bc3f1089940d62bc85870fa940ce20b8acca0631504322502f96ee268a814c51f0c89324605980af0dba1a5c8144c35872630d41cf8c90a05b073435b502b859a1132814c1171365409e0b383e0a04b1dbc38150238f06204a810c65d1025407e31a8743103d407659889a69dab3b542d7501b82ce269a6e1c659102530ee33189d29713198c62d45b382ce192a18dccf104ad0bfe05880ad049a0ebc148411988461e9418d823305fd045e2d989c3137e324c61d8b89135e370c07180af015a173c25584c10bd217b40678181027e266c08c80ed01d6045c4d184fd0aaa255c05189131046207c20482fd07162c84556822d049a26ac5618c85133d40660058352a00f051c0a280c702213a1e3b388009b8716cc6498c3b184d2e262d989c312ae02cc056891309da26fc6498c3b1b861ccc397899f13962e2430185ff103e12ec40485db0bb21e8c28a84cf093a2314382821b10692e262d98dc301c6270c39789cb0e66267c6498c3b137e02cc05780ad1712266c09f9017134603c40779007093a3a1c28a5007819e401c2f65017815a02bc1d481449713038c4e18c93187626fc05980ad01da03ac07389a31712405c28a4b898e3e2e2280bc72f1396127440f89570146244c3d287a3155a385c380877913a5401e4ab80a3122620242ec881f0e0a1e943d1821b155d370e05980ad00da146c28e8495096d30ee05980af0cf21a0436e89ba8b6726fc61d85b30c9e26ec6e189d2987726fc2d989bb0d0226fc2d989bb0be6024c0478c3a8b6716cc35e4c3b8d4e024404780930b9e17f461d849d177a17a43288645136d370e34089570146244c65b8813180e38cc59d87850f061ec471d88588b67401c4d580b3015e274c2d986dd162a370a2d9c4ef0e1617cc4ab80b3015a028c48980930c9e204c3b3876f138e173c2f585e90b6612742558797135e405c28a4dc3934638cc803882d13561b9c4ab80b3015e028c48986dd0cf2208c40f8409083610643cb87a710a2271c4379019135e131465c87171c96370c071822d0702267a80cc70b0be602cc056809320323cee28d8f3b0a39406638585f3016602b4049806d0fda405c28a8aab096d405e27584990eb9401e41489d309de272a802c08d112608f2662c0b1015e33127fdc4291ff6062455c4ffb80ea10a41d2836107060f6c1ee8213030e08ac13a84749fd30fac5044fe386821ffa7e9c7690e9517e640685f89f9b282464b8a2e9f930e1c60b83849f8f006c0704fc385661d8a7cec3ff080201ea7c1c6530cfa18e2562c75505c62b144a34f7d85de3b0a7a8c813102e1dfc1f7884a9b873b142fe86030f5e20242ec85db1ea134a62b8819700f517762ee8dc28e57171439789a309ba185c6948f831efa12dc5de856f0e563e1478d869f0dba06d43094f858f761a742ce472b8f7a1cac18188009f07268c39784dd0c2e17146948baf1efb0074391860b0e521ef46b34f6b8c6a3c244118581034e02e40b982fd10a2216c55688771072385c0a78f69869e203a672c67d19c617a425684ab1e12208c6fb86b5034e0bf46724d878c7a18d40d381771b0d3d963988f2d84961c925fec78317f93c7e2d286b50d6e16840bd88589e37268c00a8013002e254a775c8171d971abc2274e9190422d047d482f115593a362e288290dc9395e01480270e113876392872309ae094c0214e0b9fde0d2c41c4e0780ce23dc3c34b85883a2adc5c2836e920b266c00a8017002624122d4c5a90cc230526f4c1d50cca1ada6bec32310b135a62418e90801b00347964d67801a3baa6b0c00d1e35345e0068e0699af00346f44b9d801a382a586c00d1ad12bde0068d7c812f003404b4ac9801a359a04ac00d012900fe006803e8133003404c4041801a01024bfc00d1ac1010e0068042929700344bf4947801a2b224a1c00d1a2d01ee006807a927f1ccc394493b831605a2499c2d7056924560068914925f1a2440f492b832607ca48dc5791e3d24563cb879d12fe240a486c80b0176207c41087130e2a120c10382f91f8516ce4098817103e20840bf82d30bd2156c42988f50f0e3dfc0d7880b01760ef438987150b06081c17c8367011a2152050caf7099201ce296849280df1b9c038806f00e6028222fc5c50e5e145a037cae912be01ba22bc0eb0d2617fa050cdaf155a09b41668ac280e708d46ff871480e30874037c21b157d00c61d58429198500b61d58388805703b4090402182160e12006c073005a00341d4891a80231f047c2400f845a3212006ccd70022003c006802d00e624fc1d388f3074a24ac0378943122a2434018802b004224dc22b83f300e224bc4838b9d0cc63df433580a112762b0c425894708be236437484a50b661c0c629821b129620c439785c51d96145c49984bb16192e76038800d001e0044409893681430044006800f125e241c038845707ca00b403983a512563dac476893707e6335c1d388f300de250c48a80210cc6196433588e1158623642d98c5312961ed43978d650e4a136c1bc82551a3e02822d9c915004216cc76b857b184524be0388457001a003c0088937005a01cc1d2892b07e6335c49f83a711e624544868021177e12ac58386ed0dd6378406888130aaa2afa038c457001a) (ReplayFast.packedGroup 6 0x18744d78afb0d7a2d2c327866d18aa272c1d98c75134638d477c8d7c9f77208c0d585fe9df3244c0518ac312ae367c77288230d262ab271aceb11afb269c662c429198931d657d89570146244c65a8eaf155a2b0c3c08815059e37d44df4c5593a60bfc4d58153121a18744d78619136602cc05880af105234dc33c8823178a10244e1847b18ea33525a5c153121a18644d982ff1356274c5a586910d2631544e58829192302cc05880af1026205c3b383e510061f6423d4c5582a618644d986bd05fe26ac4e989570162028c4898813102e0b4c1f28f951096215c7578ee51346269c2148bc69697274c0a9890d0c3226cc35e89570146244c5a589cb166e204c40b881f104617fc1698f950f4a06ac42c4b4b85fe26ac4e98829016202bc40b8bcb1045243617f89ab02a6274c05780ad0122023c04981170da232444db86590bd6033c1d981468d7b274c335881313a619ac17f89ab02a61dfc2ad89cb10521af430c8c1b13650bfe4e981531696186430e89b3135e173c2288c7105fd11461f9866d102d0bfe0a98b4b0c3226cc2e789d3139e2bec48681130d56255c051891308a23eec41e8ac310ae21fc0d8903d03b620844e187a505e2272c229839d0726267c4d1873105fd114662a8153169618744d786191366273c48689d302261aac0518913108221e446b884b03b60fc463e839d0726267c02489a31afa270c66182ff08121cc44e5832308a135f6262881509f61e048014c7d87e22054166845498ab054c5a586191366173c30e89af121a274c08986ab12ae028c489838d15f6315420b88211f2e0ed44cf8c7118fa2ab442b8ac3063e114263ec0a312260c646ff8453089a0b3c4264c718cd6129c2f44c5598aa054a5a5c9d302a602cc0578091011e024c08b86d119221b744db86790cb217445a5883b18ab0ea44d14b4b815e02b40a38aff819e17aa486c41b1046054c048808f01261a4c34789b30da226dc30c8c908d8b0e4c1ba445193a61aac051891310f2212c0ed83f108a1104e18e8d7c879f1e0419187d682a7054c35e83cf0b9e266c2f989d312ae02cc05880af0146244c20989cb0d8a1b8433c8823103e1e5c17e8803100a1d9c311872f18aa1cd44e1899f137e203c57d87031cb6204c22b8c250bfe086c77c808d01ce2152362c1530d7a0f3c2f986230826272c2e786c513a51f662048b168d8b193c4ab80b30162028c48985eb0bd2204c63e87671386201c4018c550f2e2434407441393a60f3c0a986bd0b9e266c2f980b3015e028c489862315f6115c20989ab1c3a1b1433c86e10c9e31f4409881713861dfc1f98ac320791b1622b84ed12ae028c411881f184a17fc2fe841108321e74073885b011a231c26789bf00121bac42a880e8827266c1e785cf13a6115c57d81530d7a17cc31184ed0d5602cc05784130cf21b843278c7d1026205c4e1877f05a63e543ce8c70882702c40578823184a10244d183a508f9054e4e7899b02a60e7c71a89aa82a7274c0a9866b0cda193c1e785cf133617cc4ab80b3015e028c48986c5134603b461286011c6e19e436e862309da2d2c40887d907e2212c4278f311016382c2648aff08262bf41ba4aff8146255c489884b1e620d2c429889315863c9c556837503962bfc11f47d981da38dc3558957014626ac41489cb08ae1f641658eaf107e237480dc5ad0fb93abe3d28d248fb3255c051891300ce2b0c46e8aad0b5a1e947be87d89697274c40a8b4b1d5e26aa5a5c0a312262d2c1668ac312ae028c20b8e91089d3abe4e988292036272a362c3cf0b9e2bec3624e1d87e23aba362c3cf13a6266c71a89ab011e024404981530cb226dc32785cf0be6255c051882d022e115c3628623208206c481e8aad1042270c17887970e5e113470e83eb15a2269a820c9d31c6a26ac0a9866b0cda028c4898ac31f770fc440a8785137d38d64e981530cd619b41e785cf133617cc35589570146244c41489cb022e2bec31184ed1c6a1e9422b8aad10ae2b0c46b87811f76205481fc2cb0fb938d64e986ab103e1a4c6388c798f02205416587d698e3255c051891300ce2b0c46e8aad1f763df43ed4bed8b0e38d20d8c9570146106420d8aac82a72fb41e785cf133617cc4e980a3122631e44e588291356045c31185eb01a203542f4881710262cc42ad82d3107a2b0c43b8153036240f44e1872f18e226fa81ec957014638cc556901d88322d5a0d8c0eb0d263ea420d81b0a0371de44df4bed879e1a242e789bf12ae028c4898bec879f266c1e789be9ed72e7c4014f538ef2370a1e7c9b313a6255c0518091011e244c04983cf0cf21a5c4db86590ba22fb62f585e9103e12947b543cf9ea61b444d989d3016602bc048808f01261b7430b89af095640f43bc87830f0a272c41489ab17da2bac1e79015136d0f3e4e989b3015e1b4405986dd0c2e26bc25587830f0a2fb43b789c70ef2255c05189130c9219140a48541203a31ec2f6866d102220342e985d5109e20e40fd81ff11a60f3c80d501d93a61aac051891301aa019c42988dd1116400c6f0821f03f60804469880f02ce178c80e4bed90121bac3768bed0bd940f62558bbf160e205440987090dd61bb433582cf17d940ee03388ee9ea71b444d989d312ae02cc05780a30122023c48980930d7a1b8430b86790d2e26bc4db86590ba2)) (q (ReplayFast.packedGroup 6 0x269c685866300d626ac05880af0122023c1b18ab718ba10fc34283c3071a12a66198474878710741a481531376198c4ab80a31226204c75d82c71a1e1e0c42c431d9a0e17a208bc7670e0502b633186b680d7054c4dd89cf00d6270c22083c30f2e1e744e584f50f621ebc18e836312ae028c05689b30d02045c25484f30d721b44089862509da16bc46b899b10ad1b460a989bb015a26cc34089cf00d6270c18e836307861ebc3d8879d139611043cb84f5095213cc35c86d11337106c59d46d192ae028c42d883f10da23747a58e4a89e7054c4dd89570146244c0ea81d7039e216c42b886d1096392c38884c5135e1cd44cf839d190912a60a989bb0b9e363a056c153137601ac4e186e7015a266c0eb86d10e0212a42ac8dcc8953054c4dd89cf00d6270c056899b073e075c3688ae917b60f0c3d887af0f3a255c051891309521a1c40e808d10ae114c227889f10960ca40bf8bf28953054c4dd89cf00d6270c056899b073e075c3688ae917b60f0c3d887af12ae028c48984f30952212a279c06b13861b9c0a989bb139e1b4438080ad13360e7c1e187b10f5e1e744ab80a31c6a2af427948d382a626ec048808f012619e433e89b719961922279c1d70d723a5c27946d182a601ac4e183c30f3a272c3cb8441016602c43b38b68895338d442b42ff859a0b4c22a41b18aba155c35d40ad863a040c80b831d0206054c4dd806b13860f0c3d887af0dce028c489861b135e2bac5df80ad05a220740d88de91b8a2b0a035c9cf07860c740a989bb0da226cc2548c3500d61064178845303ae266c081901680d71b444d989cf095230d40a989bb063a255c051806b10462d0433c8687011a227c6d9860f0c16266c07184dd03ae04944d78453089e011c17f85a185960ca2035c6d11366273c2548c350822269c20d83c3103a054c4dd831d0f2e1c2c4ab80a3122637a403588d3135e12ac6e285a1107e215c480884b05a20b245df8c011a2116862d08e6a91a7054c4dd83c30f2e255c051891309ba2d4c713872d0e66272c116899f0f46321410d80d280d701ac4d784dd16a6389c3968733139608b47ae899e80d7054c4dd8091011e024c2558aeb1bea202440586e90ece3de42f689c70ca2033c4db875f0eba0acc2a088d300d6042406644a98da226cc4e7831d1afa26bc254899b020630ec05684091bf70ea41c240ad8956054c4dd89570146244c0568b070be217b4332880910462d04575868705a237e2056c31d015e02b406783a9027930ee254899b02a626ec4e7831d07861e5c22089570146244c20c87a505e20bec4e584f50e62267c1ce8c851bfe11347cd821704360f941d48361019e30ec6fd44a9939e1b444d98d7d135e054c4dd831d07861e5c1b1844103ae0e7c17f89cb09ea1cc44cf8047024e049405b8e351c8a12a420c8b7c9c8b1a147224e3582a626ec6e0c6871b4b106c41144a992ae028c6e042ff82a626ec0eb831d07861e5c4ab80a312261e8c3d285ab05fe1ae435d872d0d0e207425d8aad08a6113c2548f289afb054c4dd83c30f2e255c051891309ba2d4c713861b0e5a1ccc4e5899b045a267c3d187a5073e0c947538c8504da106c75146d182a626ec4e7831d07861e5c2f98681022e1b444e587a30f4a35f46d281130c4136964d7815313761a041e187970146244c2e78de90b5217f425d87230e5a1ccc116899f073a0c9464282711586210c0254d7d9396054c4dd85f306c6255c05184ed0b56189435c8113039e216c4368e4b09761c8c396824d0e791b4608b81530be60f0c3cb844109ea1cbc30f43c382a626ec603881f02a626ec18e88210822269c20489b30da2024404780930cf219f44db86490c8a059c28f83c307060d541ed829515b2271c665c54119950f0e1168c931386094c469854109c60f0c3054c938dce1c5261ec20f04552c563be884a863b0c744d1841708822c544e38edb139620840a980b301621e5c5b44b15811e024404981531376268c4e98c75136e0c7420b8d7d139613bc64988210f2e2c5461e4d7d82a6268c18e8417088202cc0588b1716d320bc401431d93a6268c18e899f071e105c0a989bb12ae028c489876710262054686883b1682060c33386af07e23694229431d939e054c4dd89a3063a272c81787970726105c22089570146244c5b489c30dce1ebc3d884f50e6a26bc4e98bfd1a1a20ec42b8eeb07e20fcc4254b158ebe15046658b150c91332e047806900d60064159816880d7024403588d302ce0ad263ac67d10752dc624c84e889eb054c05980b109e92da62208153016602c439884f5905e201218ec25f1346105c0a989bb12ae028c48989cf07262da427a81d716e2113c22982cb063a215c42d8aad110a2244817879d0fa235041b88c0501ca08fc70b8bc983fa1c0a27ac41702a626ec27a89b30d02173c08b85fd104a187c25d87970f3a2f244e144f584be17cc27a89af10421e5c3ce8cff13852dc620b8687039e2dc227ac15313762da42d584ab09fa13d402488411086230c63a8b0b09a131d625581531376028c48986eb091a402c5df85e905a2372262ac17d089d2d2e32f865d158524362628cca8d7b00640b442ff845a09344cf8047185d054e17f8153016602bc048808f0126173c2e889b30da226dc30c86970db90bfe0a9890d0c3226cc4e982ff1356) (ReplayFast.packedGroup 6 0x74471750f78212185287ac43113960e942178d61070d43ce00a90e4a1e31f043df8d60a1df1eec3de8d60a1db20143fe82e1068543ae444884ea1d3150484050e7874e330a872c4e309ca004c02150e3802e004c00a895aa1c30e9c59350df84aa345c30a50dd816e03da86dc52f0b3a159c24d4feb89f23fac27e50d9874e07da86bc3a1008e048a86ac3a1008e09ba869c72504aa274a868c2dd0689433e3998726a19b162c27350cb8b7216745de8514a0ef1a6c83b50c98f72431e19b8800a18b0c0c1a24fbd8f5a3ef2771cf991dc5430e1d68b5a989b1a043318817189a2cea860c61d133e040c6d58d43171e272a85fc6590c7542f63fc87ed05cd42ee202840300f542e61168237133e285285bc6490c8a057c85ac53900f542ce85889db0726275a858c39f0732282a857c9e9073e290a15cc2d905713bde1e883cd069e0d441f783ed157d19761f58411166240e4227844d0cba197c8158ac31d212d2e7728b4b1dee42b63d18f109def10847588ef710ae3d425a5cee51d62208c5a0868f10ae2ab45a58f50a157197c42c440b80a214520bbc40b02ed0abe1578014a1531fdc36f50a787fa0fec03d45218a422162852c4290705428e4fb839d147142864108b41053540ae169902a9fb30b3c7ec509f871e0d2c1178c04a13b0f6483e509b8f6e1ee40094ac58eba1d8c18687b71c9d01a60348ac49a5301a4694400d80d200326b3c0691acd345e0348d16973b01a45ce4b0d80d22c3257bc06915ed2b260348ac8802b01a400a401380d2004a00bc069002d32c60348cb0928f01a44a3494380d2250a5d8c06917610146034805080a701a40294add80d22b7203dc06900f542661698fa4a12f174c2ea8ad4a12b01a41ed83dd0556057c03d50938e5e1eec26d8726a1233f3c53c508f80d2271c0098017002a010c3934c29875e30a2812c6e920494236034828915ea014a726c069002e3932845c417148905de1c981769f3b01a47ce47e185ca0b8c1b046b38fc21aca727c069002e393a6f4c069070e1ca46f48724a11306347955087818e043268cc1c51a3142161888256a10728fc5378caf13c942063b1875d061a0ad283fc069002a004c00b88eca0fb0c2c15a507b8ce6192283cc01d0a7a0ada83bc0690a7201ec83ac67320e705643244af58e662bd2838c109071541be04d809f09ce41b600d810e99cb338c32885d10f3a3392795c1bb1e553e1627285bd1f0941ae2048b1b0c8941a63b38dc2a0cf012427c506582fe2b0a831c15f07c12e4e0818b92a0c31a747354db98e6a36e282fc04f0511417611b8239043d39fe1f883230899128e0f786e282ef0fac1a48b3120723ac46c183cb079215740bb876b1096128c1028e7e9f6318ec31a81a91f61416e39a8806a0b31a244135057845a324a82ac5cf17d5414e3748bbe820f041c04a505183820332827c66318d5413620f8b56a0971d9c6514de58b123792824c41d06920dda823c0f90129411616a8342a08701a436581ed1286200a820c249176940f6061814ea067091c147502f89762c3a80bc2550e493f4e33188329f13082c14f4f839046207c31a82fd0b020a6a6a9c6e91aa53de62628b0e9ecb13145b14f5d8ac615127a5c0750ced3cf6518877914553cae065816898db12ac6364d6180d2004c6b04f298dce1c02791c6630cb229b2790cea30c9a19140c68ef98ad219da751c5890abe172a74bcbbd0c9a19140c6856d0ced07de124838283eb07d40fb818f009e050a73ac0690562251a735c4d90c1539160348015002e004c49b4e3589d6384628c851b0ace12da705c7670eba35126f4c1c115b9373602782929b73013c1484daf8622271a6bec10b0c1d271e03489c6970b0d245c24d55872240ca3e2c73f1aa91f0e3e1809f0f89351e4058e0a80e3009c0384d1180763cf2683c0391b5d335e0538e74999725046dc4cc58dd23f4a648c7bd1ec9246e055891a990b00ec7904c3b87563e2261ac3091c212dc62c88b70926708444994bf381963c8a5efc49d0a252f2603480150026005c4814ba3984228325a8c069002a004c00b895893a72e8c4e747e381961f8a4e7c0690026005c00a894a939701a45a849c7802a335a4e1ce0d14d526fe5e18382937710746c149b3819e17c24d7c1cf17bd26ae75d8d9e934f205c35b82d31f523c7a4d1c67d0ca61ad2034c069137d267e08183a9070d266e40485ea92af006c0b449139586246a469c67916711b463428b6a8c4b0b3c165826c89eb37d413484fc89e7084411543f79a8e0fda254c217078717c40a9c0cf06c102ce159875e816309141c140af889e115417783288147007425b409381d20492048c6ed1791023e3d8882105f2324a036c3ed1e5501ae167885880d3054c4dd89d30cc631444e5806d00d219dc03589ab015e028c1fc80b1134602cc5bc899f102620cc3b389c707b62ae4047875d0f2e1ed462289c2811f05240a989bb0122023c049851f1f06332c4db40b382a626ec048808f0126102441088230f2e19e433e89b70c920f6440988330ece1d7c4e340b1874a3312051c15300da01a433b89d31376198c03589ab016202bc4d383c313460e9405187971042102425440a382a626ec62889cb00d626ac4ab80b30162028c4898c91102620cc75d8767138e3964400875f11a635221e1c1531376))) (q (q (ReplayFast.packedGroup 6 0x1d8a903d2070a014876184872ca43728ac55b8a14a3eb14048fa8e96a433207c90bd2130f3a286c90acc5d1461484e5168c5d142d3d560098e45179200547aa5211854a483c04b51f5975e12dc5de807700f247d2907c243042948361118214a417026c3e4520982c60252903cd2f175e12dc5de80790ec639dc1579080a3fb45e48fe450193062ebc280918f0cf212d43999195a0d6207a280c9830e7a1404286873907aa127425b8bbd00ee19143258e771e5619e430891950d3246b48ef91d4a32b45148ca914110463624331841d147a2c8450952058d2e182a901c82d0dc206cc0f85201942a13bc50d51ff89de29128a6ca7b229a2a028fed1a917ca1c048a351fb944247c620b8a0893072ebc8f88982a3af079c7464983a3ae47ec3dc87b7130547ee8f791d6a3f3107456551f7855e1d7a8fac64b1aae47ce00c9080a3e32ef473b51eb82b2058c8f5807aa3df2ef43ae51ed9472301c51e4e9f8c8a479432549239d3e248c39d51eb9bd602525e2ca6b152e2f1452d51e9870a0e0c01f824f1ac147960df918aa3af463c8eb84b50a161cbc8f251e79536339c54a51e5893a2ebc34d8699192a12dc32580770cf246b48db88290672312a8dbc823236e47448a8c7c522a1478e3de833922e1478662e8a1ca3ab208c8ea91daa3bf09541c551d7a31e0f5425a850d0a02142c397873523be127433c91d6a3bf2ebc25b8bbd0c9601dc03c8d571e5606fc00c86110d4e027c2cd825916d20e941c451dd8bda173c5308a6b0f8a29928ebd1d723aa208a8edca35083a287a8ead1d3083a47528ecc50d0a161b6a8ebca35152e2a7450f87a7156d47568ea8a2aa3a7474c50a51d59aa628ba8e9ca191aea35328c7cbaf231d47465158411147d12ce74f84b3239f15b432251c9946a104452451b7945e104452151af8672200a8d6c01302d145867a48a7ea19746cc40b8833194d41ae835879d0f362a42835ca930f4e2a62287c6990b390f66185830505cd0f568d691c907aa125c3b1917315560f6432681c5236d0f568d691c9235e41ac2b684b90a1e14348c19161092a125c24e88d31d2e19cc03d864d07aa0f6420490cb239e10ac00b8b170b39473e204843d060a0b9c10b917910421c246f850cb881210cc00b8b172195450660d9140a39b0aac3b15161a0d615b425c872f235a472424b84952306102424e88d31d2e1934339816507b20f5403d8ac122c242f417390fd0fd2472e2ce8016a35f07148d74ded9bda29828e4cbaf20d5471e8b982ab0ebe1d8c29f87c8a38b07046b051c385560b9a8e0ca29180e28928dfc3971595469e00d8541234d46f6339807aa377173c53551b1813a46c28dcca2501da2762231d1690bd1118623084630dc546de2cd80169a7b0aa469e8014a36b07040de80cd012946ce5158b31147d43f618990fca363027c21f51a9a2f246a28d7c09d037a325432651ad88122c6c8358bbd175e006c8d3d1a70c9946ae60d8a6aa353204c5f251a7831a06f40b451a59a62004a8c2ca8d230a2a8a8d1ca15073227924c1cbbd1306192a8d0c0130b2616ca8cfca9d143e2a5c64b8a069f9b28b47e689f2a33b28b43ce8a30a3373cac3234e419c8224628ccd169144a30944ec5197905e200c39b5195945e28945148c0b1461464e54e87a7152d4646009801ea31f2ef43224983802e004c4c184b6a31b085c144518b819245ba8c4c0cb17e645bc0a34be5951e2a745f28aa0a30f351440a5185952a13bc54f5161842e45828c1c50b0ace12e28c0c5671005101e03b8079080d45fe2808495096945f611382e6a2f335148bc8a8ea2f70ab410a5179953a1da45505177a0222a228bac823104245643ce915aa2e70c4c185875ea2e320a4401516f831205a28b6ca8f15422f9c54e516b8b9e299a3cccaa1153a281c50f8a970f321bbc62151698b9e28928b3ca8914c22a1c7bc8a50a2cb404454b5163a2be20828b0cc9910421c148af4e479c8e2a6a8afca890f4e2a1a5b4c34316d145765358681150945268a48a60a2b729f43408a62a2b3299c3408a8099ef29ac5428cf7152d455e5448ce7150d326664c8a890dde2a1a8aaca89150e27f464b8a14a2a72a748a8cce7152d453e5348681150541ae5de906aa29b13bc53e514b953a319c54751498d0229ea8a3c66314f545165508c191539450e3318a5ea28329845338be714c944fe33185e89e4b204c3318a3c9bb73c9440784231bb544f678d8bc90026391479788fd1172233c0198813102e2d04686808f22771e0c89cc2d310b13d567aa88fca26f01ec89ac539159144ce3af878b1286418e7ce9062a2630c3c21e512f8376032c088512d952e196453844a39052128a895c1ad02491ea611a87a90e293c2e4148f0aa253159c2b686e4a24f1de43815125885e11f2891c3410e620a42890c7b70f72358288fcc1b0bd2174452e511d8962145c88dc55f093540ce1129032974b17145d2511986a2203a600c3251801445e1148360a22b0e746d650cf89ba433a889c30f04ad44465de8516a21f227c057510d866a0a22885c4e3008532c62728cb1086610d44e751098e5a1eec3de8014a20f042c218838aa1e71394218842f21e54416271872ca2070eac593510188520f7287fc24d07561cc46f48cc0a1fb0c1440150fb90061d9c5df50f98b36071418980149c5f) (ReplayFast.packedGroup 6 0x61c03a893b0cf2007424e921d0456142c1d28360a43b4874415922ea43b19e434c8017066a4872915c3d5023202b424b8fdf0c96006c6ab81871cee24ec33c849d23aa48ac39791b6a457046405684970c96006c6ab80770971475633c922b1eda0e948ea522b90521a6423d8339002d487623a83ab23a933b6184830d0e590f5e18182e6815b046424b8fdf0c96057c73b867907aa02b41eb8ced243a12c439e90e71895487624e927b002e0f5403d82a31f3a0f6a676c3f9093a057c93d801707aa4a1403d84b10e7a0cd490e83b119da11da90ec82b23e9312e411926325012b16151922a87af02b408c84971fbe49f2056c119092e3f7c73b864b0cf20f5424e8c4b0fca1fe4056921d07ca0f5c1fc882f0d32005c18a825515894876056872f0fca125400e83d507b612e403c921d056d49de50e8417148d454651f883b142923e63d988f91d6502b60af8679093a02b47ce83f909624542056c3d507b619e424e927709621cec0569151905e1a5c93c9151150e294461c8a60815b19e44148b790392455c8a88a9d015a29fa93bc679093a01ec1519277002d49e652a8a91187229928c0c8110be1312e08c84971fbe192c0af8e77092a0f54625873123023e741ff83f90ace49e43de880306061cb2553caa707260e5c4fa4ac590462b14524883b143d49e600b8343250546061ed92790602460293cc01d056e4a2400b4c4b8232125c3258e771fbe057c1ea8c4b096201ec7ce83db05460b549418016989719e41ea873b24f2005c19b918107b63e742b38c4aa5134a0c943c2d507b549e624e9278a50b0a8c1ed52838b1a166c4015281948620ec50c518185460c348c0807a9fbf39dc7ef921f002d49fe4ff87a7140149f633c9194a4f71a8434c91fca4f319e493bc6a10d32492293ac6450c9215840af807aa4e7286420b8a4292471cbc3988922a4df165c2cd872ca4c73064911517ba2f6094400a5247854e08528fed1fd24dd48c63cd8aa0a447422c50d5163905234da89fca41082e285a800c2b307c53de650a8a3f082e458a562d1d3102a105c479ca3f0ede290a08ccbaf0232143425a45b3952e29ac54e8f7914b504668bf84b509660f545de85b3093a2b14397811920023f0c89f9179244647f430586a111e547f68fe86e9248d488e5479161903229ea89fc09d013605943e383e304261cb2800c8fd003e24dc48f8916823312d456284b700f212cc1ea8bbd0b66499c08c900107f20f6c89f8097056d44fe1fc83db24ce33c4108922322f54006397849d105a476434c88f3121623f45f3801e91e7005412882ad22f60d6c1ed411989660f545de926724a212d4399872f096e152c2d9849d1a5e3f0c00890e30eba1d8c02088f3006622e4467801f126e173c3cb829524c6463c4a98afb023232d49184ac5896e152c25984b507aa2ef42d9849d158a400439a913f1f8649cc3228e770cf21a8400a82ad07b60f948ab915122c149ce24e85b3096e152c89f8fc30c8a19e492452718f4e301a937ca8f14c2451c60d513f91e6240c04b88fd0066233c49b8099012a245c3738663227e1c142e985d500e249a62f8817f102d400656284b3177a16cc24e92611f8632648fe4ac5896e152c25984b5177a16cc24e925124ce49a439a8ac5200249ba931d1e907160ea49315001993216cc10b8705200149be24e84b307aa2ef42d984b70a9649449339269096a1cd48c18ac500ee49bc746882907f207bc8ec83db01c21a641b0847122e20c343e5526fa4ce49442d990010c8a1a64937890b0f8a24da937c01522f6093c93585cf193249ac382918f15f6467c01387c50e02474c76e89c515221e1465a926d811e2162935ca63147229945eb8a0ea003326449e89bd150e27f447e8a61151247748af81fb103e3fb434980bb0f5234445874ac5877618a439f8fc3158a240c47e80331172233c49b895b0dce306c2e787050cda17b410e884f00ce212c40788d5200202846a3526989662ef4933917f230616cc39c92611f8608943e1850f24c9499e0b2869b0c8d49968bd82431ea945ee8bd80148f931d7490f87c8a4c748cc0874d4b813e352a930c097013202547aa525f89de28aa92ec2550705313e90f8fdf189d466e8cd860ea4b7450c53552599542198c54045018a022a5a92bc79d18d1495660d8a38a4a703fc6b052518d2e1912927cd891be6207a926c0ed191504b61c1812d0715492e0be8454a493207c92387a7152e298c4a78a7ca48f2a74532894f14fd45868b08a9ca48b271c6b08388a4871dac3eb5241819600fa91fd15b242548f651a8663145148ee5168411148148ce0e19232a473284c3408a0ea46f1c7c30a5235882e2882919c1bb0c8d47068f68c69238148c67478858a3e347c4410522f9eda0a1423d4fdf8a7e3f7a916c2a524570cc417351f986920e5c8fc5229855e0852016c03f008200b2913ca290d0228926f9cdf31489489629f92238d321912910c7db059a1f5289fcf2f227e3912903cd97137147d623b847b076e336a8ccc7050e021df4875d0eb043d463e2f681810bd13cd61a48a1c9297273c6b6894a9ab703bc6884983a3322822063c0c7007d142e4118d5b083a28bc60c8a308a03198c53e44b3a3ea2ebc280869b09661924286850b1e6914064c1850123ea463c34c92071eaa2ef490fc75d061a)) (q (ReplayFast.packedGroup 6 0xd2c96752d19cb625144c489c5103a4b8c96892ef8cda4ba67ca881686a74bac0478e5b128a26244e2862908a24b8c0338ac31682232c55692e90d2629941a992ed801208c42668716a5d712b43c1870086a728645a08451128a26244e2883d1586212c5568dc71f521a1c0d6880f089e29fc1f58c6106a627a405d8120a5d308dc84f92cf8e2e0dd42fd81ad259d4b8e4a28989138a207438992d11e4e12b43358c1a8ea71cec3a989ff150e4b8c54b8941130a270481287c510662fbc10e855925cf060c41e88b31096207c41187ab1f7a367c20d83f4a5c72a1c64c8629152e1dbc33c8941130a270481287c510662fbc167821b0c9e15640c1885300ce212c44c88d523ba2b7c3a887ad1f7a0a74349868707d6298c53e8a410c2e171441486daa3bb15fc7d547538e761e9c8ee8753103e267448e8a070ee340943e2883317de2c3c0479011059e15640c18f268ea71e9c67386790ea640a44e84753993213b43148b0517aa2c3c80881af0b0608c411b823500721e9c642885b0ee2225c4638c69091a1d4c4074771835e160c11b82350072023442d88b7118e109c24692e3101d1d4e3a98065053a1dc2246c5830bea123426652e5874a0e0a971c351078a341c2458ad88ea7228c44b8752a3bb27f439d862909da4772970c82925bf07bc5d251dd951e26044de893d0f4e326440f8b0f0f52325c75090110b0632140d788bd1c26216c40788c723ba228468883bd1e9221828eeca8f000e02ec26685f31826477496ec66b095d06ce0d9818703e14b6e2e286170db51d4e45080070a521d2c3a9877305e54b661798752a5af18a42f992d50f2e4b4296ac8290b8a185c34b8f0725a746f436d52d1903e1c4c75088210b0606bc967c0d310c14b3621483daa59727f46218a14a05320cc8148adea593038c59052c781c60492962c4d500851fee41483a50b861fec2de90bb258743d423b52c1a1ea0e1295fc5c300f527561ce839f13a94af651687a7145d4abe1c692af1af14aee5188ab714354ae63408a38985730ac32452b78cda19ac425460d8d2e185c30652b5932647a2959cab714394ac607d803ea55f037c1b052ad8de21c4a635c6150a0e183a632c64f18d524362628c6512194aae04a8959012e0e9492252a982ba1922953c83f11ba4a9a895cfa922553a4e11a8e92a54f13e427d85530b61378e1f683ef077e378c6cf52a593e60e5c50452a38c961d641f052239046207c911879d227d4a868358820a53f0fec16d83daa53b20ac23f5203905a1b6c30e9202a537296c94cc663149d46868d08ad0a52f0ce418a529594b6131453552938b6e200a948c43508660052947d173038a49e2946c4d509354a2e63089daa5131924322815f0a6a01ea814c64f20514a160b38ad11e6e0f7432691bd032e4a062b18676a4fb0594006cf37001949ee8de927aa48f0fec6789246801b00341ee527b8dc2144436f527980263932935c7971bd549568de90b6a4930e2c4a94cfba2e633ea8dec6712379472e30c84a2881f3fcc8db840f02ca19345b8860b0c2a040431351b7a2e63bca7a5cb710c293bce3dc8e74881f005c6b0840e927710ac49d49a79046207c17e92071312251454e8a5514fe198c4d388188657215c44d832a92471ec4389450d8a76005a259c0791e95125e1ee83e106160ada231cf0700f50f561f8902b10290b660718ff082d342ec1734119802e059432640ad86660464056856d0c9e0f5477991b70966006c24b864d031a3cac0b4807b03662c748e58ac112460b6416a8ef3093a460c25c8e970a1a1b8c4168b2108ea0e3423151cb8ada3bcc24b864d031a3cac00d8169163a193c24e84b90e5e45028dbc0ad0ada3bcc19981190c9e12745de84b90a1a1cbc3058e97235619cc03d91cd235345e4409446388c62e1460d8a0e9a37182c30c8c8687af306c5314333815a15b425b81191d2e19cc5de864d003612e428691831de6193c24e833302d2182c04e81b30dc60f5c6a487c887af45044148d1a866702b42b681191d2e19cc03d8bbd0c9e12748e68c99235246dc056856d177a046474b867300f6473425c91830c9e0f5424e87350666429c19f882922e211dc3cb83a52356474c60d89f714c631145304333815a15b425c8735236e2ef425b81191d2e19cc03d91cd0c9a059400e850d23063bcc32783d5093a3e741ed82d707ae0ccc3f286e303e2472c8eac3a90705472e60d926aa36f02b42b6811909721434779860a87af0f5c12c4d1b9a3646aa8a2ca3318d2291a68dc46316624952199c64d02ca0ccc7b58d1b002d3dae2de850e86671fec19991ca9557292454b8a9d17ae287a360c76f147d18fe021803f0c250f5e18483d682332aac05686790c9e04648bc881322890466056856d0d8219dc0cb81931556046431f867907aa12747b586a309721cbc1ee91d5236d3dae056856d0d822aac33c849d09721cbc92446c1955619e4056864f093a1a5c3608c1b14ca306453346c1815a15b4339807b023248ac19986c10d7e3daa555c119173e2aaa931c59b0f8d48ae34c869b002d48763318a12a153198c53f4d5787b60c0423b4ac5a14e2b1403d493b867211ea056c119092e02b4322450ba1521b72056c119092e192c0568fdf1d3e39dc33c83d5093a48ac285914522f220544118ca71a9a4742285c01b1aae) (ReplayFast.packedGroup 6 0x258448e86e70cf21f343148333248a045c967c9f510524bf493d8797057e23d44104117811e3ecc2288cd311ea214c5618b41113e2ab419481a308a5034e2e28617168e042c89092e30f1a1fb4969406f822e1c3c373867906a61cec3e6833300de0e741cb83a101a6457450f8ea513dd034e97c8e5b1c623ecc3738e25160a19e42768629256a23d40698b4125e2297a95ac6850d0e198c42b8e43102e3fe646b817b1a5716bc35d40d394263a944f1406fa5f21b9c7128b0509da034c69589d122ba292454285f30d0a1a1c7fc8aad10ae216c030806512be08741668841118e1c14139826d25da1294025822d046e384c0378a1f01a20e942f583870d5e038c0904d2b9c62396c7d992f90dce3894582867909da18a47fc8a3d11ea20845a092cf0f2e4bc445f8a1314be066c87b860b0a2234aa87bc3a509b2135487a92b49a570e9469590f721ea25bc8f452e38c16183c26c84d5021247dc31f4ff9a5f21b9c7128b050d021a1434392e31ff2216a069c6e71c4a2c142768441105e4bfc4e880d315094bfe97f8e318156029c71889b8a5ff396c7d992f90dce3894582867909da18a498288f525fe2d04281851125e2182c52f53058d0a1a1c5568ac3260719a4980c3f3102d4bfe72d8fb325f21b9c7128b050cf218a422880d3158623d44108b410f2e2ab40d18453089e0c5c1f5880314521d9c3c68f059026193c85b41178e76171438786e70cf20d4c19992452516045c97c92ff14924b0c1ce8f04a5ff20a485d92fd0f2e1fa43db87b91886391450f81e717fd4be611a87b119254b0e20491c923573e7484a4f058dce3894582867925a246ac30b92c31e0a287a8d5ca6b0d2229ac8d586931f2e21628d5c4ad23564bde2ae8700a5872d0471286ab0cf218a42f9861718c2182c43089ef09763ea438b92f708a5045e2e29245022d4a2e2e29065073a0e844d492f91331419605480a504e208dc4d09065135220a41d290bb25fa1fa43db92c2a0cb02a4053906508a5045e7d9808f1cb61b9c7128b050d5619e431488f510422d043cb92f1117e3ea497e8117073a0e5c1d08a3910bf4a2c50541178cf24bf472d86e71c4a2c1431492cf10be045c51c52fd8b8a20a493d878d1e0d49ee03d81ed24f54bee85d84291ff60f6c3a9c2ab00f5045e0cd86e70cf2185c3a98a0b18c2182c5a389db0976136426a81090e2e256489591f704ca045a42fce5b0dce389458284ed08a2114c2278ac310960fac46292ed1b8e203c42f80bb000e133438b82610e064b5640885eaa48b1e2c29c90718ce215ca832c0a9014e10242088455134a0f941ed8ce107ba0aac0b391bd2062233a62ac3f318aa205a7d9c7831f663ca2712c03b00721c5a47ac6e725d6023c582881d035e324c38980390b0622fe97888608e1f0d4c39d8a8713fa2a3c4c089bd127a23d440490710e1e29ec8a386850d0e206440b85e90bd62ab4169855b20c91c3e83886f30de22024314870f1c4a22fa838c2e90f622084204841f0832108c5158a3f142a0fe455c8ffb074a05944a18ff32489389633c8575168238cc2c385830812298438c8617045a08dc50a860b20e22d1c1c184d50086042c1ab92288e1f202c33c819b1f5206bc34981ad104229843cb870f0c2e1d4c1bb8a3f142a0e74227860b07d62d1c26c84d51456042401f82af226522fe2e286ab130226f449e867909da218442d885125ea22fc41c887f00c2019425785ed01a227940ed861d094628fc1ce8c7c91eb26044de893d0e7e13b43e692d514f6451c8a486810d0a1a1c40c881705a64bec3d8808d10b62ab447a88c70f0e4bb42ad8e24a5f726044de893d1d421c5411a90b91c42279296ac6790b8a4b541ce83a1147e279497cc61d09454b5631484ed127a26f44c086ab25aa20843d88b410b8a19e497c92f5057e46f481b8a3f105249ec8ec81ed128601ec29c8572a06f0c7c81b52f990421ec43cb8b410d5626044de86790c52298443086170ea63ea47828a3f08a62854630860b13ca12ec38b92f784ce44aa97ac981137a24f497892dd8cd6306c2ad8812a5ab20740d78ea10e2a1c4c11a8583190a218445e8e131a22132440780bb18264b742f64ff9918e4bb23a9c8290b8a185c96a86db0f1a46f21a9c73b0ea60d4c7fc50238cce408a623c0671586237455685af1f521ae2199c49d188e0cca7fcca0115222a2464c8ff889e70b5c2794ff9953a208c40f87b116d625144c489c51cb64bac4b392f314fe27144c4894516d6208c40f87b11cb64bac4b38a431ff2299445bcc271fda173c0d580bf0bfa0da40468d11116e0d3c21352f39032198c65b8e5925af426440b4ff98d2e4b5a4b3c4511ff10d4e3a98a91151232641a9873a81a70e7434386850d02259c41087b110b6231c97680d325a340ac4af4967873a1a1c342881d08323a84971885b12be087416682d3108a09cc4b3804a86a72a741a98a009e0b08dc38b8cfd06e90d4e0478e5b0cf225144c489c525d60d4c1c68397074228644f48f0516824bc47528a649e0b25144c489c5081220746d5871314ca160c9784353a5d6023c72d8679128a26244e284ed0f9a18a41a98a4325a22d049788a6525ae29fc34392e3011a086c118889f1e094bc63498aad25de2b0a96bc8290b8a396c96b86170ece2b6c36d52e38d0e034a967cacb046e))))) (q (q (q (ReplayFast.packedGroup 6 0x36560b78a0514662a8c37389cd132225346ca8a830d0a1a1c9758e5b1c9b367c7274d958cf228cc97e8a471c9a36528d7c06f226a01bc231878d12861e2c551876722fa057c8de8f9d254545f640c8a8288c701bc2319135a3ce2a545468a9b0f4e2a8c33c9028a04f03540904ac182ce4a1459783e30d460ac400949678832259a487c7af09961c4a231c06f15462a3454a8a050e76118c560890f1466409c5b58e5b0dce2a0c97589cd132225344d58822a04f01bc54a8a8d140a2a8c39d86e708c62b045418e5b121e28cc97589cd1322253434286871c9e1a144e68991129a26aa727cb57155a3aec561490f87f2393c8d58ab907b614e4487816505623fcc00b4e4f9fe610ac21692789583171456088291466393c34d869924f21ee48d74e4f8b8a23ec85d882924f64bf419f87970f6e1ee493c81e717fe4aca231ca05148e393c2318f899b1228ca231cac1167246ac03c85390b822e6c41784629edb10d421992789583171447d91ab15821a649474e4f954602b433c8e4f0a7217042b988fb0c9e453c5b4864d1b2a243e7e18167121d393e33c8aa31cb602b43738e4f1506453c33186850d0e2da49758d9523562f0c4e68991129a1e5c3d88aad158605bc03d86771bd62b444874e4f8cf22b045198d950cda393633583eb08221cfc4e68991129a2d0441087b11cb6214c5618899155a06a41e68f89079536565988a3295833e745608ad120621914487853f056646dc1f081651c992b068de82ab1582409c1f0890f0c823f0a5e5c2a922f92da62a0928c9257012c13943539f66334c047930481a7029c054845280df0d4c39d806f01a62a1c4a08985138213b43e68a971256152c3c585390b8202b42b988fb0c9e29f465b8819103e208c6fb8bca92572a5c4a08985138213b43e6892b14822da453e8501196e206440f88231bee1e0c5e5c78505fa311a5b4c8291b2a2da43b387f10fbe208c40a904317952da641485c51b2a1a6c34c881f17921e5c8d7492b9b121814516485f8026393a069c06f06a61cec27687cd01a624f44de8981151e217c53d9147196e206440b881f16d61ad416987b10aae311a42fc5c511f6217c51f85c511f626044de893d103e2dac41187970f624bf434b8a610b9e22dc38685fc90bf36245158605904610248d540d380de0d4c39d84ed0f9a034c48e8961133a281c30289fb196e3ecc40c808f16d61e1462346058dce18144fa85c511f626744b0891d103e1e5c3d787b125fa208c34b88b713ed18164ce8961123a207c3d787b119a61c3c41140d380de034c90386048fef235c2d7460590be034c373806f06a61cec40f87970f5e1ec45828e25104622dc5b4892b1eda208c3738333251629ac35186a11c8a0ce420490bb1ff2476c1d290f71b562c8423b80510c0a1fdc28a492b80de207c3cb835312563db603b9134925701bc069885f16d21b9c5828e25103e1ec43d78823116e0d4c9458a6b081242ec7fc91db074a3db46d58b21036a336c4958648a517208c20486e71c4a2c147d98e5b25e63fe4832ca291eef367c5fbc66d1d712da63738b051c4a292451e88e99f664bca42fc0d300de0d4c39d9207088220bc40f88e90f2e01e43c585390b82118e5b4880306021d82069c6e700de0d4c39d85c511f6034c1c6839d072e0e8442f86970d361a645fb84631351217e2e288fb2516217a5fbcbf708c720a42e2881f10461e5c20484630ce607b4746847d0c3a0ce44824bf792da28e45a885cf15f60ba4613880f104606ac5fb485f8dce389497c85c511f6207c5b588230f2e4bf442f8a39184e173c0d5880f17ef216c05f886d01e5034e1a9873b0b8a23ec03780d30d2e1a6c34c8bf711d23dda231c94308c53fe685d8ff915713f6e3dc83390856410c23d4f77a5f21b9c7128b05103e2dac4118797081222dc51c90e310520ce482190bb08f52fde05280a9136209c42e78fdb103d23a6220882311d2396c96140d386a61cec0378f7717ee4be43738e25160a171447d881f16d6208c3cb92fd01a622dc51c40d3904610242e288fb01a646ac65d4ff987b6057c3a94f778b8a23ec8324bf78882171447d8bf71cb64b0c9684bf78b8a23ec474c44125f21b9c7128b0516d6208c961870f9f66259a177c1d703621aec2a98f2880df1c3c33c83530e7613b43e6806f138226144a089ff152e23a453e850122b620643428687102e1e0c3c28f7717ee09b41cb83a1142e3a944f3426d9bfe208417782f904d92fde10d86ff0be217a40bf8bf69eef26144e088571ff2332a474c6791b2a29041ce88e89b2b171447d882925fa1e5c3f487b70f7220845e4840903ce11ec7e086e091f71e2c056924491d31aac4a08985138219e439f84ed0f9a18a4220845119a636542f980d3142e44fc4108b4111f60224687869510163ddc47448fb90c21ecc7db88fb10163dde9758ac29b2b334c2288941130a270453186910d26173c1eb8ac325e221ec46283190832114c41081db05f609c408e811b0bda36547f843d7895a19ac1eb406f8e1e0d4c39d84ed0f9a01bc48e8961133a281c96789fb0d0a1a1c3318fb31032023c3c28aad10ae4c1495a8ac311ae3dda967d2d30b8a1aac4ce86e70cf218a41999245259e023c7d986ab133a258448e86790c520e4c66989f111ea034c5a092f113ed4b4e2e286ab133a) (q (ReplayFast.packedGroup 6 0x16cc2f98bd5161e404417c8583035e21821e6c84311b201247f5427d877601e433c825f0c520ffc11482e7054e0a8c08b864f15a205a6324864502ca143404c8544822f20cc4098817138a26244a28a9114aa1e0c25585f1019e05fc1b09099071a045a0b1c67902c61d9c3f687ef0f1a250c13e8a8f02d2458213ec1630f16250c3c687ef0fda1d9c207806f0e6a097c33c84b902d209f4409929b0cc6328c53e4169a37a1b840c3864882c705a42078163050a19e41e691490fce1924322853900f605640ae8deb11f91f9e0378735151e0a141e6914723660ec440b83e50fce47cc29c8b710c8201ec0ca8d4901991f9e39a828511fa08947f9836109d206544ac43cd815a36548de807b079a4aa447e43cda0ea37aa0b4c163015a103c037873504be05a413eca5b152e1b9c5758e4f05a212ac51a89d1132a254439f87cd0c5209f454286850d0e0f346c7918f1b7d0f3640685d51ece07f40ff8c93103a1ec41e883c910a205d471e427d94b62a5c3738aeb05a227444a8873f0f9a18a43558d95235e01ec2ae816f1b7d05a60b1840f0cf201bc0b4827d079a1924322815d21690f3639a820b050a19e412f83cd0d0a1a1c331825f0e6a0a141e68ebb102e204c1f282d30f061f9c7f984e912b241cc6f5cff3117f22fc00a43cd94fa293c49c89b912fa245c3738fb3095607ec5df8aeb0f0a087c7b3888b231e214a105ca23247a28b4651820b102d09f60378735081e058c0b482850cf2193c13e881710260f94169878304162cc41f783cd0d021a1434391f30a722dc4320807b032a03346a4915b136224c44ba926c9a9303f4313860a879b29f45278a3d0dce12ac1d884a915d5054e10b8152850b0074874427d881e193c40b806f0e6a058c0b4881304160fbc3c182d307ca19e41e686850d0e1f9c1128ff309d2256403b818d032a0d8432683b104fa0a148f3821492b33fcc03d8539226e1d8c6a487970fd20abc410864d08123cac8fa8b1d23811f9e4818033119e22e493643cd949e24e44dc897d122e12ac42581fb1b8e17a2105c783144628a44928969134a28b425583530be2062e0bf909882d302b433c873504be36548de807b206205a49548679237a40c40568d9500f61cd40c5820b079a1f943f386db0dc207ac31143cd9fe640c40568d9523ee47ac83d420b920600cc48388cf1172256c25586e71f66023c34887051e520b44978418b82de46f4818873f24a2489432490770292062c0c3822312b2104481c83eb19a631a43c183cd07961e5c17b820b053e47dc44c88cf1172214a4acc95916a222fe3dc91f6844720a4473416982de19e45118925134a28b425586e71f661c1479482d110a6222c10f81fb255223b20b1c40f0cf201bc0b48a8f0446058c547422394560cf403a8229044640c489a8a3f256631a493588fc8447193c61991b3076220a4473928b06c24a3c070416980ea103c33c806f0e6a22fc259816322ba19243228f2b1e95058e259903100de0cf403c87350452088c324864502c614fc84d91a50b8e0a940b4919684473c1491e91b7055237ac111920d0f2e09142018cbc9e0b08a46198223012e3c1245fc40f0cf201bc45f8fa1146a40c489a8a49256631a493589369f4322fc2078fa100dd088e11182a905cd3e8633c8fa1226b08a419e807500f20ec441490bb226a4a2c9168361234a03827d0c2290cf240c4355833d0f9a18a49598fa1055237ac9068797045a2084649923aa567192491281630026426c951c2a50ebd3e8612f803d12b2240c01988cf117201047d08116917f193c45f528f83ce1b5c84d9170a5170edc0f7847ea0c718fc07e860e917f18a4037825f0e6a103c15f86ab235e08a419e8c3320c60b9c1528ff3117e005a8d7c951132a274454b8a5b146a1b9c2558aeb183617a44068f6703fa07fc649881d0b0e1ec41e881a910c1418e11486ab067a01d415f86790c5230cc17382a9054a3c14831864d0a7e004c45fc19b226a22fc8d6ca2d1662290289ac82903ce239a45fd1350dce38940478b0510261e0c2558f13117e23d45a0513594462cc451b506382c63fcc8d64f0591da025404c803d00822cc414483b116a1103e33c806f0e6a103c3b3878d1e0a393c5474f058ece3c12727ca971946296a207c40f1c9e01ba828c5391f85393e5478679235e1f7c72791472292205c1f290b720c60acc15888fd02ce1934597905116db14e40ca807a881f19e40378735226a2db4207915aa36f198c48b5051a50a41440094b6d80de19e43ef91af16da42da8d7c5411fe646dc08c4b6d80de1f7c5b687e905060a148d7927b80ee44da8d7c07b1f3a44f60ca836096db1b9c03787350cf244d43ef91af07620fe483182b3056244f429c8b6d120e00f4020918da31a2baa89ec64f00f646ac97d816f081210b47f9913ca0c7418c1ed853908122c5c3b051af80de1f7c8f082b1056644d4417806f0e6a1b9c7128b050cf21f7c93d85390ad2193440187b7235d49ee03d91e7248b057c32651e78a7e1d6c2e39196a3c3418c29c8762a35f059c0b28f2f1c8a233c1a98958a0c7418c03d51358cf201bc727c7df24a936562e192448fbf0ffc19e82ab08c708a4173406f80de44d403791af1546118c3ef87f10fda1d9c5468a950e76250c3c58d9522fa28cc6c48a4703da28cc2028bff23c1) (ReplayFast.packedGroup 6 0x3f406382250a0628c48b79049165e08b4914450395ca14fc93243cf835a25244e484ed04be0f3c4f5912b0242256402680d51d390f3e30b83b103de013c8608ba7028e286c0638c8b06ea0894518822d065f0acc10a416982d201bc39c832f06a72a4c5438a970a023142197c32f127a26f44c08a8b151e29ec51f91470f3a204c1e78821103e1dfc20c9304865f0cbc5508a4916ba08b4550879d1042102420b8a1f074e0e0a197c4ef139225244c68a4515020d4c5b5850282d31aac037873709da05a433c8697065e2a4c5438a9714820f5c831432f8e1e2a2c5478a3f14c21e74197470f8dce4194712890f0a072c14373881f104637cc3ce87b113922a844ac870e82d31aac037882d0e6e13b40b48a93150e2a5c5208c510c9e19ac28190638ef225044c289c114c6173c57d8cd3102a3b5c3ea87dd0f4a110c978882282d301bc0b49063151628fc92b8a2aa0c705a4037882d0e6e1b9c5828e25155613bc7d9808f139228c4522924f00da31a459887af0c9e4bc4281906495572a8452492571469143630b860a8a07185c36d85030c1507c64ec89db166227ba0b4c06f105a1cdc39c816915162a3c51f879d065e298430b90750c1639ac28184d518d61b6c37181b50ce607c49329062865f173c57d83cf103e208420c92f482d301bc41687370e7241d483d906515562b44322864902be059490185bf0b7201ec85a878f02d21514197850ca16b40c49088f549557193c33891bd18263e740678361074e42d48bc8813155542d67ce91ab05560f840b286411fa225da83dc6e70c2e41cc30584bb0a061c4c5b286db20d62a8432791bd2356204c3b391c6a0ef057c0705075845208948de928915a24982839c6710b7e1b6a832ca6709de29aa828c5d501ad3e866e3911910613dde3c59050854f0a9c11390bc9e970c044014f2f86160f7278fc3390f72410a789d0f70c153c1600b8f2e9c9f429c215847a9c9b00640704e3d876208a41444ad789563c4a4d3c89711460bcc5ec440f875602c44c9802c84fb292c3408a4e822f1c142ad878880df01bc39a811704fa103c2d991571932269c4e089851282294c5488bfd12b220cc9738bee934f269c5b58d49098a32e40718b05114e2c3c5af88231d322b5c1168409070228626e2c17d015d35266738a64934f339c52a49598f0a1c0c1678814881f455c8a98c99081e25645298bc11521256664c881f10462dac3cb87a70f6210244e28989128a29544d38bbf24a21d9c3c2870f14860d0447d855f22e1103e3279153081e20cc548440f903e208c5b587a70f6210244e28989128a295465187850e1e269c521840f2379229e05580a51362131427d47e797fa202463847df811a05f4887427d8e7e045c03787350f9a09f43ef899513a22a5c5478a5b1c9e28d43738b6b15d60b4441184092392397c3f388a7150a37143c447df84fa045c037873512b21f7c4e089851282294c516806d103e208c20482fd247610843f3850114fa3c7c40b49598e6a24f44de898114a228ac4118d89081247443f38a7b1b8a4bca3f3c7e711f51f7e13e81170dce1f7c5b58959160a023c71292071a9126ae03689aa9a93208c7d986e7177e1e1438792f320c925663ef827d022e01bc39a87e71a9201ec0b78b6b103e208c3d8840911f61b9c2558aeb004e3ecc5df8f131c4a1e146cf89589a930afc5b5881f10461ec4204840f12b236244b689a912523ecc7bb4959924a25a44d2870f1441103e19e840e8fbf1b9c13e811700de1cd451187df0fce36244118a37081223ee1a083b110521fbe85d84768fcf170c47d47df935a25c44968a4f1b124bac979440f8762100c414847684fb045c037820b103e208c3cb840924f646aa105c78d0fbd062e34286871d7639320b1c0e106c1045e0b18c9900de1cd43148117127a26f44c08a8722be29445448a8f17aa2c3c135901105f2160c25f81af190a218444b88a30cc6206440b87770eea378c29492d8822f058c64c806f0e6a045c3b38d491c9d045e0b18c9900de1cd4314827d022e062c4a8899513a22a5c54e8a5b146a393c5ea8b0f20222bac2558bf50ee6103a0c5cc9925d6062c10587ef0d0a1a1c75d8fd310322cb44e2898915221e14936418b9932097c355818b204a2fbc41982cf12b1062e3558c9914aa2bac5df821705a238f208bc163193201bc39a825f0f9a045c4a8899513a22a5c54e8a5b1c9e2f54587901115d612ac5fa87730fcd045e97583bb022e1fbc7e9866310322cb44e289891522295440b83530956062c8c047ef94fa29fc49c89b90ee1045e35583bb0c52045c33687ef0ede395c5df89ad0ee2294a3f7d2eb0cf246f456889c5128a29545758bbf05a2213c444821f03f64a2448541179066205c52a83e515d6085c08b427d99321f3415f833d04fa1fbc4a8899513a22a5c54e8a5b146a2bac2558bf517aa2c3c808840f85f207f42c18f27081e397a3f7c629057e08a471e86630fdd38f664c825f0fde25664ac8d499cae2efc4d68a530ee229524acc66d25d61dbc40889c5128a2a4452a8a2f1096213c47a808f15d622544448f03043e0d3c1e447ef906630cc8658a55076212ac1e1427d8cf209f435584b302d11f9e17c81fd1e4e3214207ce13231d05a6568807907fe08a417382a7054605a213ec62904fa26544e88a97153a))) (q (q (ReplayFast.packedGroup 6 0x418e1d290629e272494789432b81520caa7b3c0271ecd346e2718d1a9aaf10ac6ab5043837646227aac0171ea91b36366904280d30acc0344df3802e37ca78fc6cd1e3d469e04c92aa8f531bbc3d450c1875243025cec2551739058e1d481629c7b0cec71e5079a34e40c25c9c61b1725345e12a8d168a9b15348ee4fab813e41e2694c54d1f550b961728d289b9b0edc6e651c7814e02a422a51c18e1a3fb28d7cc99101d402625d900897f7176c5fd51ab842e0d82499d21f12661d8a8ccc779207145368a68a8481c3457440f40c98192062407051978d0236228c8c5710ad2201a8c0ca651c1a29fa8b7c30f04b945863ce8aa0a2af1e745455135813a482a88cc5710f29443600a9190a1d3162485ec55f0b9142d692f8a30a1132a2c5448a7b1816298283dc20f008141de2e789f6a0eb2e044fb5063a1ea47a281fc7a714a940162e190ba9fbf1914844864c9eeb299456689e89e9f290c1c98a189e43156497b440b8c42102a6acc6ef1ab13c4e4d28fa49ddf14fc4b54177927a26f45458a2b147e05dc50a4e21836e07040a24e1fa366204c40b8f3d0ef20fac5224df3802600547a788fc99f30ec467bc22506c1337e8b58beb143532f619d8474988f28c481c8a44985b28d45359055143d2da62b8864492c7258c54a42a787fe0a9a560c9431fe5258e4b18a1c937f270445389ac86d71c5c1b5880e922742a454e48e9a19648f48a390a90ede40e47e98a3c8f4344ac02383288ee307b4370470f8a823f7a356c6b70a19199e406897a8a6b03f401f450d947a2cc451442ed8f42324c17687d68a071a5c28643d78612084c12e43cf83861a9a199c80d0bd508ee65e91f11441062e298853509d505a630e83b501be07ac69141639b66267c6d586a10d46272a017c0cf005d03162048cf880df01bc062816315162a1c3ce81692292207a0b4c163151e01bc5458a870f3a031453d81690e6e1ce440f88210cf21a1c204823b15161e74547881f14f626044de893d1056451c40c88170f021dfc1f2818b245e0f3c515423b94f63e443ce8981137a24f4220861b1b66451c50a8819102e3abc6758ab70efe42640bf8e1f1559058e037873709da03140b1823b066633da1e7ccdb07b90cce2778352847727244a4898d15422a4c540915914ce1b9c7d98cb712b2243c0478c4682c701bc39c873702d203140b1823b18920d4a11dcaa115021104549898d12922724474416389da058c199823b152e29f43bc86850d0e314435686670cd21f743ea881505e20b2c665423b876217cc276825f0f3a13bc4a8899513a22a144f786850d0e377c5b28b5d045a26fc50f86e719d608ec710885b00c2231c8cc84a509990cce4e48949131a2a845498a8113d61b9c34286871f662564047885711ae212c2d786691ee9058e220804f06a61b9c30d867909da058c1998b651e4230b20b1ca931502023c54986e7154226344a489c902263ecc4ac92b4818b01bc1e78a8b150e1e7440f83cf00de1ce439b816907ae29845438a8b0f3a140c5438a8b0f3a2a3c53089e51042102434986910cf203140b18a2b1dca3ac497a416387620fe47fd9075250a058a062c5cf0f3a208420489bd127a285490d80ed19d63abc1fc83dd1fe234440a4834d01a20312281c3b103de18740278147028a173c06780e30bda3fc424e84bb1042145428184090b7e09ec85d847487af2a1c545879d103e0ec430b8697150e2a2c3ce8441104210241eb870f2436182c4c984d909aa02c4955470f87621a5c1fc907507ba4a1483b836087af20840d784090762185c2f98981137a1aac31481ef009e31840a28a152436040475783f907ba21843b885751ac10f3e037873902d20f3c39b9185152e2a4c3bc89130e1e298c4098815103e208c0c187a50f462b044f38a63128226144e083d7184e06ac0738ccb155a385c4ac4ac1876207bc30e804f1d120512387ca9715260ec4409881f1dde208c327840924a22ef43874913952e2a4c35584ed1582298c34889c1130a1a4c4a087791026205448987a510ae235c1eb92f1165f16b481f4ac1952e2a4c3bc8941130a270440988151582244e0c187d70faa20841658f7d0aaa244a560c3b1152e2a4c3bc881507ca204c32790350c2e17cc33c898513821aac314906b0f4a48944308649033606b40d18bc90ee2279c5608f13142d2b061cc8fb70242202c47ac5e70e011dc619a81ef009e051c23a842b23150f3e03783cf0ee223966248aa08487090c886477180de0f3c550879d13a226544a886e70e6e1ce412f8b6516ba12ec2c18cdf0ee122de03388e50cdd1dc683285cf0d2613243b888b68a07187428148b79042203c17c820720091dc67f78ad48a070ec40f7804f028e145406f859f0b7e1f6c03d83171c790f3e0b4806f0e6e1ce41e786e708820ccc047881f232a208c5b5879708121dc43878b690756140c90b477189de26344a489c90dce22dc832470f8f2e1a5c30b8b690a06485c30589930162010a281caf7158249821e7c06f09de25244e486e70d5605a48c287370e7218a43b88fb315320ccc04783cf0dce20844ac88f4879f13bc4c6894913921b9c3cb87af103a0f3c832895925e10f3e33c898d13921aac31485f30c2e2da4430819b035a3ea41e7850313d60e647898a1a8a07185c1d881ef009e43045d381471436) (ReplayFast.packedGroup 6 0x40cc09983612702358407c81c1012a11d426b938984ea1ca294ec4db09ff16d428b40cb825e2e5c39983b7009e40cc099861b0c3a12c427f856d007e4024065938906c24e046b092f70e4609d43dd929ca7132ef41f280e30c96313a9c3ca7515023fdc533467b94de29ec7fb8a608a4729ac5428a790ca219ec2914c4f989e29ac5428ff714f1313e7918816972f038c30e861b23fa04cc1db804f06821cd46dc8dcd041e4e0c85d82250c3618740718c4f007e12c48fe804f0e6a17045cb8516989f186c30e80e3076e013c07d91fd0e6a17045cb8c4ea3fb47d4706914c989f089428b849d177a15bc2b68c4f06822004148831104b9313e8fa914d23fa306c62793859e46194453c5383a7020a4423a837f04b94e0604f809b066a0a444e58474a6ff0edc0278d230a3614640f4856726fb42ec88b807a972f0edc027937d01fa136426a8101007e2e5c6b0537d876e013c9be82911b9a083c9b98d4301f609246b084d326f14dce12e809f01364dca9bec4bb01c60d049bdcff123e94de601f811126ef0894122828ea6eb12745de856f2102201c8fe537389d64dc600d8110a6df070421f500981f2078c679440d8632103475345df8bbe203a291cc1b0a461ad424e9008a6db163c2cd86e2957f02ec0bf8abea6d7183c0808f50a6d308b439353678342067c1b84391872227b29b0c78d13161ffa886c01722194d666b089c726b139ce2ad855d183506763358ac282e306740b88e72a67b1dd43bb884e9217005c009801512154c2e4fa83a113b532b681a8cad0fa93eb63bf8fac9daf3b5c62952b783b6114a899cd4d22663b828a0cb7306dd139e24c84e69f2704047c94f5180264c2a66fcc4313e530b675892b71ea12e265148a351456247c518481b8426095a341c179158519fe6e6820f04b90bb666f867f05da4d8453f467f985a2a5a176c6630f9a173c8bc914118262e2499e881b0cfe2864544817f0d060bb459e84ad059e4b3a9b1c84f109620e49b180ef1e39337e64c8cdea6cb0b5c15b467f899619fa9b0ca7d0dde4d823b6c3230eda1f5a6fdc0ff1bf54d8e42b883101de38da33fc67f1d094d8652f8a2920aa284a9afc03b006e3fc44ba535d94b212ac5464ab3956629ea616ca9d0dde30b27d3c3491efd1a0e3418fa6954b0e4c55251119d4644421f3c0d308262b0c1f3844ca6b70f9c56153599626217a9abc03718e515de33185cf196e304c7428c271dba1ad435b857726ad356e2e7880f0de63a146ad8c2699bf337c518534387620cd41259342a6af067c08a8cd6a6671ccc99953558b7620029a9c72f00dd4d461d7804f066d4d3e5038779140534fe1db8d3ea69b0b5423a534b839a168a9a4d179102645b22a9c5590aa61ad29a3ca9d0dd22a3a9a2c4d709354d0e399828a96c3296c5358b61151d47ae81886450c9214e40ac894323d54d0652f8f6514f54cfe19e822905254cf65488833150d4cee5f98614a6732a845038c231491452e8a58aa095632ac400b4c7783c631da99bca9b151a1dbc55153359fbe15147ae80771e554cce1258726a66307542274f2d8f823cb2997cde919854cb697e849925fd4cae3e08764a65328c46c18a1aa64f29944898c12a64b0954393532381360f8a5dbcbb700294c862b684b8a63f0b5415b531d9492105c50f531b8b2e166c391522f882e3b6a1f1d22f07c5312e33c8c4a860f0c1c1818724a6330c241868724a62f05947ae531585561e343af5309a04a4c22989ca570f362952988c72110014c3e2ca859118212b7697f89cb15ba1c92986c3130f8d2ac62708ab0a617005c00a92b4a61337d452a530794c2452474252ff8e5236bc39152fd8b2a164439152f78e4a1664394400d82ca07040064ff9a5ee3fe281fd03f14a54bde03c8671216d448689089430ec14bd68c992f3952e2d8c547528fa5b227ba8ffd28f23fd4bc6377874ca3ff47fc52052ed9472282c7a389daa4e716f434c8805067e11948de86e08d8335d493984170d814a2656882ad05464a2404b52e7945628b451884ef14694b8e2e78a0ea3eb47d453152d993ce27ac27789e4a3d347a452052d39f52113a8f9d1f3142d400690b8165250a400404a52178136027490b52d180ee01d43ca52cf928a26244e28858a58724f44c089bd10b14ad6021803f0c290cde19b86ad84920a420f8c66303e2075c3564e23952e388c5474f2f9e5e0f82959c10b1ac14ab640b88152557244c3b79146a5530cdc148529b86120c3c1ed45cb8a3614642b385caa46b0dc464592349ebb19347ae864883ef10cc0fb47698ed2308a947c41725412e460818b90a4f715bc25c526b92021eca932c5011825495e8ab8c06a26712946a34f778566495c89987b7002a05941f08f771f39497e06d80f90199495e3dc82b1226549167ce807b02be125a6b4cd69099d48be79b82b6a45b1324956521f83a61ada90bc5410231484671b84cea41b12cc88c520b9046207c204879715ed480e29f92451581480623f830508f147d68328a60a3e7480450f4d5b81e2356a8f8c94322e147a68ff8a3ea3cf0a4c147830304b9477643180d69e4b40e47924ca5900a32943ff49078026005c00a8906a31318740f286de9a5b18742e28d2c9ea33ac47a850bf8ba242fa7fdc4011ff539666cb8e589daf02ac76b4e9181523a426a0ce571a81)) (q (ReplayFast.packedGroup 6 0xc4468191f5229a47cc5c08b8885db032c1db8cf306c211ac6e6413381f2186c30e83b7026612ec17683411b7208b42b38a6316be29822b3c5cf0bd64c1c5af850085db47d48a685cf0bd63a14331915c826703e42da813701b618fc2e58133013e186c30e83b7009e0bb42b382910486373410783590a8e20ac5ff45b58c7e172c099809f01f2186c30e80cb076e013c9be8cf305da159c03c85b50522090c6e685171642430c107846926e918fe06583b701be07a467945cb8196013c1db81e3027a026c07c861b0c3a0bb42b38dcd04860d642188c768acf0bb418b834123ea45342e792650bda12742f5851724b2198c2cf91610fb5090e1db804f0cfe0a42099c0f90c36187406583b7009e04cc06d801326fa0cd461d824305db1cd403793788487004c3538291139636bc18482430b8220042b7851684874de4888928523ea0bb45b487608267013c1db81330ace090c03785471eaa032c02783b7027a0cd49c083591b99090e07c861b0c3a090c02783b7026603e430d861d26f2151e1db804f267e151c03d4567809e0edc09980f90c36187409b937d0ace4de439a85468acf187430d86a7009e01bc2a3911124c212c432285690a2d151e1db804f068217046dc85170962010207cc0cb076e013c0a18ba7123e34fc06780db03c603e42a381330c7e1ab43e185cb00de159a3e1c6ad0a8e032c69f81e3009e0edc399938f002e38422e5c2430acf3cec28c85cb0ace4cfc03d46ad8196013c1db814301b603e469f81e30a8e04cc31f80cf123e2e9c02184d709321ab412180cb1a7e013c1db814301b62e9c48f80f90a8e078c099863f0086135c24c86ad002e30ec19a80cf1e76479c14882291b5e0c2403d856b0b821d846c291f524ca339c99346ad80de191477c8f3a8c7f184c26a863e8a8f03e40658b8d0d5a03e4027891f0a8e01bc3e1833b00f616d429891cf0a391f0e35680cb009e0edc0a1806f01b6247c1488dcd041e010411484d3223a01ea356c91f009e1ccc26d851b0b6a01ec33dc229067637322a3c0cb009e0edc0a180db019e2e9c1219379076e013c1a085bb0522373428d820f09a60102121c73526f103e6065804f076e050c06780f91b02165c2c687350e6601bc28a849d0bda174453c8a7114de13bc53a40f9819634fc0f1804f076e050c06d8ba70d4e04cc962804f019634fc0f18ba701f104ce1128243002903e630886a6819704cc2a3867b020203f407c86ad00de032c48f816b02060edc02787c3066a0c3c1448e3d044a01ec01f84b10a6e4a323e1cd61087e13641fc83e105560acc03d803f096234ea2a3c13301961ab407c867b020203f40378735076e013c3c78547007e313c112849d230645fc5de82431ac232643e1859d0d3a4d247918be48a8f032c48f867b020603e4356806f009e007426a85470a2a12c485d807b045238f41ec825c923f0edc06f81e91a45151e8c1849b0abe16242a341338cf6040407e80cb076e013c48f8c4f09aa145488d80cb076e04cc69181e926f904ce1db80df025204ca627c03f044a090c6b084d90a2a1634735491f8cf6040408180fd01f21ab439a80cb076e013c48f812903d2313c6b0937d096200fc1128242989f027c627801d0962097471e807a989f00fc67c83f91cd62e5e33c9218923f19ec356917f093a03e4080806f0e6a032c1db804f1a46033c06f81330962031c0fd82250486358448f882b229a11e41fc85ed171220242e885d314f225e44da893514ea3e8475f491f8d3a313a33dc0f90d5a01bc1db891f01fe19ec06780df02522e5c7518cd9093a47f42f64ea38b7216fc6b0842f0265336602780cb0d5a1cd407c80e31d4614525cbc0f90d5a01bc39a80e326fd19ee07c86ad00de1cd406580e3076e013c33d8d22923f03e4356806f0e6a032c07183b7009e2e5c803867b839207bc71a867b270e336448f8a6a99b33fc47fb84bb14f23c8c4a78cd90d754dfe8fa8d85184d2e5e356873501f2032c07183b7009e078c69180df172e3a8e25d937a972f070409980cf0e6a2e5c06384b10a2a16fc7514b97838204cc0e18735003a313c5cb85151d473a8c2b4923326f338d49b9d1fd270a17aa5cbc01d0382038c5de8baf24662e5a8fec5d10b9e297271aca81150a29ec65ecf2318a1313e2df8515175e1b725cbc82b08f20f9462746ad81f2032c02786ad013a04045cb801d1c692e5e06583b70d5a078c69180f901fe013c1af91e68d5b03e406580e3076e013c3568d2326fe07bc5cb8d6109b2134c9bc801901f60974148834123f92e5e065937f01f20edc02783351b9a0a44112824926e603f426a860925691ab607c80cb076e013c06d80df02522e540638b970a32134c26a8d6102220cd43564b95803a08945ca801526f213647084b97818e12c485d807b06764e0a07cc0cb076e013c399938f01f2358426d937f0a36036c2c78b5916a6044207cc733076e013c81980cb01f207040f180951a46135c06f851b0a32159c099d0bb197a01ea065c3b7009e2e5c3999033019602749c5938d2175032e02783b7172e1ccc9c7812f0266186c30e8d6109b6032c85d939127120d829c8d0bb0e664e3c6b084db1776044400d84b708fe145c2dd882a81972e5c399804f01964a729c7c24b066a0a429c6c0f9012a135c88e538b825e2e5c39983b7009e) (ReplayFast.packedGroup 6 0x216c3498c30921b2dac3d785830e311976214838a870320344048c43103a46fa035c237072e1c54405837306de06ac37887191d42243407680ef1a2220c476c8e92805b00b45a88017002a004c6b089c7211e01aa0b8c5d70d12361c2fe848b0a5501ae00a80170026208448a802d04be01ac9ac843c80d749e40168b511c8a20847a88bc90f622d04411806b002e005400988cf117200cc1c08f1b07262cac476834907d619747db844f0796218456681709657005c00a8013104619e484d890b00d63c141058b2b1f9e49544704acd959a03b4406834d0696344430043819ac2271c1c0509ba1363b6c808910d1ea22f2284dc02d16a2005c00a80131ac2271c847c409082e49227a8c015002e004c02189c70e62357658b872680d700b47a88b51002e00540098d61138e20ec4118be312a500b60358f051ea2005c00a801311fa01ac7828e45005a357478d4ff9939e2f227a8c6790d0230c67a890e29657438c4bfc823127f19e47a8402d80d63c1400b8015002624fc0164915922a007a49fc4091fd11b1e6fb8cd70d6d01ae00b86c700d624fc87146c796564434414825f12fe1b1c9ac822318622c624bfc06b12fe438a595c06b21c6005c00a8013122a2cac7a8493f802a004c95a45f58b8a1cd428d406b802e0054009803d138e01ac2fa8341211e24fc483806b179201bc1e989b680d724fc4838015002e004c0218d61138e1ca488187311e36007c59b8937196a01aa49fc015002e004c021803d138e3fe449f85f49ff30d0441485c50e6a145c84d88068beb2f2400b80150026007c2fa890b0f3a005c00a80131892208433c8689081223840168f1b156e3fe22fac017002a004c3778c1917aa2c3c80885f50812203c01683671e3542fe1a087351991426e2b784b69ff33fe4476406b9ac2005c00a801300d643844a9406b9be6205400b8015002623f400f8c510306173c6388017002a004c47e88cf117200cc00f8df31d5e20540358df4a11f0ec4148508597860e2a83dc67918b925fe00b897e9fff17442558ffe92ff004c00a897ea0c7171428a5009a0c6254a7fbc5d90dea203a7f4c017002a004c4118b3b0cf24ad48714fd18b4a32dc7598e431cba215a6aec6ab0026005400b88cf117200cc8db88231a1a108c65b8819102e37dc89d4b458c2e2d125cac61b009e0ed408080fd172a010a652cca51aba43b27aac10101fa2edc01f4ef98c12070c97f4ebf81aa17aa751c5ab1bc13a5e53c82ed19013a1e842872891832e1c713810121dd1d1e2e88f43102617a4169817f0ab620f40338867118223dc3a380d7000e02ec7bf84ae8e8f17442f4855b09561e1c06b80bb0172203c3a390be9c6b001c05c90bf1e1237362bf852a9abb171c03c83429aab0fa49ad4d3b8cfa29e2691d0931ac133d690e8a1e99b3099c1ba4c7399ea3552627c8dd1fd530262e78a5e97cb282c7f48a1e978319645134bad87c20f6c0de8fd0974f28ac5118a35178228ba5c6cd5d23f52dee5158a3517de28ba5b4cd75143d2c566c191b906e9265e5378a790ede29ca4adc99714b9247e7ee89178bda240e52d84ab151d1f0e508841714751e7e32c8a488cff0c1c5d641df81fe077c06f813c8cf708dc261879f0e3118fe40988170aa205d484c45b5946228ac5b28a2c8a8f1dec58a4523849a2bd2275c4bf09862aba269c4830999116e57487d701220b2413090ea85db3c8c53c86511509090e6d98387070a1a7c34e89ca83171bdc407416d9be2486a099d2fd0a8903e641f88cb0b9e309c2fe8c73000e133a065c3b7009e032c31f81330e664e3c819816d00f603e41a091231b9a062c4e381e3027a036c2a384d720f5062e2e0929d0f7615bc40040f98c7e05b403d804f02661ccc1db938f0316036c8048013253a15b407c861d09b6444430d931b0e4619143cb8d85103d062e31f816d00f604cc1db804f0e6640cc9c780f90c361874176929d0316135c12142ed8e6612c404c8242831718fc0b6807b02660edc027873320664e3c07c861b0c3a4a740c58243922e02544ad8c09211d062e07c804f02661ccc30e9111268905b609987330cf504ce07c861b0c7e187406583b7009e04cc067937d19e601e40e481e309a616d417682170cfe0d046dc822d08b60334291818b02da2d6c94d82428317170400d87c30cf23a5c28b84eb031616645b488008f871f0c3568a7b228e1ada3e1c5010d6e29f2356cc9315d21e5c74345238a4645748a9909b226d19fe09980cf076e032c07c861d0c3633cc0e485b505da085c33f8a97151e2a14373870522ba179c35b467f876e04cc06780f90c3a032c67981c90c3647d48a6866310260d4c92b86b70ef24562269c0cb076e04cc0678cf3039203e430d861d09a616d639a806f1c6a16d42e5ca6b14f219445bd45b59e46361435b44ff8ef233ba269c0cb076e04cc0678cf303c618fc9be804f05da085c11284ff05220d0419a84d3126e240c47e80991be62ba2269c4b109a6005a27fc0cb076e04cc0678cf303c618fc9be804f008212c42da89cb09a7134c27f45b5808203e430e80cb076e04cc06782ed04ea116c31f937d009e186c5908477048620ac1888d4b0a8e170440084990ece15c432285230acf3c8c409445b8266033c176827501960edc679863f26fa03e430d861d07f2116c2378b210486)))) (q (q (q (ReplayFast.packedGroup 6 0x245c3cb87c10e361c84009828f0516078c09c833b0f2a44642b58e77103e19e436e8d84922f0ec402084e10932138c00e80fd019e032c4e389770eca25ac2b88c9b17c60cd448b8012938f0104270824b0026126427180fd019e032c4bb8571122f39dc13fd1fd04f7245c2f68fdd193d010607e80db019649ec13d87bf0e5a091c666804084f703f406d80cf019649ec1d8876718621c8c396824b048e09ec13f80411792004c710896f0812078c23f882b0c3247f448b85ed138e196464fcc9f14dd30c607e80cb24f61d543ab80db06be126c04a824704290a0e1419388850310b41ed40fd87620d8407e81e305023a9c1efc7bf0f82004a140c0fd03c607bc1d892d126fa15941b082170fc2446467c80cb0ece0a0404f84e10b2e02548d282ed102630c2140ccf90762004c6f98335105611da07ec3b125a24df42b283610fc24464065927b0ece03f419a828304ea0a04392872925ee04f40a387570976004c07192330c0e07040dd83df1fe225d207ec3b106c2085c67c80cb08ea10246ad8d611be6027c3df876520fa42748d080cd01c603f46188ea709763a4a753c72304f21cb2749cff1138e196452e4df399364cac0094d61837a497a6adc3b108ea102467c80950936138464d8b170ec9326e83e830b188b10b40094c3194b637d45474c2994f21a245354be388ea04d41444bc9849609ec63b8012972b06dc8d88adc96a3286c1cc89ea966b185430784dd0c4d2cae0e28c9a96471e6c54f4acd94de29cc6338a7481331cc41a0828a812f43d48734095812a026404b801292eb25d44d8893114d628945338b4b14b9273e3448c5c938f204c8488a6a92ff1ed43c588010abe1d724a9c78b0b861ff24a5d0a7085a11ea49fc42d15a524de12687311e2924563de87bb0025242e37086df0b8a188a483cd670c2924161d68bc3070923f611b8b5e91db136c6b248e1955a20fc56189010f063ecc3d98813119f155462948b9a666004a16ac2d50689217e5498a1b188a280a32ec01d00f215bc840460d944a0d2450745f5875236aa2a9cc5d0bee322a28bcb2319150dae30e804f0be90c7e26a8b9483eb20d470984830bd906e60278db3020630a40dc81f48433207c17e8822833b0edc59a406b925e283a019c6e715cd00b625589dc803f075c35d40138026271c00a80171ac200cc5e4801f005a01aa079c66b0eea204a021cfad1585007e00f819c805b1e5c4e7401f9c8a03cc3cb802d10be00cc5e48015002e004c10c840900861ed400f8e8f0776233c45c88fd1be6314440a87d5030615547d240438026005400b91a7077600cc5e4802d10be010c46788b912161f1c7b0872f11fa241c5f78833204a1ba45fe8183043a3e9210cc017002a004c476819d08121074566419d802e004c00a80331792010c4108797129503ce0198ff880d7423c4104033802e00540098d61138e08644a98be3006500f62a985e88067208c41080f3127e438c8e0870b0026005400b8b0b104620845a08fe901e624fc8718fcf11c201bc3d888cf00661a4c5568f05221a00f445c806b120e171479d861d1fda3fc448286f30de2039c41a406ba4f200b442f806b16a220843d88b41002e00540098033119e208c5858fe9127e438c349885110fe215c45c836b073a3e5c77181db10960c7c22940f3904619e46188015002e004c016885f10420674388880d101608647f48f050f622c2c8868b41104640443858043119e00f445c80331f9e1a4c7f888e1155a214405f806f114621bc68380f306d6241c2e28517093a306c2498e450cd614b21b5c047254d067693c880b005a217c0358b51073a1c5c00b8013002a3fa478288210f622c2c8868b4110461c2c02188cf007a22e4019897f21c63e5c7e784c50d2623844838aad00de171428b849d1c8a306c81b819c843349e4016885f00d62d441ce8015002e004c02188cf117200cc6b08237082e427c1ba8c05101620341a6883b121a208438b86790bf606b43d890e3155a2144309883510de12fc24180f5120e185c78285e91d4e0c7c6e4406b8026005c00a8937005a217c93c8017002a004c03588ed23f24022035c915002a005c0099279005a217c46788b9006601ac410882316821ec47498397046e46fc1ba838110160d341a58d4706d606b42418d11107e17a447786591db101ae00a8017002635844e3865d00d6207c3d88015002e004c46788b90432309c1b48d5a843349e4016885f00d62dac40f87b1002e005400988cf006610945568237072e339c4858c49221a1e5c1dd8915118e21b422088b921c62cac38b8fef0c1a203470985d306e6133407a804721aa09c410c832a8c1b00b442f8015002e004c7f782370e2e207c3d88b6b0086233c45c80331ac2203c6a384bf0906122c48385e91b0e46dc30688e0965722e4019880910161bcc378931506e620e405b8fdd0bd6238432791b70d2e42da035c915002a005c0099279005a217c46788b9006620740d78ea116563a4c1cb82370702310c035890d10161bc441f8373107223bc05b8fdd0bd63b6633186949d27005c00a80131ac2271c32e4b2b8812005400b80130882108c566d1a712a5197632e8952922b110400a80170026233c0198915005a217c00b80150026233c0198409234e3c6c11b8423084a243442d49159042208c5a087b10cf2) (ReplayFast.packedGroup 6 0x2e9e504842f086241fc3cb8163070e2e9c32291bd12d628bc3cd8a3110523dac38f9272974f41fc3cb853f0b2228bc3cd8a311aca28ac3748ba6a4f3033c06651eba34e49e442c8441134a25a48f584f6a4f306ac3498c26a3d7102417e82190d12289c33c82e9146a21645048a2b011e40a459083a5145a28bc7ef83830a7e1504129803f20fd216693c8a2d141228cc5108859250a17cc0b186ab124a26944b48a2b146a45a48d38cd308a232cc9438a2f0f6a24dc4f9928d10163dfc32786590cd6289c4258967244a215c41182e90cf247ac83f528d9966114466991a71fda4bac4258ac3109e259c461885710f6208417882fb1bfe114c138821b03b6011c42e811b000e3c02943c45101e6212c4b38fbd10411f7e3ef9078a4f3288449289a512d228d493c8a2aa50b24944d28969071a0e744f98a3514563b8c51692799c6649b66698451196641e67d9926c90b328845188925134a25a451a8e1d1f5a11448d3902d10b232ce20d8cb2a05b1e945cec41910412af679e881282c7058c51949058d0e3ea435b41f18d0e40b20b1ca35145228244d289690cc6058c4829079145a28ac37392eb10261de43c281f1073e205c7898cb701aa05ec63d86bb0af216bc0478687157907c651a8a291412058c48290791456198c51688130f0a1de437392eb124a26945ce85eb0bd203542558ac311b207c422092d6a0f3093433183a721ce28ac6f487310e663cf451184ab0639241651589d90cc624944d28969106628bc4098f3d0f061e1449b8a2d1bee023c4828a2112ce4c1441149059456198c22080cb1446205c25587e710320b4c789817f0be1058e51a8a29141227cc0b183a1073a27644828a2082c728a451a8663141249e44ec8905102627645158a290cc624944d287790e8e058c51347478e8e3f720b1ca2b0f063cf43b38a290cc628847a08833145e24944d289691fe620bc6fb8c4d12ce28944108823133e17d408181630f2e19e418790790c2a186c274871f194924165158663124a2694220881710321d9c3c19099196e3e5433e8a25120a289a93cca351452198c5158a09124a26945ce85eb1b1e17a406a84ab10261de43c28ac311b207c42208fa5102d07c60898a290cc628840f881d71fc92e760898a290cc628ac4198a2f124a26944b488090ba217845c4881725d6289c3b387851fe637dc5ce8a2103e2075c4b3930524cb2df44104b9d888243d45908fa501c603549324905875a350c0818905070e1e5c5ce8fc9257a084c3af41b9875e186c0dc526582f60482930c1e70dc11d5e30b875682ab0554066525f950a16ac550445b80ca116a55fc025157d05ae0b0932282b71ed4564400d8386003204ac15b012905560aa809482c3058404a41098212025206cc0d90129036e06d809482cf059c04a40b5816a025200dc01b02d5006600c816a821b0064086410f8032043a088c0190221495e32c89f8a49f136430d8612a493072436e519d8b7213642894ed38ba23b4a892c3b12249064640f924f2339061e0c88187179147ee0678fdca3cf2a1452481d713dd434623f90d108f13c96792923ca39f458441050ef9e5a43ba8e0cc490d0a3b9464d4993932602c404a415d82ba02528dbc60f0c2a185c2744015802a0abc99551a78b9e2bea8d2c1ef0c3a1b72877c0130f7e274a5c7c617171d1a0e226844f0d063a422f0c8091026178438041938ae211e423b819305c201ea868c30521a115de10c857681f703fc07d90eea343308454542438206090a8c1c0e31f3d45fe61984788e37138c38d513ba1e610c4394828706fe437a892c40508e944460e28adca21b2454393510b8cf232ea877cab1012943b62718722a1c747a45244f5b8f023d6a862c24715e91486292852086170c2c73784e7265532a66548012a187174453750ab8956294a84ec09d01361f2a84dca3b0822289a066c0cd012904160c683dc807f041401f4f0d9e1a29ba464c57f053a2264464808d0d1e1532848c1ef105211fa847c99f0206350c5ce507d8ae20b8c4a1879288db200423687fca06328043b789fc993f15c41728c9ea01311d494390c507053fe619c91249fd307bc30e86e49faf1bcc40782070e2d3a1e74387229ec31adc9a586b49ea307f411040dd81ba025279dc59b0d4d3c1623c847f060a0d1277cc5970386004a771c24d0e624cba057c857113602ba76cc7b70f72004a760c6e70dda08fa021ce7f08a2010a74fc75f0b2a1d8a69cc7bf1a713a5e1d58b5a9d2710cc7eb4e2182f6335a6f9c09d013e10ea22dc77d08b536c652b8a5b14a213bc5294d6f87c20f6c0de843c9ac32b546494d5b984a278a00fc5ab003d327e1ee929f031a01ea64dc6871d8130c68188ad195a20252472c8e5152d127e2e88fdd0bd231c406a80d1093d2f8e7d98815102e023c3c290aa97930acc1f049c794263174514477190521dc2378c6f11b6109461288d6f0e49245e27187578c161a7438dc6111df2182a16dc2e304550a1e98d92fe84ff442c272801307f210b40b083dc84f719f462e413994f619f453740fd9cae24f2020c0cb076203f406780db008204e404a8247044a085416d875905661d5c39291191d3e09fc27282af050e186413d85d114de29d474b8a4c850f04040f1860f028a07141438be2827303f41af804109c2126427180fd0762)) (q (ReplayFast.packedGroup 6 0x30ae1ce933697c730ac5e08be3206130ae50389ef17c70e8499b4bc193d21dbc4f24b6b905242ec23c847703da2d4e19f807a968f1cbc2dd87fc96073fec1d2842916b62ae457ecafd0376006257ed2410376006a57cc4e50c1526be35a86b70aae26ba55ec5d702e238fc0038e7a8fbf0424307475796d61ebc7ea4707811e1f7a341cf1717c512066f4838282c71864240411f946a19fc0b18a23124a26944b48a2b09561f9c383864f247a198c32c8a27023e17b458388090ba645a42ea87790f0a1dbc38292510d2e01c40338a2f21d6150432488dd03f649048018e2c823f28d43838659144e198c91e864f1466058c5118a2b0fce12ac33f8925134a25a42f18757102a2fbc3b387791e7a1e14517870f109e212c0338ac3096a2114432888911ba36548018feb1912011408f8a2121761a0c0688de11ebe1c144078201043d1a0e41480cf13b2035c1d981ef016a11e409e81c11bd5047e341839d023e0122341c68312ce10646428af88eaf033c0b18a23145612ac33f8925134a25a41f288111bea1c0410b82cf0406202c3758361109e3c4c1c68839088202dc068923513b20ea4504470782c6288c5158a350fce12ac33f8925134a25a42f4831d0be2205c40685d30baa1e1406785e507ca3c4c427821700e220e41b089f303fa0e341d38c05141119fe0b18a23145628d4255866d24d116d63d78b0287ab1cc41a08fe3100220a46f2416382c60f54516872f146228ac2da84dd146a2e246288503178116d65198a2502c60f54516872f14621ccc4f98a2b09da249451a8b891e7a3eb462886ab0c9e19643368a27234e3b5c5108707141216d41d289d9074219fa2daca21146a058c1ea8a2d0e5e28c47d685b5076619fe51a816307aa28b43978f3d102a28c439989f3124a26945108fa50c4a3a3c11687970e5a0e0c26d90f48b6b28d40b183d5145a1cbc79e881514623eb45198b890e6627cc5158925134a0e34952839d14423e9416782cb204a1f74517859f244a469487a867915f90f560b1870b00de289c49289a512d228ac51a86e70cb23d0c975881305a60f54789817f1fb90f5678b896708a2208c3479078849f1a3c6d24163849e28941ea8a2d124a26944b48a2b146a38cc936824f144a0f545168a2b146a3ecc0b190b50b8a28842da867f10521d9c8f58b170ff9058e1ea8a2d09da058a127c3d5145a13b41278163945628a40b18925134a25a451a84ef1f66023c68686d1155a20fc46e85af0eae2b0c334881710b305ec35d4757946a1e1440c424f87aa28b449289a512d2185c127836308c21d5c5108b8d14561b9c65d86790c16183c25d80e316be48d411b8239069a28d46698c551f663d348758704833b07bc414819c8eaf093c33fc3d5145a28ac3738441146a42d441485c51f6616d43b387fd100e1e5c1a08cde8b6b2ba44098815059e19b4789424f946a0f545168a091456093c7d98617090227642208925134a16d451385d11b863d0c2c590988b6b185c2818b47021643da240c3ad0485093e30b83d5090228c41ea8a2d1442093c33c869d0d3e339c5b58823103e086483f8409083628ac49289a512d2436451a89f308a2334c470424f8c2e0f545168e6b0c16183c25d84d50216042483f824f161e28bc9148ed9042e47dc3b38ae91455120651687cd0f3a207c33c860b097616d2230ca330726118451043d589020f5433f8b8889030f5433f816314521374394822d16a61e5c5198925134a25a46ea88c1171624544ec819b0732208440f84230cf21a1433e885b166a289c071933506e612046a3467f89ba1d5a230c36314660e6495280cb13b10f5642c86ab08c20f542208a2509da19fc383ca31196a24944d28969146a3cf47578abd102a060c7d691a7107e3e9446e8b2e8cff216423083d5144a19fc51a85c510521f3449289a50e0e044c96f8fe90d36193c3a38a2690b32894514868110b228c474284bb1736359242cc7cd17110f5651a8a33144a28841c98363124a26944b48451171a1c1c62683d5196a08ec65d92dd022620f4425887f1e3a4ada230ca35144a21640b18a25250a11842e288290cfe47ac0f388230cf21b8a4e9c1ab104511865048a2508c2350c615467f8b8a20a433f891513a51186504927313e60e942208925134a28c479e8abd1f5a20546e1866d1f4a289c74784610f2e49744e9528582c6289430e88591857289451a89d9088224944d28c2b18260354409881725ba4262615ca09144a193c32c8a2708c22c8407187e31855118650483a502c6102487a8de906fe208434c8460a4e7093466083ab1bd1043e0e0810ea40b137490251b99596202c6214eb399a61a047598cb310ad3f7e0f783ad08f93ee67908d8c9e3b161c17888569d131df410e8df49acf267c76882491acd2e9e2e886370c6a38d40a7808b0a552bf66d583851d12289243ec69f02022d12383ca35146627641cc85f3237226944b48c270d261a443838aad08462bf458a47078be646e451989d9124a26944b4870714550f5620b83d48e0f173c2c592dd1586309c34886930d021e146698813102a0b3c43e80d10bce385c383487d8732173c2f6802b094a077443c887d10ae351c78e458b8cda3afa230ca0916421e5c2f98163141210bc218907f1f722e9c1d683790e5a136c2c5862308c13ee61bf8fb91fbd) (ReplayFast.packedGroup 6 0x351426b872f0e461e5c97f8c3716c20b645e08c0717c6171430e8f5d0a26127464a8c1b0c9e196493389969ebb351426b872f186e2d842e2861d0a26127460d92250c9e475a16ccd4509ae1cbc3918c3716c21ef43cb92ff05b2430c089892f00a2265c6038821103e2f8c204867908be325408c8b2124490de66a282630e5e481c1bc8915264a004a1bccd450e5e303c7ae83a506f205ac912c19b186e2d8486180e120622dee865855d102223cc5bd8d8908221a4462a8d5d889a0c64287437988120de46ae4f5d85b230dc5b08385081207140de8fcf1eba265a903c263240e0ea425d92250c3a0b641c2838704a6272c0f280db0281489661b922516c1481e25d8263186e2d84903922588b23a12903cd450b8a430c5e084bb186e2d84070872f0ece481c3fe880110520c5c47985cf0c023a142c580eb0d224b74287841908a6113408a92d4a40f0b64842c7971f771c8484242d9986e2d847dd84bb05b13eee61b90c31a8a1cbc7dd80ff00a21c8c3cb8b611a8a481c22f8bbd093a306c497864f2466265a903c459103d3eee6a289151ac930de6a2872f09ba303c61b810b1f7530de3b38d45240e13747078bc10c2a184433c861717c6198c61b8b2111e5481e39784dd181e2cac48a872704aa0dfc4e58907168e16ec41791eb88ce2002861cd450ece0e9c86151538cae3512861c24d21261cbc6618b270382004c48a8305066e4ccc2828800a0ff2d84410881f081219e478691490d2241fc85ac1651e6e46f4324507f95121dd43bb89bd127a26048e88a2b1b3e0fbc40b864f074a4b040dd8648a03f1dbc3c18989138a25144d58a2e893f265c6718be30c322f0432c85d10bd212ac24f50139a8a0d043b3917117c6194c33e8cb704321adc7d4850e9a671a8c35080128f971ffc69987ca9ee32a1c3b78a90893f2a1c64c90c3132e2a243ba8777137a24f44c0880f093e3f74103834f01aa1c5441e874310ee3ec27a8c7671a8a320c99b85c310523f8c3ff8317067e01ec54489bd127a05bc99e88891a8a171413180550b86079c4148f5117823dae1d990bb01be3dc423c4f51a06203845448777008e35cc7a88270990720a448a8c831ed53f563f18b209f77245487681089ed7245400983390ffd3d5627184e502162edc0844f0f95121ddc4de893d1302265c8618659093e3ba61a5818a9daf089404c4de3875e378a73dc6110c1604041434e459922004a71dc4e309ca3d526f1c103164d34865f18663185711645f18823043237dc2d28e3b196e143a5ffc341100123e622c8be3240e32dc2d292ab1bee23e25f1ce4514f523e640f8219104635143e6850f1a163ea4659842503561ae45b48603197213c447c8a89127a28fc5438a2b0eee4cf4561803111222274787903091f31dbc3c2894511f1143e22e8a890f0a4b3a22ec7770ede4b0a07dc8290b7a143c34c8f070a6203ea22cc5f30d023482173c82920e23c1c07dc07b237a1dc2070d1790ece0e345f18c2b01c240c499b839716d20b9c6a1891508b217d4590925d07062d84071801304a64ac427087231f3e265c05680fa88b345e41738be301c240c499b839716d230ac6a189150ece102487a845d168e015422c908f187e265c79185d10bd22c9455944598ece45e461582e717c603848189337072e2da46a1891521ea117422c8b4708120e345b08fcf10462cec4cb867917fe07bc690ce452291116685d845925252ffe5ff8d21067e16f48de8d3688bb30ac0709031266e0e5c5b482e721ea10248bc8be31a8624541c68767105211a4233845d1a421cbc9aa4d2196c2173c02a861f028e033c59d8ab30bd911760708be3071a40c499b839716d230ac23482e721ea350c4cf8103211e094c4cb85d1170e437c02a813d019e036c2f6849d1ac50b9e0709031266e0e5c5b48c2b17c60e348bc87671bc617d44cf852f0812305c10782131a421174233836105ce037c5c9807b0e7616dc58b88009a43267c2fa8c17041e14bc0818e7b067e11641b080df172601ec39d85b71a421ff273dcd332506493c39d4e458ede29fa6f1c0e116c23264615844117c62ccc9af85cf234e337c72288111f2a306c6d2855b151226f4543915f2132378c8084e45a6be2d845999179102e4ab4327866d03de36948b38e2d8c3a3a326d2c76f0f0a271483c8a9099bf1a4c7dd4b6194ca1dbc530426394aa1dbc52840e1940e03845b48397266d03866158be3071a45e40708829150a098c2048b3b164a20845358a79211e464a131ca850bea0e1407189c281c345e41c68be31856098c29790f5258203fc722925d1ff2464c0f780e08a5f43d42fa426384c645e45f18c2b0ece2d84297924f0cf2166c5a3915296c3098c5f18c2b020614be53591790a5e1e5c2cd92df01c114be8bc85bb153a1d9c5a387fd00de2a5c4cb868919cd098e5f18c2b22f20e3402a826316c229ac6a18915268e1d9c66f925d16420e0c00980e304a64ac4270852f1c1a2a12297cc2b071a45e45b5852f1ed63e7c4cb4cdf94b629ac6a18915151e102487a8cdf0b7a45c422c91bb12062bac1c682171b2b3ba41b04cdf96762a125b0ca9d187e423c542899705da34ec2e8901e84c72f8c54e8a9704c6404c2fa4263940e2a5c52d8b6104c6388a615ccdf140e30ac5244cdfa062337c51f839d1519337e818876f1486))) (q (q (ReplayFast.packedGroup 6 0x1eb433f42e7932e0b9c5f1867d05ce2f8c2ba81cd16d232dc22ecdb71a1a301a173cd450aea265c3978263039a2da46db882905ce086441184250a1e197c40b81750c7218dc28f85d71f0a2d82173cd450b7a02744cb81cd16d219e43448b611a363e142a485630db618645e08fff1e1d04e66a282d9039a1d9c2048603085a245400988230cf225143b782e702723c3441485bd1a363e14401854908ca158c37042e79a8a1cc407082d90c0607345b4842d002615d44a289150812208c4268db710421eb422e876f0cf21d9c05680fb17c6452433484e5102e18540bf80e306660dc207dc5bd01f6164417349459a8a1cc481880e10e5e0b64301842d122a004c2048823109a20840e68b690e161f344e2867f0ff521360e68b691a8a1d9c65a868f1a1a2d844cb8be309ca03ea33fca8904c63e1c119826d05e2203413882170dfe011c1fc8bc107663652301c4091a8a1cc481880e105b207345b4870b0f9a23e43018989138a19fc6c18233214119fe0cd843e8c072da447c8db70692102421f819b1df62d047c383ef08b90b666a2873101c207345b4870b1b6e1f3417482d9081210ac5a088f906923edc287805707de3bec3fd43579682208c6db8d450f9a1a1c28780571d7621343fd42d985d2351439782630e6240c422081cd1b6e1d9c16c8b61128a19e433f899706ae2f8c34386030a1e3aec08f83f915720f6c67682ad09c6059a1abc09b013e478c2e183571a364cd42a2860f0d9e191233fc94505d235146db87670d1a19f4347850f17c6197c1ab881707de19fa4a2cd450e620ba43978263206211040e68b691b6e1d9c4118c5d084a047c1ab8be3196e180c2874357867220a48f185c31c9e429c0f68d5706ae2b1247cca2f109b1dbc51547fb93124282301c081010e1a14576881f1fa21eac3c28a8885b3351439880e106720ba43978263206207345b48db70ece23e465a91e30b860b6428786911a8a20a419c8c5d103e39743d58bc1145e07bc72742d99a8a23e4414816f00f6100c5b5847b076607245e080ed1ca507366a2876705b22dec0e68b61109a195c07088f90ff6066c349882319be06ac2eb8603132e12ec07d8e6f00251fee0e68b61128a36dc8d3850f0ff62f845e047fb909a0e943b38d4505b22dec0e6865701c22d8447c88291a8607bc6418ff90ff6004c64a86790d32208c4cb8d5d88124b247cf4c9583de351441486e10c9e4ba24a2c7671a8a0b645bd81cd109a195c070903116c20ba44a288f9043219e4344899717c22f046a18013190603ec2de8591015a0b9a5f0c5cf0b1525165b082190d12265c33c88f9074a13b46a289450f5a20842048b6b0b8619c48b1494584321a244cb88f90d560ba403f84411b6e35143e6894515121e14561887b11b207748018c951782011c5f04c959a8a1d9c6a180131c5603ea426c1cd16c20b646db88f3192a40c407088f90d5632cc6ae807f063210642298c55104240dc17d87ad04e22514023884c9abb469c6598db71aba4c042874db78f061dd45444d5d996615748d38ca588a2143a64acb7b22a507360e68c95194a042c1c5824d20621c7c25d8b7b05b2042c1c5822d070a0e346a287671aba17d45e04d5d808e09c480784fa994b329464a81cd09ca12ec16c8d451a2e004c1c5838305d2038c7aa8103071a1cc45e093372062011c86b84fb024a39442ab8b1f1ab9329664a81cd09ca12ec16c8d45194a345c009838b07060ba40718f5502060e343988bc1266e40c402390d709f62d0441181250aae44ac6aec1790a1d32960e684e3192a042c1c5824d206210e405a84e505b2208c33c8ca5262e05844cb80cd0cfa033c7b78be2994b3254085838b049a40c41c2838d1682066c59088f321963154408855d1ab932560e684e51a8a102487988f31b6e004c21a8ca50e6240c40708c950632432c408844c994b073487984e51b6e004c0de81c5021610242718b7b05b213b46a28f5d049a094c81880b5019a033c7b7882f19493dbe0cd85f306c61aac7688bc1266e435c07b886d1fba2d0441188eb0d293d765bd87249b6f0734879840916f60ba412a84330e4a32566a2873101c223cc62a90cb168220442ae92d30a1d16961bf872c839b2dec2d28be3039a185473787278d3a1a7c00941cd9a8a2dec361903105b216945f180e118223dbc5e081cd11e6011c071810b021204943968e6f045a004c1388f85089614ec7a189968b4b35145bd85a50d871cc412687268b4b0b640e688f316f640c407086c30c2a39bc33c8d33196e08642d28823132e106c3298df70a1d1b0e07181031b6e2f020e6cb7b05b2351436180e30216040c5e086570e5a39bc81880e1045a0df41bf8013008e15d41388123024a0c5c0e4817908fa11d441483e517c6205c0e6855d0d5e301e10c850e8d8735143b386150c221b0c5f18b21081243d43508b25132d1b0e34f869d0d86478c0094b7b9a8a24545bd8b610216301c5f1869f0c2a351448a8b7b16c2042c8424c079a8a24545bd8b6102161e5c67189971f762c725bdcd450be624540cd87bb0f2e0b64385907f0ede1e144c489c5180e2084497881f17c610244cb86790d2242d4517841f10b62244873841f0812066c1b18d450f9a40c40708b7b08820cac6fd8bc1186f011c12042d99a8a098c16c83798f7623b216cc26306f2) (ReplayFast.packedGroup 6 0x1ff22a4c77719ce40447938b0e89d7021464c83291c4a2dfc6db850f1b4a1ea4544449182de01ec06a858b0b9e3f745b089970c2e41ca16cc08501c2326419487571c4a40c40568bc11a8a20a4355844116fe36dc3b384ed008e1cec16c8317067e0ce46b9827103fa08dc11a84910ffa1e5c40f882100ba1c4c0d7850f00ae13ac43084f706a2177a248c2d10b3e170c2de8de100f6004c37f816f03364b0a16cc08519320ca46a288290ece201c3ff87cb0b861e5c1898c4316d20e945b541cd9a8a20a43b38341039a079c0f682d9093e1244131449f8b8a416a248c4091a8a0d04056876709da014c410879722e2170c2de846780f6272c71e42d99a8a0b6422cc5c311f50ca60428f7085b335141a08829010a1d9c8b888070f2e01bc39a899704c624bc5b0849f0db6193c40b83e504f70ec423b41cd9a8a20a458c84091a8a20a40428b7f0ece208c410879722be3f8c3b7806f1312271454889970d1e1a0c1f288e6815b02b433c81cd132e069e2e886591b6e207c41182191e1218d40d385810922143a0e6c6791a8a20a4042876700de1a6c34c801306722e6c3ff40ad83de044c6a28829010a1d9c96f80ad00de073403c833f0f961ffc7278797062623e47ef8ab716d1073608980ad010a2dfc6a291bd0dc21b7c2e1861900f62d849af916702de173c8d38cdf1b4902b6131808519322dfc4cb8f430cb217447ee880f0bd205fc05d84ab01ae2a244de88652679021699b80ad11e607345b483930d82315404240fb8652114a042c0ad039a1b046db8b41010a01f403f850e810b02b40e686c111e62da41c9902b1b6e35143e680ad11e603ec5bf8ac311b2400c43d884b16ea21c40e68b69107619e43608b4110422f8c1c9827b011202147c382fb05e220341a4834d06961b1422684531062053c071881103b6046c0768b610d2a2d1431d8263090a13f213dc1cd16d202b4479883b0cf21b045a080fb17c60e4c3858b7f1b6e35143e6850f19663ea40d68fb716c2114c362834d069609ec764826284f700e44258ac3111a20c446c823f2006099c27d848309f904e681d869481f702b447981cd16d20e4c6db813901f61b045a78d0d107631544108b4116c219e428782e905f6004c36284e517a504e60e68b69015a23cc355839305b103ee0e68b69015a03ec5b0827b1782040404e88f3027220ec4cb8679163a138c98b427b839a2da4056819b11e60e4c6db81d70d822d3462a845310420bc428740fb969e23ca056c0ad17c609ec3cb80fb039a2da409c8997156e208447c84090b2102b613d80fb015a07345b481e71a8a20a43cb819b1b6e1d9c55b881f104223e433c842305ce1b84403864f067e205c8de89971fba1a340bf850e85cf079c41487eb0b86252a13dc0fb033602b40e68b690e1635143e6876704f62f8c4148fe30ffa1ffc81880e10b8a3d442e1833f0ede01ec4c489c50a924284204841d11f2429c569427b8cc609ec4cb86ab01f60b9c40b82d907ca0d5e2168d1e85cf03ec04e80ad039a2da46a2876701c20e641a08bc11002032c6f285c70ad239da13dc1cd16d204e633e8653196e37dc22e40fb815a07346db8d450ece24546418be301f6265c329813911f209ec009857505ce2d84615826307f216ec5a390931002404c233831a85cf09ec0098d45015a2e2a13dcd45122a1d9c0568c8317c603ec4cb83391002167c4d14139839a2da43b38d45015a320c5f180fb04f6265a07dc7671a8a02b464181cd01f623e409c8b6105ce351448a872309ca391216cc1cd16d223e41a4841d17c61c2c16c42e7839a2da447c8349083a2f8c38580e105b33e1c1ab429b900216ec009413996d2116462e40fb8ece35140568c83122a03ec215801317162d8469082630b7647ac5a340fb8ece35140568c83122a07341fc8ab907b6057c07d8b610272027c6908263212616ec5ff831a8273004c353833905464a24400856900f503ee48a90ed02ce2e2c5db40ad839a2da43858d450f9a1d9c398872f2062038416c813905ce02b42a4829b0cf218e44e28a890cfe24540098ab10aea213407d87fb17c6116480f8b6109ca180a33fc639138a0a6c33c81cd16d23514397873120620384173854902721c2c3e6819b0ff6107493e88f88c7307345b48d450e5e1cc481880e105ce152409c8db70ede18e40cd867f0a1e1eac2c8921a8cff164447c841d06920fbc77d4639853619e40e68b691a8a1cbc398903101c20b6417385490ece02b409c8db7122a004c5588575109a03ec2878be322923aec27288f90c070fe41ee831b2212059a14dc1cd16d2351439787312062038416c82e70a921d9c05681391b6e207c4118c5d084a23e414d87770ede1eac961816f07f22ae41ed816509e6004c5588167248e01ec2db853120e232dc5f1429b839a2da46a287312062038439782d91046109440f85490e161f344c489c50c06004c2ba829a8c070b9c0e68b6918ba23e409c859182ca2ae2173c59105b20b9c009819b132e351439782631b6e086440f84910a1e2c7c2c287ab19122a22248c0570cbe205c0ba86390c6e12442c087430a56262470d459185b20b9c009819b132e04e46a28731206203843978263039a2da46db867d0d1a2f8c41481e70a92143c32f881707ca05ec0bf847907662eac5e045499f0e108c1a4882111f2)) (q (ReplayFast.packedGroup 6 0x3b648b84be1876642425e9c2ab07c12f062a0870f239a46f25d6c61724092e6e2de84a296ff04f40a0861d00a92dee01f801296d34c6c8884b618d0226c2243c4871bf92d6e19c882903de424423e82e521f92c7603c80750ce92bb656185510ab62b4e7d885ee958b267c60b8daa956308ac1b04aaf8022004a4e2c22f06e501be30d85150a3a137403740e7859e43ac42580711186039c9088600801b00340f18165085a269e68c81c68afb13342be85830c69268e3768f68931320f44278877107212147d84973a4ba494c1c2477582f605fc09345498eea15224a2c7b90ebe0a9489b48f989de1de4896881282ab041c0aa45df8bbe1d7a479c30308e9229e0eb839b024922360f3894a90e31d7c3b185950a8521361ed8bad1ade0c3c39247fb87b610d421980128fd7027c04d86a881d703ac0738aae8f97292c6108a608f53036c06647a196b61f8c880474794ea1e6c5394715a5ce2adc8f94707820636ac7e482b32522493c87c85930ec91b0687a925d00251a0e3da875e8cff0374066465f8f36331231cc733177118ae20c8dd88c07093c42b8fbd1e21177e98c90451001176e3be87028bb32c6c30a4591845a34e2287c68918ad13c65508d4f153913ae5c88d668987196450844a186264712239c1e700250d9e32c8b30865302bc99b42638cb21d1a057c23511e60d9c1318329010a32646a280af00de1cd43ab89972062093c7ac84ea815f0d9c1318d4509862f8c2e2823511e60ca40428c990ece02bc81880e109421d5c275841b1f5220842298797201902be2618be3046a23cc057839f08e62f02261c329046a23cc80e8db70da23704981850e894308d422888f2815f097c194823511e640740428c991b6e35143e68e250eae130c20d84a10a1e2f04030805707e6074405744c3865208d4479901d16fe36dc6a287cd01a631548158ac30a1e227407dcfa901f512861da823511e6021464c83290eae40741b382631b6e3514360841b08ba143c9818be288e70d9c131823511e635141c6839316d2117602793770b8a1874696851d092a036c958814288b31a7c6be436788ba11640429337046a23cc194847308363ea441090111046457c3478687132e2f8c1b38bc118c23d3c22784ab092320442f44367810a4cdc11a88f308e6106c410915f0f0a0ca4808839f18aa0d9a239c329046a23cc80e8085193216d46db8ca488bb11642768085046a23cc1948c9916fe36dc5b084c51dba203c71988a71fae248c8b38b0f1966318c6848aad017e228c41a852d0942124a22cc08519320ca411a88f3092238945bf8db70b6a11cc80e8459102e0b4c1f9850f00fa106c2a4882306ce19e49828bc11da22f8a22cc81108b21aac9564459a66e0ca40428c99046a23cc24885b508ba265c408901d08e638942f98be318c22f041cf8459238e218424fc41b25a512460429337046a23cc1948c9916fe35143e68b61098a17642ed88a71c4a017438b82fb22be16d465987851d66341c83c885b254e0fcc422881700920e7c3834473846a23cc99b808516d20e4c4068329193236dc36085b517ae3edc7c38c5520564b3a22ec23511e636dc32f862b0432208c20d850e88b308d44798811010a471c64c83291c4a2dfc6a287cd0b6a207c3d3915f10461e1420d83670e0e07440c08baa86cf0ca40429337193208d4479839f0b6a38945bf8db71a8a1f344e28a89158641e4047889d0836072c41187a108a508d699b845906ce161c1948235015a2f8c13180851b6e457c04786870a1e19a440b817f18f50d9e22c808519320ca411a80ad17c6098c71284411b6e1c5438984c306ce023c34388210ede1e1428789c51d76321427b888720ba2baa22cc329046a098c0428c990b6a0ca411a80ad17c6098c65b8367010a32647128b7f1b4a11645e08329046a02b45f182631046343420481ab16d232e41d68dab16c111660428c99065208d40568be304c638945bf8d450ece11643b78491093e207c65b88230f2e369422e8409203e3ea40f88b690d7235442cf806f08da1ff440083db067e0ce42398973056d127e1948235015a2f8c1318459011e1dbc24889c5010a3264712844116fe35143b3867d0d0e265c6d2806f0cd2074c75d88170d7605fc2cf849f0f2e20041a0903101c22eaa24fce250e26208427884f70732049a248c329010a32642da4459846a02b45f1826306cf2a243bb89bd0652021464c8b7f1b6e16d48af8bd5161e339c8088ce305f212fc7938c851d76269a11ac4ed015a2f8c2208329010a32645bf8db71c4a1b4411a8a89137a1ddc6738bd520222c3c34382f91e4e20fc75d88cb09ee123416cc367101d08d60568be306521b442768b7f1b6e35143e6876f0f0a27140d38fa920f219a40bd8816834f023c36881a70d0e41e442b866911ae34aa0d3ccb71daa1ae2056c7671a8a021441482350b8a02b433c81a6846b351413182d9068202b433c82631046102440f879705b235143b3845922e107364148341093d02b66a2882908820ca40428c990ece07348188e250eae0b6413185c5015a0cfc78388070f2e01bc40f88210e2a310c4cb85df046a13ac02b865f1d7213da056cd45039a0b6413185c5010a32641948757206202b45e088290ece124427585df034f207c0d385908bbf1d9c0d7868f104216464cb879700de) (ReplayFast.packedGroup 6 0x269a13cc82903da20144a580a68153323c40a40a78b7a004a052c9bd15ae02944dc80a9138208c44ce8af504f1029605289c918c208c44ce80a913821ccc39240a58462267405489c10e22029405388870f2e23b44d488a91332207c2fd81250cf226c40718b4491db03dc5bb89a0910f08c44ce80a9138203dc4d090bf219e26a44d88417110d02a60548185935202ae07b89a10e22347a054c0a90156061447689d091530d0445448ed846226741a08735010201fc03e805b00ae01641d892c30516085c5748767039a38c2069c71101a522a61db8db8910f08c44ce87110152029c2fd84531332032c4d44185830a2722356c09500f517ee07b89a10e2202940538d2081ef08c44ce808100fe01f402d805700b203dc2fd89a90196318a2fdc231133a0e9c07b85fb13721c4405480a701561ae422984090bea2d8207bc9bd15ae13b407b4483874e09d612690e70e6637a207bc2751372266438880a5014e049c09280d101ee09e64d8821f8d02365a07bc07d00fe0164040805700b608c44ce80e321c2332c1b18955122217cc07b8b1310d621bc11688871c2e22a45af84cd0012120c10f870484eb020403f807d00b6015c02c827925861ab44d6861704ea042c8308b188d5b029405584ab09f909e64de89bf13321c4405280a7258e09d64cc8231133a0e9c38880a5010201fc03e805b014e015c02c90e119961b9c09380cf11da0d8410b8b1313a2449c116827504f227242e286ac91db1c44118899d074e0f9462189c911da33124dfc9990e2208c44ce80a5014e26fc96390e096331c44118899d0026436420490f501a626a2388c71113a226e433187111cc626e2388c231133a1c444d08399072626644d481ef16320d04414819d17c22d9e20490bb0b862d6458d86e096b315c462f882096332724442c08100fe01f402d805700b2274469592c28e230e3405480ab0e2226641cf89a9110a23b43ed89c891db2214118899d13a223b447ac829068220842048b1908ee079c1f28ed9046a2052476c829046226744e88341110a20842048b6b08ee170c1f28b6710052216118899d110a27243cb90bf192922163cb8231133a0294055879d138209343968b5909761ccc7324711871a17ee64a8231133a020403f807d00b6015c02c85fb0e6a1ccc6a245fb80b2016c03e807f0102015c118899d2586117462189c8846317ec4d880a7015608c44dc86810d7108c64e682310742266447685fb073a26a44e889bf0c3a07bc44289c91d1a193c414838d0e2210248bf488580fa01fc02c808100ae016c47688f519951c4603e807f00b2020402b805b11da332c3888b0b13911c462fd89cd04620e844cc839d135223b441489bf104619e496f45fb939a08c41d08999073a26a41cb89a100fa01fc02c808100ae016c4768ccb0bea14bc20489d11046208433c879d1c62272430c8b9a846301f403f80590102015c02d88ed199602a405280a704e208b411b89a1046226642fd89a908a610246b345fb8462266403e807f00b2020402b805b11da332c05480a504e208dc4d0822d014e049407183a5070d08c603e807f00b2020402b805b11da332c05480a504e208dc4d0822d0462267c4d842319aa223b411888230cf2029c0548453135217cc3408885137108c603e807f00b2020402b805b11da332c05480a504e208c43888237134208b440e899f1d0a26c2118c07d00fe0164040805700b623b466580a9014a09c411b89a1045a208411885fb1331221641492df137d17ee20491d4846301f403f80590102015c02d88ed199627346be922d103e02a405282710462380c4aa80a7122234b409280b70bf620c438988850dce08826bec07d00fe0164040805700b623b46658821081202a40528271046e268411689b1133e266403e807f00b2020402b805b11da332c05480a504e208dc4d0822d014e359e1bd81249aa301f403f80590102015c02d88ed1a8b332c4e488f58f3a3b9a476c9d100b2016c03e807f0102015c96188f5042e23b481292ce91eb23d44e64d2d814a029c1d0812691eb016402d807d00fe020402b92c311da274419488f5019e4b3c05480a51a562724419864f1fba3f4c58389b5137226b49a98bad0b8a26c469687251aca08b425d82711d0a0e741d08679135246944cc4d2d8f2e245434d90289a3f105c0694cc5a38e26a247ac9d1198a26641d080590102016c03f805700fa23b496780a5014e049c9618329194a1ba447a4cc5998a26a41ce91c701a60f941b083a91a3d331602c808100b601fc02b807d11da4b3c1d9836113a20f945f792c2994b0ca440948ed80b2016c03e807f0102015c96189d1198a329412f89cd1c6202a405280ab1a5627243da8f151ba620a44a9822d09764d8485d807b04e213ec61e81ed071a4abc4d688ed21ea11e2695c0a901563bfa690c0ed0249329665289bc9a3f105c4d04ca593a202a40558ca5135227341ce8cc5015202941388d1b845a3c52662c05900b601f403f808100ae4b0c05480ab13a232543978ca59dfe272264ac05900b601f403f808100ae318e9618ad795ae26b2630c7971dcd315e08590f0988702a40558eff13a130ae39690f1070d0c9e7be8326982f3b9c3eb82c91f49301e40a8ae90bc20fbc1f689a321d52ffe750823116be16142664be39fca1ada36bc1e70dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a94213835710423b6c0098797143210ac57b8c3087af193c0c243c18b7e19c436e431b850a00341cb82c9046220a43448a0f1d9247ca142c00d072e08c44148a1b143e044c276828106360a14508431b801a0e5c11888290617187490291f2850b0a1450d42c9801a0e5c11888291436287c08984ed0cf20a0434b8a11050b3d4c50a428180ae00d450792e31892469c10c8cdf01f108c600683970c3a287c1d981ef046219e41408a1b1d1a3f04141cb3908f10a0601a8057001a1f3411883970766187450f81ef1242032c14090bb07f216fc95286e50ce22d2c508428182d64344782847907b2071478d858d0d322c743724231801a0e5c30e8a1f03de1b7c96f864f0313286c0c2cc51142905ae23f82e11e09048e30e81ef10523a342518479007646c40e286a8810707bc1d986df03123fa434e85bf002642ec900403b8b8a128c5ad8726801b032c503800d0076032c4fe89f10226020c0918c511026280c0578dd51eee41dc7d389f2824700d402b811313fa020c4f8891d09da193c336866b0cc627ec0f7861d175a3a344fb907714064d3c40a91a719be3abc41f8aad11ba2cbc561403b819627f408989ff0dce020c2778757140600ec01a805713fa13bc501891d102e204c1698767015e37ac7bb819b13e60fbc83c408380ae2474091400d80ae032c4fe808313e224741d9800d06c22ac4503821709e60b6c16e816b13fe1b9c27787031fde1c1450180af094a2f843ab875f13f61e5c6868d6082d7032c4f8808307660034503836102d60b6c279821713fa4094500875f1a5e1e5c3e08ab700260a04952416b80ae032c4fe891d0226048e4fc925718a2098a006c0cb0106033c06f80db140e00347ee89f8801b015c01a80cb140e27f44f8891d001a048c501934f09de27fc26b8bad0bc23abc4fb85ed234e337c24e885b12de44cc50041238c3a2f842e284a3067248aa006ca0713fa27ec3318c511406204c05787671582251438780130966003414240838196281c1f289fd102a205c9a7803b8c9e198c4fd803983de38b201bcb170b4900d64c88185130a020c4b082c912ba00d44b6839f046225f49af803712ca09341d390e121ce2604085803b12e2137476490cf18561a7448a930c806f264401a896d007200dc0b5403593022644164895d010625840c28985007200d401b935f007625c426e852312ca0e648248375024604944b48409019e07241fc83b106c20a0c23a42c9830a2614041896126be09e41e08970807700d401d8e288273350c043c91521a5020e9af8991030a2614041839707420e744b2895d12da040c847852f133e17d44bc809f09ca094c2048907164a25f2041c0570636259401a803904de085c13882c9030a261404180371212021c4b683a5132a04e44bc908f12ba048c09280d5019e0d841f290bb102e152c331883d1d9d04e62e886591e860f9457f8360810f021c4b48035007206144c2803b185e10444c688210f2e389c1858970810f015c18d8965006a00e4137821704e20b242f98185130a021c0418037121214dc2fa895d0246049406a899507ae25b445384470896208c40a88171e86157409c43d787f20f5a29bc185130a00e401a8409085210cc21a896d002630bc272898d122a16942ec43d7874a36648528ffb08520d841c282531f8e042218dc035007209bc12f803706c641241b98375101a102420b83c112e206144c2896912da13744c083f912120f6c4ca8ced00b60c6c39687290f2e1cbc4c68c510ef219b460b8814878300d401d830b89f212ac4c042798e66097626e861b1cf508c601a80371b69087e1d78b9083131a7c8c44185807200ec5af898082d7105c3624119890a22f445184af0ede14aa07bc0570d1a1a3c6e18f4305a61964556811907e603da08cc05710e6174457640f780ae0b4c2e885e90bd6156c0bf8ac31f4a03dc347868d155903de31b80d38782208a062c057184e03bc8d3882304320da476f40ab9be610ec189830a814b28d47a18a26812b0acc155816102ae14dc03d40818cb21f2a03fcba3142901f63bc8a7a80b719ac6c6402380ae008c74e804c80b3194464e4057939a0294118899d045a1c4402c805b00fa01fc0408057012a4b3c5ea89c1048e092c44289c9015626a41a080c501ee2684069840906ea208c071867907f204644d8821f01da26e45f08998823309fc30a40d393a20294118899d045a016402d807d00fe020402b92c3012a4b3c5ea89c1048e092c05589a9110a272406280af1066034c3cb87bb122a207c56f816b0cf2147c31681191369034e02c805b00fa01fc0408057258620cc3278bef07ca08c44ce8731014a091c12583411b8626d406989b9043e26c48768d3315a1034e414847b100a079c05340c5814a08b407b89a10e2209e204ac711014a08b407b89a104f203144d4805900b601f403f808100ae4b0c052822d012a332c649879701ee0f5c44289c904622674069916f161a0ff41f0818919f1034e02c805b00fa01fc04080572586029411680951996324c3cb80f715ee39d412e40c58e220294116809501ee0f5c4d08ca1238e034c06289a4812b22144e48185014a08b407b89a10e22025413cc9bb13490256118899d0e620d044bf8dd30f6a0294123824b262a429c03d82791372087c4d890ed21ca025421681e1020e) (q (ReplayFast.packedGroup 6 0x33c1ab836109e60f6c204842b1046109e41080130cf21e5c77790b68617193c25982b9101a0d242f5811f019e0d8455884f31eee48348f042b9806a015c7db8f870572297c5428939234e4b7440b881325de44e215cc057006a3e1c7db8df710ae216c55688bb10da0ae449889f714d6206418585d51c2603d44e2430b8bd23dfc243855b095d0ae602b80351f0e3edc6fb885711763fb460a85cf1666306c34084891f32031425742719196133a091c04501a6048c3e68113088200d48fe8d8505da208c10c842504e229e45358a851e122bec11885cb02e6335a138c057041229b449c8262841300d410c8cb70d8d048e02280d30412100c1d991fd02460b741b080cf05da17aa104c04501a6032c104812307f20d14215830107b5048e6c283b3024508266c2803500ae3174411881f0432271c5188a27144a10943d1879b107e16a446a8abc824720ac62e8823081211dc1f283f901490116069800d019607bc30e8045084e01e42df8123105209c48d286790fd60d141d9820907f20a0659c847484e3048c41484270a96011430e81ef0d56034c00680cb0766193c10483bb088213b4138830b14d509c64098057006a205c0c2893114ba299c84c8eaf02ea03dc7844123884e01e4022861d03de034c00680cb0766048c78283f90411048e1d98045084e16fc138812305023fa42b185710c3a07bc89486e300f2111c236851326da3be4354814105721ed46af801d21010ae61ac82b9213a135c390821501b5111e13883b3084e16fc7f481ef0c3a1b8c33c85630ae2193c069800d0e5e128c22380cf0282038c645811e89471d7476c87e9038a11f2138c3b30502109c2df81ef0c3a1b8c33c8fe90ac615c432780cb07f211e421680130b362d1c13880cf0eba111e6098d4914c5109e30e90bb008a07bc35580d301960ecc27684270b8a3a34091867501be09c2213c3b3061629745338a6b1ea62982185c03500ae47f465a8b33234e0c2c4fc8a7914ea29bc96e92ef1d5e1de442b88d7109616b475a430b806a2ccc65a86891f3e03140718a8f23f60502104c975034e038c0a080cf1666469c1048a271fba28d2104c03500ae32d41a48c5d1f0e1a246148857185a29d20d3cc8b1f3e289a022c61d03de0c2c1e092e10d56034c00680cb09da01140d380ad996a18347db404583de0c2c30e804509da032c00680d30d560f0497090bb0412004c2dc86dd0c9e0ecc13880cf015a0f5e6098a6a84e30d840a084f3225e0f82056d1bd0c9e004c4098767015a14fc69e8bc102ce1932104d0bb03360d5c0d3c03500ae082451a8a25124a27cc5188eaf234e4b7441f8aad11ba16b497781a68413015c01a862907660d246458f87083a26ec1048ab6808b18740f7830b01a600341d9809b200e01140f7861d07824b8435580cb09da015c01a83b321760b24174862904e20f5c1a48c8b1376107455b8fb70413038c5a08fc502822144046855301be21dc44c880f00f6082415f8749034b0f241e8817503490f5e02b803505d2110451a8a2513e628c465a91a725ba20fc46e85ad0636208476d8797145e0f5c23a91730ece204c40a87dd03060c8478943d7862e0c043c8431b881220746e5847484e33174138882286170ecc34c869b002618740f79007008a19e4069800d01963174411827107f2047a138c409059211d451289f3062e309c1b68270859310ac1ed830108e90a0630e81ef0b8a2d6c746418580ae2ccc96e831a81a7015c01a800d01960ecc22089f1143e061414080d3061619e434b881f1046086450792e305922fb466f84f68617015c0698185143e0ecc0068281102e204c06589f1124211049708a1b06161dfc50782c906373e5484c42c980ae00d440b83ef10260b4c1f28921141e4b8c60991a725ba337c0678d9f15860d844108aad042e37fa069ca110592015c50f8281102e174449084410cf218d431b80d30c7d0b260c2861d143e0ecc140881707ca07bc06582c9163a0c6c25181888637171436a8f0485930a040c2861d03de287c74681888503287c26181850c3a07bc3278e8d143e032c4f8866d0cd60c2c01a80570c3a07bc7468a1b1242044c2768a0f05021a443498679234a167c6d08aad034f3adc5614185943e032c4f8844119ea061450981131032205c6fb8a150f06069c50792390aed08c62e886510bd50036220800d072e08c450982c90c36283c91c8577143d0b2600683970462032c1d982c906360f5c5088185072e284c50f8cf5084e20620d3c057006a0b4c3e6892109da28546ba8dd5142e4be40d38fa91c41109e3b38d75084e0d7c27981410ebe038c76c8e0d0202283a213cff306c24abc06789450bd63c6c97186a31f25061650d8185143d0f5e00683970462284c1eb8a1b084e287a1ebc7cd00ae00341cb89210226098c50f431b801a0e5c50f81e3039200341cb82311426044c90e86b724720c6c1eb8a1a884f13fc50a43d7801a0e5c1188185a43a061218dc03500ae1adc35d85790b3e248427687cd04c628449a986871032205c0d882d30b5e235c46c885715860ba40bf8f1b0be213645ef42c9801a0e5c50f823107ca0a1667a8816846300d402b82c9001a0e5c11888291436187450f81ef1242032c2208285063628441e090bb0616283c348869307ae46942cf85b91b42214442b88b5185a) (ReplayFast.packedGroup 6 0x34c0228019006642ec2f980cb0766044c90c8679234a2c7425181fb017a047a019c019008a07bc30d85bf00662e5c36e4033801a034c02280190b7e186c2f980cb022615b439c8426803300641fc804500de186c069800d01960ecc1ae82c90252047c1a483e50066137430581310d4900ce1768353102e29e40198a8e8253186c08988c1025204c608f907b1cd504a62f986a50616182a00cc06f008a186c2f980d3001a032c1d9811304b600641b081290976137426c81310256183c3528d19018104c603b81310c1e05140f186a4826312ec2f9811302022bf40098f2f018104a61d9801906c2096c03c80450c36032c141860b0c2219e409581291c2208d44158f04825312c488d85148033096c03c80cb0456011403785f301a6003406583b302260074108820f00320a0416b81290976136406086a5085a3dca094c6790c361844094812b0262384216bc61b09ba184493781010d490a0612d807700de011430d85f301a6003406583b302260a04164c1e30202050200cc21104b601dc03780450c3617cc069800d0196044c3058f93156a12ec00c83e101810a060fd8280854f46a43cc428180320f8435285930b3649bc3b282c884b701bc022861b04b60a0415382d703c61a942238d8085af0a04022861b0c220a9c140804500de096c30d80cb076604043528d810b1a04ac289836101460ecc1b0806f00ea0b7416b8afd08ea0f848d842a785020b540224281808a01bc30d80d3001a032c1d984bb09ba135426c8281054e07a403d860f025214d41138360854f17cc1d981130182183c0808013085611e423a833910550a061d986a50c12078c0e2814108f211d406f8b531055028e051822a84b70a040f4807b03c601bc022861b01960ecc12d882b054e19e4352882309b2102414182dd08ed0a9e16a84dd0e71096e0f1806f008a17cc069800d01960ecc089872f067e096c23b82a70d4a004c16a842b06150a9e30d84d905aa0a0c171928284b70cfc397800d008a01bc0f1861b01a6032c1d981130fda11a43f2825b05aa19e4352859305060b5c3b08c5d07b63f32141c36906c1096e3f2872f0be612ec26c80c100260a9c151825b06290a06022861b07660a0426a84d90a1205240a281470202037c009807b0662089c23a847f07b21fb44154281808a186c30583b30cf204c60988235967211e43fc8474826320ac141406f876601bc09890bb008a186c15c835708da004c3058679046a0ce414044a380f6122606f8ab088db186c350860a86af04043518612859302f47e642b9808a17cc069800d0196044c25d84dd01820d5c15c413180de011430d85f301a6003406583b3022601e4098882b046a3c141fc860b09761374060414981b614d40a0413180f2011430d83b326a6170409883f906ae0b2415c8d330a2615b493a4131808a23042e09353008a186c2f980d3001a032c1d98113026205040a484278a260c2e25d80c0829301dc79585610ada192a098c5c126a6186c2f98113018212ec28d812b0c21030602b803501820d2455b8c5d083a02f47db8587000a364a060ca2d145623f44f940bd80ae00d41a48ab718ba10746458f871f6e161c6c9808d018202f444c880f197e0f44162874880df011430d80d302924d4c185842700de04a4307907b023d01be0f1804509b2004c19c84d526a60c2c0f4861b01a60ecc03790bb00f60d843f08227023e14d40a185051ec62002037c04526a60c2c0f4861b01a6170423686790c1e04c403785610ada466a236cc5d023d109e9a9830b0c36109c2e0851b088f04c4308442783d2186c1d990bb0cee01ec2138361044e18440988f2b0a6a35dc28c44278c360da609486108617078c15c830b1a660b52185c3f901960ecc2158f2f07b60a8c15882ad248a2ac40b3813522390ae61fc84d509b2004c2158f2f07b60ab40b3414983c601141d9882b046a0b5426c82b90292004a16ac61b0c150ae602281e301a60724089844109ba136400982e900ae00d490c914d25ce1c543438349083a377440c81b1165a3aec1638e42846b011469986791056034c1d9814918ba2e220a4c3f91aad048e18082d4808b048c02280d3001a032c1d9811309da052411a925b12260ae47fb8057006a3e1c65a8fed234e173c59986f70dde20fc42d88cb08da20e215cc91324b6203457d830b05722a12185c80d0d022cec1b485fe8573015c01a834d0696203465a8113166619b415c842306d2215c556860110c6035c0fa42b980ae00d41a6880d022620843d68fbd10c6035c25185ec846b0ae440683490bd6033c1858361023e13cc1ed84091046457411a881286170f941fc881714690526276830b07ca42ec1fc85390292205c15c834914690526327923d0692107462e83cb0cf20524323430b89da0c2c223925b234e32d459985cf084e17b42ac8489069248f41ab84a305d2086400986791a61128e02b8035069a0d2c42d8aad1a8e07d425293068913015c01a91a7196a2ccc2e78f871fda121c42b883f155a22ec46584af1c2e1b9c236c0ef1e01109e02b803524b6469c65a85cf019e06041b084f3084e3e1c7f68857107e216c43188cb1122035c0038e4901de452430083731d8225ec2674427806a015c0c0834d0692035c91e886306ae0f6c42b84090856109c10c4447857220341a485eb023e))) (q (q (ReplayFast.packedGroup 6 0x113c2298823035a204452e8a1104ce2784895812104d2179c3848a6e84cf18641d48242841b29dc1ce841b206e24d42288a5d104606b47d4844f07d6117416a88670506225433c84531042022440985ff14221334404880d09863b444f0912b04d2099c10687450541133649a82d510ce019c47b82a7118a0b243cb87cd0bd613347bf8741101d133652e8a77101602ec42a80d70012081c10090d5149a133438b8e2714e117fe1ce8453213e0dd41b884c304ce0d342f5812501ad117633588130f0629ba032ca77073a11443558a5d126a019434a871111de23ac18c901d0832220c4638a71206e208422980670f2e076c3358e27102629342ab8e6880cb114449a881f04320c2c22e806501e620dc537445d926a232453743bd8e6a117201dca3b03de0ecc53c89f914ee00ec508800d149a015425587e7034e18640a380cf0be217b433688090ba617540388aea834f29dc52684ab13f20e5c0f783b3126a29748fe911f196a17b432780c5019e19e45bf8d3701c616f42e181a721762dac49d8c44807728ec0f783631ff200ec5268055095630fc88f8a5d23fa193c2f680cf16fe038c07f85ff002619e42de8d36807728ec0f7803b174a18747468a5d23fa19e432791a719be3dfc4118219102e0ef427b4975997a29e2446d1710b7a170c446801292e31e8c18d496f89563a8a4b6c049108a0c523e4c4990f9125a6816830a8f93137c3e4496781a201c24b2c315112208f209fc1e5208e04fa453c395159514864298282824f075c1cd88a721ba049a14bc299052e14824b0c6790c8e36124aec1091f9125562798764929724242954945919a0a0a48dc3b5222d24463df87649213228c18d437d86fa033247ec30b1dd923e66d689fc8007000c3ce9035103d000e60c88f9161606bc17188d506361e746ac92f1102a204c0c182c50a9e18b415380030a5123e63ce8f7d24850f8e1f1801291e73e7479743e3886a0f8a476cb2315352386037880e9193334c2288282917b0aa403d4887868a0c521b9c23701da0e544438373084a108c1a5834d0a12180231fc6370c6a317431f48bb86620a0a45bc4ab15d61c0416887f8916b0c2c14148a993fe13bc4fe488781da0e541ba4035806a351a062c0350189015e02b8c06910b015c70340e7806a015c073487d80ae3642430c03500ae2622131c05704c503ae01a805701d5152602b854890bf00d402b8fc490b700d402b89ae8c0700d402b860290af00d402b91c08a43015c01a852090a7015c01a8f1c89ef00d402b84f690a3015c01a9078909f00d402b9286909700d402b88c888b7015c22d41f5806a07d241fc0571aa9151e02b8546907b00d47b0404380ae010a41cc03500ae326a41bc03500ae238241ac03500ae2afa0b8c057006a05c207cc03500ae03e2418c03500ae3d3231fc0570c7d1fe602b90ea8fd700d402b936287cf00d41f347e980ae30b23f2c05726ad1f2e01a8bfa8f33015c41b479180ae36fa209c03500ae104a3a4c0351f411ce602b803513551ca602b88b68e43015c7d2432b806a0caa38ac0351ecd1c4602b803510c11c3e01a805712cd1b5602b803526091b2602b8035254d1b1e02b803521411afe02b80351ded1aa601a8f5e8d4b00d402b8fbc8bf700d402b8dda8bbb015c01a8b4a8bb3015c84c45cb80ae425a2dfc03500ae3e0a1fbc05707ed16be02b803519c916a601a80571b0d168e01a85dc8aa700d47484071806a015c0384537806a246a28ac057006a3cc2289c0571909142602b8d108a07015c79344ff806a384a261c0351b8d12be02b8dc8894700d470b446d80ae00d46fc4469806a015c72f444780ae00d46cf4427806a015c72143d9806a335a1e0c0350b450da601a8e5886bb00d402b8d92801700d40054357806a20d21a2c03510710cc601a8830863700d402b8aac862b00d402b885a8617015c01a885685c700d402b883e85af00d402b8850811b00d402b808c85ab015c41e42c980ae214a033c05700cd0ae602b884e854f015c561428380ae212a140c0571a0d053601a80570299096e02b8ad4846b27fc4fe84ef140508ae95c8a3c8263015c01a8e330d12339c10c824f107e235474286e70d12196426492eb0a5618d2094cf251025043e01a901881a7409406940f781a60216042881281a72a3c060d34712061c12052c7f10629020e1c3810f070501be79a8a32808b1cd428940338e6643ba00cc81325761de490d400d808a006430d803301a6003403783e507f2481426e8b85014901be0228019006621f403786790d3a004c01980450766032c00c81ef09ba207c3cb872d1ada444c479406f89ba0b52019c045003207bc30d80330d2e0f0485d82b90a0500ce1d98045003200ec0f7861b019600cc1fc806f0c9e2c7439c9119054e33ec1a28475081210b441080130f2e47bc8ce406f803201141d9803b00660fe40f7861b010616fc03786dc8107006402283b3007600cc1fc83bb03de032c03791a50b3e020c06088211bba03dc58588f9150d03de01a8949140629d45498a8b25f203da060c31b103a217c545408387f20ecc8ca882324161024251934d07b501be33c869f0d3a4654411801305622f3201dc1ef0c3600ec7464033808a006430d85f301a600340658113006601bc97380c119fa322a037c61b0d7e1b240414033801a) (ReplayFast.packedGroup 6 0x20a401d44eb93c2179422083630892289c057838d04be13ac06583a314ba47f452688ad0956306c8c7806d15a117962248a27015e0e3453b893514760e741cf83eb13f2278437e8a5d23fa29bc47f8a75077a29342558c1b231e2fbc3358a73134624dc6c588b6889329bc057844907760e3453b89350bca27841cf8399147628441fc8429006229c437d8a7510522e6237dc6e725d61de46288b3d102a19b416787208bcb02bc2248a770bca28441c986fb147629340f783f9044629d43b7c779163237d22f2c113015e112412f86ab071a24d42758a5d23fa179451d88ff14ea0ef452684ab1836463c3358cd3079b0a9c1e645e5815e112406581ef07f200c4526822314e212ac53a87791e51112653b89f907420e741cb89e114762ad450840af871a29dc536844913f20e841ce839713c228ec50880af1b3236142bb8a5c815f29bc2248a7713f20e841cb8a11071a0bb453688490bca12ac52688130df212943c180af0f0a25d453a89e1126a289c75d82830e9207ec4d191fd1baa2b12224c44914dd1bee53b8393073228ec06589e0889329b417689350df63d0440987790f06205c1c683e507e611242f28067095623745f146fb94da28ec40c877914ea1e0c3c28a6d14ee3f4c53982ed071a24d440b83e50bca1be42558a4d019627841cc8a11126e29c40478757120a1fdc42c88508bcb17a42f880cf2356179237bc6e70eae2142366c7271da1160617c87188a5b0d04848409181220d2c1b7423f812208fa263d0c100190cc60bf8720844307f44b2418b926a0b4416a8867054e236414188cd0dfe265c37d876f14ea085c3fc84c304be17a424885ed101e193c3318f23019e02ec0508aff066229740898e6700a2293430b85c51baa29c40c584bb098e146c831822110523a348eb91d909263b64366449388d611c41b0422180ca28ea0c5c49316c6160429640a194ee29d440a82d1126a0b5443382a711b20a0c46687670d56173c110818b0ede1bec2f68997101e080405d87f906622bfc0508a710f6a399c526872f0b8a1ff441489bf1475088616882c91116221411082010dee3fb20c5c935102a0b4437f82c9110a222c110820103151bf653b838d073a0e4c4fc84eb1421124637f84908af3129437e8035101d080e53b89350ef22c642f08a4d116628440068a3b07e6080c2bc88128407016c16782c911161fe46a08203101d22ce3bc85e100b62c6452682cf07ca085c49a83a906c2033c2f685eb094a1bf4791866d101e187414182d50402090c459874911fe0fd258cc77914ee178410b893518e220542558b07177e0f9416785e9231e033c37686eb0ff201c41b0857901a228ec1d989e086e319b4331836323fa29dc52e805b0ef224d46fa9127102a29341b88399072627840068a3a86e31bb44058371163203c416587dd0fae343c47e4b1990161bac07887ea91ff297447f91fd00b624d46698283205a32cc589d1a7061523fe3368f9511fd0dc65f68cac81e303c41b881af184d2bfe2f6918f01ad2bf657d92dd11690ade98c82b695ef1d8c3af91350b2a36ba57ac7b510012bce4828df709ed0826482820895db0d0423b88e71fc606dc48a46b58dce2d7c491896486d332dc35a8813102e0da42ab85d895af17445784ad593aa4c2a568c659126a19ac1534415882a4d9c2274acb8ef229ba233c5bd0b8620a447d90bb11ce06dc0f684668a0f250c76c87fd1e0e141c03d85330b392ab630b8aac95871c3c14182a71042214c43d92b6919f08dc3624579873a198c1928af3119e2b442bc844d1cfe114c40882a71846314c43d88d90af616b47d48ac28af30e741928ad1119e2bcc3318acb1d1e369c61182a7102221ec22a81a103b62b5446c85370af20be455e85ac95ab0e741928ad11596207a568c3f324952b2e1ce88cf064a2bcc20d8aca919f1dfc4674acb85fa1e8c1858e1d05052b0e19281db15820bec55e4ac18f9e15ec40a8abf86160fc41414abd8742379a55ac1ef07520fe4214847910524022556c4dd0e5e303c48b81090c21274672085dd1dca28444e6c9e1144e0e64926841d06923ebc42f49c98726105c765883a938b023444f49c19eee30c24dfc39f1966469c60d830b0e1e204410c882110a611324dec3b71a6926e61d285c30b7a43d45b549b599322efa4d8c341251508be4dd822f01791fd623a87f508f126be8158fd915d126b61278f17061526ae1a288d089cf4bf427349a986463d6a4d3c7090d26087445a49a5816e0dc24d0c75f208a200a4cec1e501fe05124ccc0130b7a1a748e549958cb232920a5c14b0017035c005886682e700a401285ee829f02e40b9814e93230f9472a498d864635024c4c74911ad26160338c4e93030fbc22341f9831e07e24bec16107b925ee122832e92f30bb464e481b90362a82475c8eb03b51fde58f830b0fed23be21785a521ea1efc93148eb85ae21fa441c5ad00ce237241bc0b70fc9206e54282ed1a7631023a2c3091035083e107825885bf0b7c23c4741948a0e4c50d45ff949e4d0453e44cd89be333216ec3af25620e1a150c2c9113d0a46436831484cf136c2dd851a84c30a3c16e8290841b1e748dc406580ca022e53b839d0116106c6598fa9041a208c229844f102206b4133837506e20984405870314dd099e53b839d083632cc045820d1f52)) (q (ReplayFast.packedGroup 6 0x29341818a5d23fa115c8d392ef25ba0284136902515fa1b1c03684f6814324d4050821b0922039c3758ace815f015c4f089f9126a12ac05787e70bda463c73380d1034f235c46c86a9054e2efc168870482f30dc453a882914f2069c3cb882108122adc51383f904f627e440f867902f208cc40981e705ce307213dc34104f505e60d38797156e289c1fc8a7906e229d44108409105206144fc823302f2079c4f083b308f106161d884ea82f329e401d837114ea069c3cb88210846207c33c8ab7070620a422086ab02f229342e2823303ce1b84371864f0c2e205c0c28a5c84673b6448a837282f3011c76684410e2205e4166832a834f0d8c1b88a75105229e401d8a7708821aac49a81a703ba2f844f086fb07760db42cf85c5149a014c23389f9008e378427d84bb04661d9c446893b03921b64365812501c6184c4ad4233902620542ac81830e420b3c119436d94f200ec1b88a750d5607745f086fb077627844148441100a45c43b38813102a0db4537437394e2325c539436d830624d41b682cf0cd61c821b6c18314ee24d4574870914e2156439787310e4229344fc8233859635ca0eec3e5217620542e1876722e1069e53c803b07060dc453a88290d560c5c1a089f906e62934333836d14ba05e44f081a714dd05e653b8441008e2af40768233024a435c0bc81dd162621e2333c37114ea0d041b9805506720cfc53c803b10521aac2de85c3002642ec03d81e71ed624fc37d436d86e229d419c87270be60dcc526834113f20c5c53b8a7900760e0c41484410d5624d48e589e11ae6011c55e823310be0db409290d7039205e453786e103ba0874327887b102616463c182a686e70dc453a834113f20ce419f88290b8a0dcc39386171c4e1b8c53881ed03ce325c03d801314e614cc26c859c86e729dc53c803b06e229d43558363001a1bec1dd89e10b8a0d044fc8829126a29742c887fd0e5e29c4537866706e5164653b8363001a278452e837114ea0d044fc833f14f2110449a87671026205432781830b2201ec4a1854b14e629bc390821d204916462e287710cf247f4612438394f20dc453a8425104606b44108797196a29740cd803b1f6e322c1ba880b144e08b42c88383002610ac15892968b2320843cb8a73202229c47138a4d089329bc1948bbe870729e41b88a75084a208c33c8cb514ba16f48e589e1013e06b401d8c8b144e0fe41ba88210f2e20a43ea8a71046e27e41a08223111a07b44a1437194f200ec22086fd14e221245088747144e11241c18409085610b4411801306e232d40d6859086e31aac53c884914221d1c1c184091d5e24d442f85f30b9e4bbc57e878110260dc440a47d5996a03a42c8ca5d0b220dd23a3c849142229e401d8935083a0d245a08fb704050e0e2208a791092284475783830be62cdc65a830b11622b2c5088813102a060c1fa8371859e0dc453744498f9a24d453987470ed6341462d92430faa060c16585550e410e0e53c88490f9a29741c18448909321245818a26909329e401d86fd14e21f34424882110461e5c3a388590d2629741818a4d10ce439c2fa89f913c2011c8954867885e43d48798d3918221694483485994f21bf45388849168224d41014849874a24d4204842124ba2c841018575166e004c0858a5c8dfb1bf453c438394ea0e0c53886fd89de29ba1c1c6ab0c2e0e0c53b800d09ba2ae45f98610870729dc508800d13c20e6453a89d1144d0c0e2f986ab074a1bf4538838316060c0c5138a751616107c42443838c2e418487a430393721bf453883a507062c845818b6b045a042c03c8c35060629cc3d38c9314dd0c0e03b8ed90f1644848b885330606004a424cb0b0f3a1024210881f07061fa6388822d12191bf61d28617155a137476486110e4e23bc92e46fb944e29dc4e683491f0d178e49a8a6d05da0da2057ca770bc61024023803b015e44ac41145e3874a0e0c590822d01c6435486b8217019e178c6198360815f011c53b85d50ba62034220803b126a10242148b411042289c1018ead058e0c5419583451ae607f455e405780ae20248fe899f020617d41168d430812208c33c861521be12ec38b8a7080af015c52680af0bd212ac53740af815e015c02a83a5126a193c17681ef156a30fc5138a5d234e337c1018a75105226e48b188d308f102be01d8057149a31c44fc8055126a0f941fc8849102a289c40b8a6d0c9e19b461f8a5d234e337c1018a75014226e48b1826d0cf22bf4171881f18721ddc93540578df6015c61980ae8df747f42f2cb930a5d02be1d280570bd6033c1b08d43042e29bc2799025102629cc3b387790ebe3b6453a4057926a193c1768ab5218200e45138a5d14ea469c66f8202807702bc53b803b14220e4c1cc8397147627844fc81ef0bca29d411190bb14de170c02b45e594ee00ec508839913c20e4c51d800d089329343b78a6e807700ec53742039dca0c2c3f4403b8bca112451380af14ee00ec1d0820314ea26e402bc9f9068202bc4148449144e0e3449a84eb217e20144018a4d0e621d9c3f3805714e113ae3cb88f4840727e449a87cd0ef23144335866d1d62015c2f08a711346439c3fc8431159a37d40198a4c807717942248a27015e24d44f084eb007629d43bc8ee50fd2178440a82031bea29348608a5d234e337c185403b8882) (ReplayFast.packedGroup 6 0xb7c23e42978e9a0a5c3a544579f36114c5a0824f11d508461089364889700d415c44398b36163c36e43e38ae2158c3b0437d836a07ca0b0c09d01360f8a09dccfb0ec61d7c6b785950ff5015e11e820500122f6201dc1031b6618542718cb11b560e2c21c813b06fa058468b401780ae28ec00b8a6d007627840eb8a77073e24d46e0844b083229e45a68c7d08930c2c2248cb71ce20a0a225c03b13c2208c4108a7900ae28ec00b8a6d03ae29dc1cf89351dd60fc422982f108931b54211c1b11a010fd619988630782035c0bf9330878302ec4d2433390d20c2c74a82fb06e90b0640682c085db17ac19982c18baa0d7201dc01714de29e4176803b102d05462088553089621cc15382c102a10dce5a08349017a00141ae427390123dea0fdc2b91062219457f418b89b2004a01dc113002e015c51d89351e460fc41f988130f060ae4432803b0bd241442f8403b8226314400b8a6d00ae28ec409803b13f20ed41f8893507e61e0c03388dd057221941418a75093a12ac2528a4d17c6013c39a81c9031607ec00280d726e6186c0a484d50a31062e409878309863dfc41a85ea8077015c51d83f1126a0fcc3c1806711ba0ae4422803b002e29b4139821b031509ce7008be30096112c1394303878221f435c42e7849a34e404b41bb85f213da0abc21915e5039607285fa815f108c5ab406385a622c446b88f107ea018c0bf817b06561e1a02bc05714ea02bc37e8a7080af02bc538805714220dcc539801714da343436883030892289c1fc81570f2e1edc76c80e71a322ae40dd86151c1229ba0abc0571422005c5368d0d015e29c43688449144e055c1b98a730882289c53c801714da24d453782ed1f66206440b87670bb21d740b785330a7a0b9a0abc3f906e629cc0738ce11f462ae41588095136e055c5644449815e29c453c801714da24d475d8456865717c42558be2860729e42208017089102be53c8441002e11241b98a7300ae284453c870b015e289c1818a75002e0cac3b38566865737543da80110ebe1d7415983d504ae09fe13f872c80af015c53a8303802e29e41768c5114dd015e22e836314f20dcc5398441002e24dc02b85e30cf236146ea83030c4e0cac305445d94f229c400b8a6d0da224d45818a271d76342c22bc26d14dd02de05b8356889336142f144438eee3aaa1b9c73f14f2005c1b943838c9e32921b9c2ed19490cae1d284e509c6094c12a90e5007e4b02181ca11074a4b9487a8409070e20843cb830314e6404453884e50b490c0e50892e508120e948528a2721ea441c1958a7114f20c0c537432b89ca30aa181c01714da24d441186870d0a3aec136c06d10a102be1a4841d0076005c536893518ba1a1c3428f8710721b1a044cfa908a5005e0448a710dfa005a044c08906063b245268a7914de1dbc00b40a19346203c18a83510689022653c8017011200ec0578a3b14ba39fc659902d0655022e47e87dc811329e40578a3b002e24d404483f10886022c565866b01421e8c38740a18fae005a045c8131596005a044c01715962052032c84f07e23aa200bca6f14ea29e401d80af0112284453b8a3b0d5624d422880170be6173c02d8cd31192469c659870f01160cac4278823104229c417d8a7310a62b0c49b89f9157a0192045ccb310a101964fc8a79015e29d401d80170b9e016c2f98a3b08a21aac49a870b0116334c8d3832b043209b40508ac2802f29d40448a1114f21aac49a8a5d08ba0dcc4f0801714e22ab452684ab00ca202437485ed14e6034449b84a31d1627e2032c089142229d452e801714e22ab45268a79015e28ec22e845115d62efc224818b126e086c4fc401794ba29e40578a3b08ba0224508845106061b9c22b84bb00ca29342248aeb177e0e0c3b3818b192607ec10d879713f2185408581090eba14f400b917321b101963738a5d06e6278453c80af1476117453a803b08a224d42768cd311921d5c80e806488af1b9c52e837313c229e40578a3b08ba29d401d8451126a2d7c491838319a623243ab80658e1e0c2c0328823004644aa1c1caeb177e07f40c54373811228441818ed081f7042c30a408994f202bc51d841714ee0e4c355893508a2208441d8b4106e60fc404485f3196a4b741958ac305f63f9a044c0af147629dc1c98a75082e11441b983f1168220ec355893500ca117414182a716ea227434a808901f50dce2278815089a205c8158ad10aa501763ce8b37098a017438c86f312c90dc6262836d86163ff43644355875e3b8a181c0af147619e41818a7914de29746698cb304320cae52e893523fa114457e430391a62e7c33c80af14761c9c1818a751b1230645138e7514e50c0e4698727015e19e441187c321361a74181838b070a0c241aa87fa8607234c39380af0cf2207c41187c321362e7c3048ef314e61e9c7378a7085cf1d4c43841dd99163ebc072825a830b1d7404ac2b10556025400985331f561ab20bcc74d0e9e1bd42a7857f128a14a2073c42b188902be1b88a75105229e40bc8a11137202bc1a0818522e220140ee873104f6088c538840903da40444a18a72815f29bc0738a7114f205e4508805713c227e41b886ab1cb64be41738303015e2932173c93514ba47f422b8233a5de2bf2073ca7902f2284402b89e113f200ec1b884410d5624d43858a6f015e)))) (q (q (q (ReplayFast.packedGroup 6 0x7b423291f08daf19c44fc90bb067e1e3436b847e8a531d443a687ab0a511fb6144828b0e6a014a3b1c5390ec51f1e3f887ed08ed0c3698687c7061a3e8a4bec3f912f921b61ea875c84b7096c18a904910da03d25a3c5410eb92cf66e9897f1b462bd259cc4e50e4517260f185c893a30aac74f80e6802b2c6429c9081002e19140df801492fb25f400887bf01ce274257cc61915f12cbe33682a68a6f3abc40f853710412c9e123832e92fb0044059875d0a7e150429c80e70026429c4be49718f4a25c2591ceaf1a1a25c440f4b1d922a1c8a58cc7bf14e92c4e33c864491ef370c40986970c9e182c32286dd09ca42f23c3d1a7040506c617188f70616198c40c82d300c61e1c75d83d903612c0e3ae931515ff14e403d4af98e4e4daa576c1651db20612384d1a7196a0c6a376c7010e121bb4167802695a339ec71d860e959b1a7457c4acba6ba1c02563c6b7150526ae4d58d28958b1a4c1014ac39c7639ea2e4c1010c3634fa2b5c56b0b912a9629f8644938b139c4b589f90c89245e4fc881d8a7e1d8634c864488731b742e4858908721d82181c619122d068620485ab08820c9c6208b6f039205f40d08475062e1f743ed877d0ef61e9418143278d0e1a1440e87db24423df44e2832694f319f4329820894ef14e43224a758a7e1d72539ce85184e173c07c831501de21944638d6915fd29c607383dc91b70d1446d4a6f9b3a3e7a010d25d004129b60b3864894bb004c48a8e6e8e933da43a44a4d80f201d43144a3b8432180a513d35d0bd12846271849a93f319c4339807a8043008400949e183ce24524eac1650d3619224e9c5bd0d321b824e8c9070025273685d85c3239527060f686de937f3a1c97f88ff82161d02099c64d0c92158c099428d907223fc5d8409986820a3404c49b7a4ee20824d2c239209126760238be2932f1c3c80849818cfa0da24bcc51f0c8925d621483db214a355c23b8cf1263d259641087ad12c908461f08f2f042125966e0895b96820c6a4a2c7ab1f1d24fe18d88a30dd22b645ec848b161d24d664b8a1c92473fb4534491f8076040c8ef88ee921b1a94410490782ca0f7247fc8ef0f7a405a47ad0e721c21cc41268df3021612845db9105021123be35186a10025234e6108a58919333ac38a48b38cca3afa458c64523ca005a0e7c1d5039e22d244ec4c91d0921f62d2861490f31de451f8a8d13aa23e2438c3eb102229146288a3e90d30ca481c48678ca230821c7caa5143a0e3c50244818e5e1202430c253090121663eb85570fb5214e37d8012861f267c18785f48ff307ac33986dc8f931a4c4e98cb8800b1c5c4918965000a1f9234ac2b10ff5159e7f68a38865b20242b34327864e0cb202fc06100bd034e39f80d28cd3203434a46138cd2184a3b5c7310ff119d627187c88aef1a042bb464b8ba2247a0c2c0b30309000e3b5800283bf0ea40ef46298c5219d200dc6290035150e3148542802f192c00b46498c92005a424d209002d059e0b3801682bb057400b453b8a76005a320c641002d190e321801682b3056400b415f82be005a0b2c165002d1a8e35180168d371a6c00b46998d32005a34bc697002d19ce33980168ce319c400b453f8a7e005a350c6a1002d14c629880168a83150400b45398a72005a41cc01d09c63a1a2b3c80b0acd20d60128860906319645d3445b8ad22d6202fc05f08b5206e0048bfe8ff30ec457647eb8c52206a3eac79b0ed11f0e32c8e348e73408c39c47778c5225e21d6c3ed130104e63978138832f0eb46544105832e04120bbc17715191dbe1d08baa8233156c08c40eb87522b12000c00101d50ef61d483bc8ea700a44184027804e1fe23a7c42f2081099e39782668e8f1ccc9394741874a4b0232ec3a726ed064e17281928ac3158432e472b87624df2121c61904851c6639a93508dfb2ab439546fb8c2e418204ac2b301291bd63a08a9e8de74a9451946d9a15e2a6a365c04f0c3a2674126804f0d950986027873304c1191632280168c8f191c00b46cb8e662c9c13083371a4519363268016852313147628e4b0f5e1ec41484389848a0e2231cc43507090d1e92a801684c3093431c8261068e330a364ced10e4e092408183af070d1ade3318c808c1314d456340d98a6a03621dbc49d1e510a3614683b700a51816112920e89d710bc590413195062a8c09884eb0c0913ee0858b8289d72a0c33e80170cf204c45518663129a2cc440b8a3307e227047bb84b3151a408c36a82e909d6004c8008165242e13ea302c66308823624519883b104628742048df70d6e18142a58f4907ca42542fa80170c12420a302c613129a0a0c1f8881682632a0c5518663129a29a48a786131b1228cc09880171e920fc430280770a9614e4141815b152a38cc35bcdc104320c2a356c2190fc904c62e786630e7e1f346e085bf0b9e04c454646a98052306c49846958c6a18ec0d4903c8ccf14ac31d461383aa1ada304c78319dd17ee2eb8e3f0c6d178e53e8a970ca646b22cac0db19e5139e27387228b1f2a5c50f8a8f0dce2faa2b3c6eb0dda1faa1c8d0b3143a0e4452345538b7a1b6c3b885068a9f14d430a4533953a2a3c550890317cd06160c2875e81b30364066451985c6240227dc1c5038219345b680cc89d734cc90144918bd217ac06a883088bb29045858a4485bf) (ReplayFast.packedGroup 6 0x2a267ece51104533ee3828f2905a22dd2679ccdf15f933b634b860e99d719142a08a6c942315045084c0f8d2e3b224a9c8290f6a1cbc2e28cc912a64d8419c807b13f207b43b889d317fd2eee8d3884e95e705944ea8f3713f1221e1a0873117751eae3e092a28ddf039c009863583ce11e21e3c689078e3f3a0a6c14d1535149e3d5881e817319f440f87ab04322c9432885d104622bcc7848635120a3ba405c8527110d053654a8e470dde0532146c3790e5e137497f828d181e1a8c4248132996332c450a4ce59e8e27b266bd24d146533360f3843108f92ee61d58de300a62ee2662cbd114b133061d981e901be051a019c0330e6613743518286997b286c6868a31257610745c08372987743d40104aa9a34e244605b84688b93172430dd0f512e517262798e9f12220b6a0c5c1030c36172461d818a8c37186c5544cb7877e3b6a12dc3490dce41344078fef0ba6096a658d14918b932b67008c21043613fa5d2ca1314520d2449c8a1314522e947db841d156e17cc1b94ba5938e297c3448ba4864f16ac1934b2391de2fb23fbc67d0ca234343fb8b22995317443288e549943193c3244c67950e1e74965468b8d1613da019d0c51a4e00cc5f9810718bf15043264bed954a2fb2619ca2b177e288a5f3d22713052ede62e8982974b29ec5408a1301de28a233ac5410cea126a571c5f318ba2adc20e867918bd2af63058b710c89252e251870091a3286c8ac921490eb3df417c8abc90df2fcc8db45858f36319c5f3865f1db630645718ee103fe0bd416183c510950bf6533868918663f3c7428c2705fa16140d5851890c70eac126910319821d3c61590f51df22a92333c8a510160d447dc8357094a2edc60d45f79832197c33c897881df3b947db841d18ba2adc645885f12e203bc2fb8ba48b7f31745c286791de21912236ca8b1a9a2a620a7c5d10bd212942f58aef17be203c1a48c9d10ea23440a78666889f19441f4c67d0ba224142df803d0bd218d410c8f17090a252a07ac86f01e90bbe1858863160a1b9c23682831f720bbc82841d583aa0fa42274715804e1e4457441178dce130c38a88f1022e2ba20e7c6850d0e073a40dc81b04362baa64ec80d1fc200d201ec66100791fde43985d10fed326e51e8a3924e2290264ac41920212f6e3b98bdb0e05323e630830f11dd32162ea85d3050601c446184c315d6206a640c3f70592443a631c6e90ee6318a3fbc5eb029e3c2235ccdc1101e1fdc05f86b903ae1f920faca7f19ce29f208ac2190b9e337c7068e85101e363c18d84f706a20d3c05b87e503ea1fdc08a86b898c7087438142d98b960b620e7c08d039e227c2d04c61933e040c1168f810c29317e645837301c6044c59a4c5b8ee63f643814c2d883610646164275871a09d25d8c2b10f822ec262bc4af0d75313e6f791ec82e33e7c7e780bf02e1209e3a482828a4b1e9c344880f1346209c20f84210a491d0e2e8824f17be0b364d18b4110421ba43d686a5101e0c5418d8351068a20fc252844d231e35341668282878f108420f86e90ba23b841a78351078e18f47848e7d0a4a1d0c293865b00e21c0a622c4ab1ccd310e0378fec98833e1c3634c3f8d2e3b42441cf99110530ce4978a6684e317443448c491d0a469c6598823205a09c20ddc1af0375307634b860a968b30745a287c10e4d2d1660e8c571689307626e8e6f183930c6518894914364ca41a48fb71861168622985a1089d30c62e5880e985f004c5f7c6791549216642c8bee985b0c6c18582a70a8e12b47944c298a7215ca245c207047909c6171848b04e130763938ec8982f12944434a3b85061ca43448a3a97b3235c5ec4c158b4e15743ee40b78b9e3a646138e05134602da062c5cf0189301e74980128827104c2a387d697ff1a6c0094bfb82ba19225f7c8830fb52fb600981650c912fae1ce839f072627f44f286c914292f8e355885e97b3151c5ec4bdf8ba2375a5ecc5ad08261f725e6d0e721c207040554bc18956308427e918f0b4e19ba5dbd18f0cdd2ec62198946975b0dbc40791411d82097c39e4bab903e2c7c2c18c8881e303c46878518974f202c1a58f21116d146628c87b287cf2d04816885f06361744769918f07cd2e96251880e974712ac5a0902d0b9e32cc8c785ed011a0c6c1858547113237d45df8f0310163a0c2514b9b8cb63afa5ccc1af0e212e5e5068a1b17a228625c9ce4d0192344a2d4ca3f15122a2c9178a148917001c24585a897072e0c51e43af8a722bb400b4261875e09825c8c435038d2e0e2088a2896eb080401341519c821134227882310422d047d482f10e22075c0ea815113b114961a883c515b2149c292888696df10445184637889a113c0e5863692234c3c4884b6d947a38545bb8a1296c714ec3b04b61964a3f3c52f40b1844a02c24eec9dd073e28da122c39d13f627dc8cb89f28107091404140b1848a02c41c3828903820c1421d4b59971a208c3ded14f04560e4c91c438f871e2a9c523474d84a6020a31bc1d108250a5e40683c70c6d05362e8873f266e253441384210e9a0a5c32d814c8c13137430b87bd0e5e171487693331ada146c304805096a7414c52c4b0da0b229a2572d33707fb2a6c52c90531519061e2de8b0d15ca0acc0c383fd0b263ce43704543803a2c3457280770a852d2e1188a848fe3)) (q (ReplayFast.packedGroup 6 0x451c40c836910ae32943b3867d151624cc76c87b711fd209e220854916220dcc036882706a629f43e688190cc63aec6fb90231fa6113c3b38329088e2c5c499482780da3ecc3738da71ace2b0c3cb8e151b9e24cc3b389431e5217840b784a5104d24ce1d28b4712ba1d743af853f042643d4972454984be15240948db90ef229d458889329b73451c8d949338f0a24ca53aca7d0cc646b2499c2a11442359c51e429b991e23bc30586150c4e042c39a8ed905351526588844106e615248a6835310323aec68586d1209a215c18d86f18b222a2a2a4c44106e62c441d387cd0de22a1c53d9147209a206475d8d0b0da2152440b8ca50ece113c18d83e507da0a9c2ad84230be207240678b7906c243d429f89328de31f34220837316220e9c03686f114fa206433190231d763f4c3b38329089e37dc22388210f2e2d1c4c98a7521e91bc603683410e9e369c5618d670f2e385464788ef0de2182c30a86270216004c2dd8db78a7e1672378c6e7074e12ec6b4871700a6293c116918c86e74b9c5168a29247a28ac3e6808f10321b4440b883300c6241418541dd8e3a2b0c78b8a1524360d2420e89bb06e61bc40ee4db580da359c4fd91f91425121e4a88a97146a2a3c5428a1f23b61b9c1a480af164a20845a090111a1626ec645808d05ae0dcc0ee889910ee121c0d28f030e0936ce5618a7d0cfa484a6d7cf871995369e6498821045a10249724da594f6260632989809b474b9c516892514561f341504da1948224a451f8a21147a367e0368d669b3b114448fd02d19e500ee01d891f086623ba42cc5591e6621626ccca69129a2a8c68aca7f0f0d0fee1fd8d14868f1a5c1a34d918cf225e267ecbc3032521d634c85b923491c76210871c8ab3364402385590eea205c0be81810edd156659b80470ab233f41538971063621d44104cfd8d2633f26cbca7f0405365615389709b274bbc6794d918f020c8440a82cf1ae5024e7d480928ab31dfc2d388130ab237826c6cdcd1061362e10c881f10461e8c728820309ed361e2bb8a0e916b3e4418d8ebd054d18c685686311169361630b8d691839251e73a89471b0735dc15589f89b03185c6764d7d8f3a3abc29b4d7793aa20740094a7f8d2636ea29bc2a70f3214da2c0d1db04fb473c54b415782ae28a202ed175103e456c0d7915904fa0c9c52f805d098a1602135ca5f14fa293c53f8e1504d535d66a18ed8852345745358a970522296a6b6ca25244e288c148c7c9052135a626a84d921ea103a671cce30f4e113a6b3cebb1a161bda6b0ca6b263a3f3a537cfcf081229ba569cfcf14d501ae035892f156e2892439ced90eb918e608586388aa31a2c18d855b0aa221cc5694d5990524b840f7893b0e4d1a7e0f388290b8a1a7a6aac65925ba3f3c71983ad102d1a7e34f86170dc51526409881707de41342a44d51945a28941e98a229a7b34f481c4d4994d647247e74d478cf249226a2c24b25512bce2168af2955f1864557497990261d2c32789789a7f127c3884b919d26004c34d81e501fe2e42687cab71f6e343c42f4d3da0564044442441588221054826885e917f1a5c40e864516e2150430a810b117e0422386c82913a643d423e46b98aee28e20b0c16502c200740994105992223bc5c580e7002605943268649020a4a0201ec6d114d645748dd89c3169e3a1461c881f007a1c3435c4a718cf22bb4326853f14e134ee51a85771449055e33e865302ae2c9264dcc9b148506ee8088ce703762f5269cc01309c230aa603c9d515da2074603488d813e1edc4464cdb8d3629721b7c7a512e208fc212836e88f710a46cd910107b6336c091847a9a4b1a94692830a9a6f3a5c3a792b29a6b250c1ea4d3386821cc459e45918f0a1642698c6790c99348e57683dd1e5e039c684c8ef19d314fc326489f952e1d5c18a889105c6235454e919319d2015c5ea42a1811e3ecc3738959113e3ea420d8c550542168244fc6e70eae023c37b808d07e6227c6e2881695870edc55ec3ef1e890ede03686e70eae3ecc42884470e3901162e281cd008a1d9c1db490990523b643fe87ff0b7a348a3edc69715791a2e4d68f59050514263458fce80e720341a88cdf0a120b8c18d8d0911aa01cc1ab457f951e1f3454e916d09e2197c60c8edb05ea15fc2a681af121114de29b87da8c631dfc8104517883a145c4114585951e2a7432f8c190c621612557cac319d9268658c8aae86031d9c19487b50ebe1d74180872f1bca3d2c4d043018ebe4d843ff8301068534be2a08764967b1d9c59e83288baf175c344892f15f6337c10c85188c07093c3014b9d90523f6c3934791849e25443c882830c071a945ce860282f705ec2ec4d2d883a3edc6204d2b852a1fea693c7b50bbf171439785de9a470ce40094d218b8a1cbc3fe4b1f863625c458f8efc9107173c8d388831b4233ca68fceaf102a32d48d38cf306160b2c46b901a9a27453c7a38a689a232a14686895122ba03145354d07946a00c450f4b0fa34e0452366c82903de3fe436642f9961e2f5480882f90a111aa632c86a904c52bb60af894315d9341634b86170b8a4b6c36e8649105206ca680c79722e11b9630b85c525b61b9478f872687573084407858b174d029e4148341075633343f68ed90492029c8b840a9905207341a090bf0ece250c3cb8ed903c2) (ReplayFast.packedGroup 6 0x250453192dd0aee173c53e8afb00da2fdc53f844719e6080c7e7882310420ba43d68a930cf22a4441489b90dae1b6c37091630ee2079c2838012824b1b9c4ac8b11023e00bc277808f024a47d48b58bf719e504963738959011e359c0538fb31586152419483a50e9220a419c86d717ee1b9c3ab8fb312b2111c37b8823033630ba053ca5f1812364a050c40921ea2fbc411402f805e17cc05380a1171a04945438a3f145628541f5834903ba3d0c20a41dd947e3bac8a84125805e029c0508b8d024a07744a081911481077601780a7014204945c685f3162201b40ee8d6701ca06445054125971a28b44928a211412368c72d88cf18aa3ed437b40a7805e17cc54b8a35151e121c50f86e70d560d2440785d101c9028601785f3014e1aac0508a87145624f450a81dd01cb10741a48d0e8143029c355802f0be603944a08a2d014201b442d85dd04c502865168a17083a0d249098f8716820282072c0a7005e1b9c2778fb30eae04940728c31083a47ca072c6ab16223ecc561854906521d9c34b808f09de17cc072811700a60a6c168873b1212066c1d5841d10bd0eae3738a0d09562bac4f8821b1f96262473342d190520ca41d8834108ce1b5c93086b48537275c05e82391375049637389591622029c220802f25ce28247f78151024a204c40a81b18cda1c820a8cf4306623f72092c3290ece1b9c35580e5144612ac575811713b2014c09289f307560d042338d011191049610d8fcb11b6399a08bc697105207bc1d986190dae1b7a072c697065220a430b85c50d3e1b9437186b508e21b5a053c441005e029c5438a7b145624f450a921b228e413468688570da20d244dd8c8b0f4e205c0d885cb01c9029e01780a7145a29f450b806d0cc63aec68690231bee0d246d740a7805e17cc3738b05011e25643ab83731b66359c50989c7069202867db8710808b0bbc1d2829a805f00bc5478a970dce28d44a88151209a1d5c0228a4923922aac6349193014e3ca425289030152174438e80a0815330fc26a8d050ce6250a053ca8f152e31a48c99011161636243738757209a40ac05389ad11e22f7c3c440a7951e2a5c815876712a21aac2f98c3f0e22135445f89ef039606a40d68a5b0c9e04947118c21008e203408b81ff07a101165478a97008a37746d34045874a2a5c54786e70eae41344a886cd014e185c34f82ef21ee174438e8bdf008a0c6c0289063093a1c14794918f05a20a9a053c9ef0f9a2a5c54786e70eae25443558a5b1206388c5df82170ece029c5038de11f96086c2ab89890b61029e1d28a970682029c3f6919320ad00be054802f0a432a1c51f8a2b127a47445858b3118aa19ac69e402f815200bc0e4c941145a290491d819187d62cc462a866b00da3624634849f0a421132017c0a902a21aac2f986e71f662c44047875703922b0c2a48329005e438c0c888711a7d00be5618fb30a921d9c37389590be600bc26a88bf0c9e2cc440b89f5146e0fbc6428c2089ab185c22c8c1d19da3b6426c84d523ee0422017c4ef0dce097c1d382a10d1628dc45f84ab15d6193c2f88217005e205a345c6170e6a171422c90c910a5072605486e70eae023c4ac8b111f66054435583630be628846d1868b0e1e114461f882310be0ae41648c8513b2072c0d688c7101e048440d80bb10a902a60a886ab0be602a45438a2b127a41340e48a8b22ae1774585881f081210843f492e483932a1c41389fd209a24f41d286ab0f9a1b3441489b913ca23fc4098dc3102a193c335866d0d2e0bbc1f686e100ce29440e488dd0ede179c73348ff950e0a3c7a18f170ba21c7432c83ef07da17a42ad92c2904f413449e86ab0be6209c54585dd1616312420484210fd22ed2413c74f127a0e944148341199a1d2400988131b8620542ba864f0cd60eb440e9176815305440548a2d128211041b1806d104e27fc47f8a9318a217747728fad0cda30fc17782a713ce294c58f80472256362a47fc941074a1aac3e686cd13ce216c177828f14a6204c02384ab0fce19b44c2485b8ba219647ee89a301a21242413c8270ef22a4c1a08748904f097c4098dc3102a19ac3368d8521561bb23a4c9b910520e9466686b58ece0ca476c880281532c4437381510d5613bc7d980a9023e2b0c61f8549051e4d3c94782ef1b62011c2558aeb1fd63f2c10d898885df185c22c90f718390a3e19483a510520bbc36b86e481533ecc58886e7074a054436480a91586361402985490ece0ca417787371b622bac10b8293051e0cec61a8af68a931b9c4ac88151e520fbc25282830bc21d22177c829074a1d9c194829b8dae22fa054c6e70eae0e94220836325ce06ec41489b9068228bc66680a91db243ec511415182a2254454b8a35151e2a148268d0b0da20c6c14d8a49239207544d784af05dd0a6e54b8a8f150a41343688d0b062a231c18d85af0dce25442f98da70f2e464c6ee828b140e24cc40d8767128613fc4af816f1b1e0a9a145c3a5152e2a3c64786e70be61d3c1a088ef0a920a6c30587670c4e1c0c7948bbf0e6a085c2698c590515152612f8a8f152e1b9c1b184bb1ad21c5c35a8a5b03fa388a0a8cb110a9229d46dc86e702521e0c3c285f3011e1d5c36a8d67158628f45c18c8f07d6054236ac129145248f451086d510b515262a48b110882209c5438a7b1456))) (q (q (ReplayFast.packedGroup 6 0xf941a1837d0e9a0b6c1b08fc71162031c29f874086fb1d1c1d28c0f105602840b5837d16410d0e1d285c90c360d8429f88b081d30d0c4ca83430a4211042ef823b1c8203a42fcc5f90d5623a2074c02f181e03a22efc02f04760d0c29089251c8213b41948ca5230e060c3a3811f07da177c355846d077f0fb40c1898902f31e6c60c8edb077e05e24c4ca6511062802236ca8b22d62a642368ee113460d443a94925981e242665291871712451c92c90a9196e353a1a1c521047600bc385873f06862424720898905fa17744924989847600bc26e81c9805e26145c281c8930b3cf46e1495b930228a42ee8a80928307242ee8b49191524964ec8a090a1e2892484c521005e08ec72083430882236c3558c0f11d323440ee8a7f0f0e27ac9268a1a91b700bc11d8e41171217e426e8b85243a284c50d89051bee080a468c23b09da28c479e8a09144a45a496e92ef1a3d202632486450192056429c872a8bf3234472088db102620540c185f9145227649138a09144a28ac8118c251012141a2fcce410bf218347588ee514fe493445a8a1291b73cf43bc8cb0868700bc29084411c8221d411d873f005e1c2c4648b4506860bf2464cdc3130201f243ac3a5163243d43a092e524ba00843f18253002600fc0e18c5e8a4300bc00683b30c3614841948dc3001a00bc1d9861b0b9608ec19491871026193c08f80fd07da21d42efd259228642a47728c0b014d172e3508ea48a4300bc089823b1c1e2d5458c86a90687370c2ee8f3c8477172c11d8767102a204c1a18ca70a4223221a1c5cb04761d9c01783430bbe20545f28b8d0e5e375468d8b14868708ec3b38dc3068617142e585df005e08ec460861d05321d9c6e1894322161fe211dc02f0476172c1a18d2711b61486194811f0a42432a46dc5cb005e08ec1a18d27181e0a661948815194e0a64409423b8b96236c3b3823b11d123fe2e2861d076a013c99f851d0ade1e4a11dc8db0ece172c2ef8b8d06861f34017870b0e7e37544a18169102a08ec5f28b1505f602b436348db8b96236c19488e9902a329c86586591193172c0178343181e0a6209fc5c50e5e18741da804f06d640cc13384d71192036c09f48db86861714017872f15ea0cf43da875f186a3c52464c915218e004a2efc5cb005e0d0c55685df0652432c40a8659194e0a6640a818316aa232481c83ed147229fc2e78afd04321eb414c8178919328845128a2b1966334c5dd45df89021ed431a865910261d9c2ef46358e5e3c5412980871ba6135c01f84810d3621246938649019a06544a14481849a0e9c24045cb805e0d0c2e5800d0c6a18241948ca5102a193c1f287a700a2215c32c885490af1cbc48a8c8319923cfc19c833f00f6004c2b7929c90ab20a40f3869b1215209e10e87208f4f42fc4f082228c6b20a43da895320d23482304cec90c121c9a2e5c343005e20a41d2879d0e5e0ca440a83e5010e10c431a42879df20a1a1a1c02f0e5e172c1a187a70fff04a43b38827171a20bc01788e90f6a1ffc18b8cbb1afe08aa413d22719750d0e2e5882f005e04a43b388e90e5e1ed449b90170ffe262c1a147a78b9600bc6ea88e88b9700bc39784410f3e003472087a70b9617e4406c60d249a1fa66c38a128f4f00bc3cf800d1baa03a60178ca5065248f490e8c8b0d9a03a4571479f8f3a04e434586210e5e3294194864f1b8649cc02882670e821f8c1e786488f3b1cbc1d288611ba60de404384d7007e1d02345c72f074a218426e85230d150a366ea828c8d9b20644f1468b971626fa306ca5f14c2283c306806d1a16408c75d841d1f0e0a9c4ad45f993c6275c5c089de8b9727649138a09144a207c6128d7b0f2e12ec9b485f88ae70e9c04145579292098a03ec07d1501152657782628a4340e43cf4507945613be4ac872089ab2e3c4e5449f83661b82152c6970be61aac11d8cbb16821e5c3d88b470ebe1d7438885390a7e066c00982af054a27e45fd807a890f338c542447183de0ecc30c81448887027434c86bd0c8d1056509892113010be64108ab7088e110c50c429b90520e9403b81ed0ce62dac4e990f48467036c0a141c99242177450d41258f3a31e2017c02f024a254454b8a35151e29ac3738232824b049429081250392049401786e71622256404782f91586359c14d83ab94fe2fdc37b42f9944a28848b4845119662bf214dca3914be0fac208849f17c504960928a8f152e1b9c0178a6b146a2544119d1bb00e7203c4d186e7121e0d4466f8fb9209a0be460b8072824b00bc0928233150e28ac530893d142a32c41a4841d237e2c2c4fe8a8b068220a492689e5001a4a2c85d8d5518ba19c42e1867922c508ce092802f053608cc5168a17139e298a119c29b024a00bc3738b1112b2023c561823285370494220802f053625045168a1714c632d41a4841d0aee3fb407786e918810a6e0928441005e1b9c5888959011e1d5c14d86ab046607741b9ca7f17ee2142119ca25141245a465a82328537023c3738959162200bc1b98d67014d07760728a0e824b110401783a5024a2a1c5158a61127a15dc6aa85cf14f638cc5fb904d14fe33cc10182bf07da110c54589f9102a2a244dc876703ba2dac03d90f50d321dc20eec82913f214e43ae85731db2158425a869b03ce46244854125874a1104017811f024a) (ReplayFast.packedGroup 6 0x334c6ce419196aa387c0c88c47102a40e47588ee5030628fc51c85e119e5064643881911516474447c8a3e83231de40c841998c9e20b40cc8520866b044407480ad1c3e1cfc017870b04be02f45e6817716aa0df435582a905b73cf425a40bd9632193c41680bd02ee0df40ccc6970c92191487481378dc21b6c30c81b2817b439c8709173256502b608880e90e7e00bc3858441017a06643b380fd102a204c1f2864f066a1cf416d8137015a1aac15442db874a218416d836111621d542734335822203a40cc87671026193c07e80bd08821cfc017870b04be0cd409b86ab055212d64098815030628c45118a2b1f5a0e1625586ec866b439c2188862833302f422081110e7e00bc385823b16aa04dc3558199015a0aa60ee8a7f0f0e0a62077c34901dd0a6645e8a1a815b03a45aa8a3114463cf45048a25145630cc4f980ad1f5a4bbc744832c8333044422080bd005e08ec09b86ab0332193c338867310261cac79e80cf182607720ccc111088202f4017823b026e1aac0748b55023e07742df8a7f0f0e286a09bcb5517121fa4306880d17022e9205ec11101d200bc09b876725a2204c327811f033202f434b881d0c920a647958740817b0444074802f026e1d9c409864f24f6284408f81990e7a02f41d280a1070a218408441998ece204c327881507ca4b44173804103321a5c3248a77031303243954137805e17cc08880e9047604dc08f80bd0d561a5c14c86490c9e03940c442998d2e1aac02a85f3045e2fcc30a84bb01ca1e6a117c3b30c3207bc8218470817b17cc07481990552044c67a9147045e107405e934f012104de017823b022203a41d88137023e0a64327881707ca0aa434b86710ce627e4395816f067608a45e580c700a6423491b8292855303a4409819900fa044c65e8d0b1f222cb41014299896a08ec58c815903321a5c404864914ee0f7c210875e8333177c31385170311056658c81590d2e2be430c81ef0c9229dc3e084210871056641585cd185242ec0b789bd03d2037c19a819902b2004a0b7d0bb00f61cac19d8bcb01b504de33a85610971044608880e9026e1b4c3b388150f9a00bc14c86ab05522d544a1816f17ca19cc2df811e82df05bc08f83e507d60fb451b8a3f13ea12ac3f38b071bea019c067821711ba0d8473383a913b51b4e154802f026e03a43da875d0ebe3bc4436802f0f6a2d1c15480e90eba3bc429c875f1632044409b82991822297408f8421007e1a6c32480cd0c9e033c8d98b3118f628da154c02f022204dc14c87b50f9a1cfc385869705521b4c3b3881517ca22f408f46d3805e1cfc3858b190eba1d7c29c811f084219243278817117a2f92154c02f022204dc0748299187e047c1548767128640e40b78a37147e276c4fa87e70dd62efa154c02f022204dc0748299023e1a5c3da8b190eba1d7c5a385390842192432789f92366205c4098b3105521e0c1f78a3713ea02d47008c210ba601c2210cb47084201ec95182a91092004a210cb4702b247dc0ae4299905e0c0409441f98bea267c12989cb01b646d209bc111005e1ed407489370e6210dc09b87ff197619e44e241c78f6a1cc44e241378e621ed439190ed192231bc87288ef020e212430781c7019a192409b86d303f1044639f80e9005e0a643b8805511a21d9c3c589430f1a42ec0c781111026193c074862308821f34210867911d220a44e048e9805e1c2c3f488bd17cd04461d981e901be04f43fa8ab1038204420c7c78b21761e344a1876700aa0e9414d861f10263304327874d156202840c787f491a30a64074802f0ee21ed43ae875f04763bc4436c7450e5910860748983005e1c2c5db8823103e086450689f113ae108472e85188ee30a64074802f0f6a0ec449b8731068225fc85d859f0ece1e34409877100a6448c61a84e715c11dc632780e9068211040178be10fd216fc91e459f8f6a21b214cc0e9005e072439f870b053223443b38943102623a42cf811e8dd72c1c6fa86eb12cd167e32787cd0bbe22f434b8a0d13e228544eb87710956167c6f048e9805e1f3439f870b022e047c45e8cf491a300bc0e487b50f9a1cfc385875d0ebe2d1c29c84f30e8a1cb425d811f0f8e1e6c45ec3491a591f1e85d83b306c2036c06f88bc8f3728344f88a151dea275a2efccf50c4e145a14cc3a504761d9c3c588132176193c05087c71716008211dc3a510ea2c6430d41c98f6a1cc46488c6f1ba643b447790e5020e2124066864d01ba34d2074c0e90476387c32c81c9047603a45aa82990bbe05dc3bc879a8bbf072411d80e916aa0a6409488150d562f944688349207229140778a3e839300bc14c823b09ba07242ef48db84f200ca14cc299047603a42fcc6591c3d0a6607485f90bbe0a622fcc02f0bbe120c2fc80fd0f3603a44098815030604a435584ed11b640e41f689f5110628e246dc0e910f3288451291691c3a247a3cdc23b0f3628c22fcc23b005e120c2ef80e90ece3cf42fc887116aa1e6c3bc91d110f11e6e11d80e9151606465228b6f03211e3e331807c8bf300bc58c823b01d20ea44b99173195610ec0de8ca11c3d177e11d80e9005e303c70f85219b720df6094877924b103a61be906901d10df6074823b0f1e08ec220837d001a39042fc802f181e236a1bec23b01d24b440178767074a1d1c409864f102a)) (q (ReplayFast.packedGroup 6 0x2adc4dd8fcf0f2e08b470c8a6a81f703bc03f80e515422a3c51a802f0ba2054c07d8a491a9230345a28a8481f7120c5038ee5215a1c7418d80fb14d635747e74153951e2a8454e934709e23b6c1e2880e81f717444a88b451c1e2a145a589ef0cfa194432a80d1107a128c10e85da81df01fc0728aa1151e28d44a8802f01f6287c55b89bb0f2e08b470c8a6b170203ba07dc07f01ca2a845478a351dca25440178483140e03ec52491c91b120c9488a8b4108a63e6c0d1831b061620fc2a384ad18a6155418e40fb95422a3c2bf8ee509da1c2c11d92d101f629ac8dd8b3714fe268c171831b1196054c0718b210e8210243df853f104625ac48b915c82a746ec535895113863fc4333848f1fd903ee1d2848309ba303c14c8e0f01ee30ac415837f03e6095416f40f789ba1a8c07d40e58f9a01fc51a8951005e1c2c54780f7149247240a98a5b18d236243cb890301ca3b4c38e85d10e8630848c788bd0d8e18bc50f82fb05e20bdc32b844d07a2281c312880b0f222efa072c02f00fe28d407b8a4923922a3c0a98903034e1aac3e6870b01ca00bc03f8a3501ee29248e48a8f02a6296c48181a71b1231a43e68951052e29ac8dd8cb31c0a033c166807f149229ac6598a3518d2296c8e4802f0e161cfc5e686c7140e0c646ff8ead089a085c02383e513de0ea41b042978d561e5c52d85f3187e27bc02981d5140e1cc41d386c321ce43846a2865d038243920eac04722563ab442f41a79b122a3c4a88a8522ba37040ea8ae3143e069c54e934712ca2fd462d82a6834f37046c48c690f9a1c2c39f89370d8e281c18c8dff081a1134229821713de0f9435783a90785054e03f80f723921f3451a802f02a60a5c7e78a6b0dfa41ec764415380fe03dc8e48a8f0f9a28d4017870b02a6303c8dd81a7181e29ac5248cb3151e254431a82cd953a4d1c7dc82cc82a701fc07b8a49146a00bc6348d890f2e389c8ae40f780fe2a3c3e68a35005e1c2c1988a5b01ee1ddc2e88153034f287c1a48ee11179054e5478a5b120617448c7864b00b23b4c3e689510e16054c0b190ff14d6281c1e385d682a7240c52d8a8f0f9a25444f7805301a2221c50381a71ccd03de54789030f9a1c2c19a86ab01ee039650f80e5117a1ba482a40f790520e9407486d70c9e19c407b85f12176054a19aca5b12062a1468583bf066a2b8c50f43bf950a2a3c4a88a6b22ba2aa459d433594b60a64081810b13de014c3138887140e39e425d8a5d0d42182a198c07f151e1f3451a802f06620a5c19a91db0c122b4a19ac9510f3a2ab43a38a9d14d60f1c50342978ba22a3c542867d0ca20fa459286e9052e203a198ca8f12a20cc43558953181e2a749a38a6b23763fb41a791a714fe199c2348dd906350cc65478a851a160cc450f8ae31a210cc65428441151e1f344a883630f3a4d1c3458a6b22ba2c3c59d42a98506111c486429989d623bc1be422f83de1a5c30c822f0dba43a432341998b9e33ca0bcc18302f105b6577895a81d30cd425a40ad902e0cc42f8407f80fe03a40ee807f0652204c32c819900fe03a448486ab230e110405683ed065203f4409864f030600bc38582990a421cf423683bf0ad605b45e882a88ad715ac14390f516d24bf43224287874a2c8492e87e30c921a6c143456b874a186c97e87608a43097c1f78ab710420be4283c40921cd0fbe1948df126261f9c1c242998d5600bc2f9869701ca0be41d282990e7a21841be810b02124cb4322437d874a0e1c59086150862345a17ccb9702d90a668738409162e0bf20ccc07f01d206640eec329102a329c0ee83eb146e414c51f41dd94561ba4619419980fe00bc042865901d20df403f8441015a0ca440a83ed07de03f401780850c9e1f3438582f90d5612d40cc81dd14fe03cc8d38299050513ee41483b317c207bc19c833f13a611e400981c10d3604f48b180df257d12d61d289b922c61a6c34c86c086fb01fc01780850cb200bc074807f088202b42f980850c9e0be4355833500fe03a40728a0d142a12ac8e943358d2e20a41d289b90dc2079c48a82fd00422dac2988f8485fb43cc43e42f986520ad68a3929920a6244a14cc6a505f1066645e8a18815b0ca407e8ca5102a060c5178a2b0dd23c84283407f833202b403f85f8833302b403f80e901021f3432c91b3166201b4494815590b6098a040ca231ffe28aa03fc08100fe00bc056873f0e1605544c24191961203f20aacb550bba0bf2040c02f00fe03a40aa873d02ae02b4040898482af0e94430913b1642008408487bf21d9055601780e900fe097c17382db010302b439f8941005e1c2c14c8a3080ff01fc01787cd015a1cfc074870b0ba2175c040407f815a41a403f411192861ed43988c91171631bc876801301ba055203fc0ad005e03a4088873f0ba219640ab86590ba21f3438588bd00fd055e5118c211455044601787b50f9a11040568363074a044441489b91e0e478c3ae875f056a13ec98791f68223370c0ab8659102e0b4c2e8817304c6216c6d240ad81d204440568e1f03321d9c62380fd102a060c09b8335032221e219ac02f01d204440568e1f033204dc3b3881501fa311c12f8bcd02ee2f9429082db0d5603ba09bc64f105a148434b881d0c9215ac09b4199822203a40568e1f066a06645aa8191144228c45128a2b22d2) (ReplayFast.packedGroup 6 0x458c17d827a84db20a485f81cd0f2e33f485f8797039a0a3c13685651626207a178c81507ca0bc2136c29b11f609b417dc69921e90a3e1a081ef0a5a1c3433890ba832f01fc414802f071a065c1478d79001a18640f78055028b05140808999067211fc23e90bb0812116c785428f832e01fc414802f071a26e414780a30e76370c3b380e10e921ff419c87b70349028e0b180510c2e1a7c87b906305f629342b690bb0c52028c89e42fb8c2e1a7c87b816300a2418c41492db17421c9c87a8e6d16d612c44ae428f851e0bbc39d8697053626e4414802f071a204c40a864f07ca1b841788339067e11940d2807b25ca14c4221825885e320143ec8476832f01fc3e6802f071a065c17885d10cb20bec04085e90052098c1cc8abd142e0edc50a42fb905242fc0e68797103e208433c840903264b6a163c61903de067429682c7038a10fc85d85c316b63c2a178c19700fe00bc1c68697058e0bc402982d100fe014c2338341105200bc1c68813102a193c1f286e104f6079c20491b1087e20844e583130fda1fc410b8c9922be2bac81f42f18d2e0b1c4148d810d3e4b6c0e690870fc227e2163c9cd0a5909b639580c90c9108e641486d71039065e03f83410e92370c3a781a506821d2441482ef1026205432783e5103a09ec64c84091042457c5df903e80ff1f3403f8197047200bc6bc923f0de609b458883971b6a285211cc19700fe1f3412f823904db0034089826d14fa29ec50989c714be293c2ff808f196a161c1b84239805e08e414fc9d907322822136d23f0da211040178113001a2c440ec8ebb209a342c18583d91156108c1d184270692107416341d9805e489c5128d6d1446208c1b28cb8832f11040ec819683eb29e44c083a112390766588898114f628a455e81f4832f076403f8441005e2c440cb821f1a7609b41d089ff1b3e27f20cbc07f1622065c6048a7d14f628a452f8cdf17ee083e03686f6832f076403f8b11005e0e3407281970a721e2c6a18872832f083c2a0853f21ea065c3a08e6d2561083e85d8441053e22c4050864506c24b946a5820e83b301fc0ec8a7d14f628a449c8a5f05cf01b41d541d980fe00bc1c6812f01ca0bc417381d885e314e403c878b01064202173c5410a7e1d3c0418b7b0e8107665aa844103b20a7e3278677031a34c41b441d981423f5400b412f84be0d8c220802f02260e8c45588ad115e22045888d3b1a163aec0ec8b4d08460c2c153904d00da2a1a03fc441005e01fc0978d7902260b7c53c829e85bf27ec1cb8a12853f04bc03f811f16220a7c53e8db514f50a7e097807f005e35e40068b110226047c22082090cf203940858797053d042e90d810b10410a7e14c829f003a13a430a8101209e47da14fc29f03e504be03f811f0f9a00bc11c8113025e2c44131423984720b36509839913c508e675d8d0b04da0e6450b892104722852136cd0b1d76279c48c89e504731b44136412f84be01fc08f85f302260034588812f14fa29ec5598a4f1426271c37387571f662fdc12d8cfb116e10740d6823906ed04be072807f001a2c44089811f0882082433c8685059a04bc3cb921b0e722082097c01d053207cc27485390c16185485d812f19f10b3614f864d0c8a12cc0c6894321010a7e2a08b710a9d07ce32681f30c8908261048c5d19e90a6635082058a7e193455281f3831a2b22085c6850e7101fe22087cd005e01fc0858b1103e62c444c0821e821701fc017838d0216081410f42978d42333a102c2050d4203943db853f12662a94326818d1285087e4fd83a113c5081687a81a525ca0c24736831112ba34bc072410b80fe0c3c4cf81030a5e03ac2e588ef045a084c30a84bb16e216643b2810a80ff047c2208b1100fe369455e898103eb0edc53e41f38226098a03fc02f023e01fc3a781a506820e34477818b0c4e182c30784df132604241bf82250fd9062e3a788ef034a267c081821f045a185425d84df0b32036c066815d0e5601e461a80ef021732640728aba81df0f8c53b407f8e9e06942ba834104be0d8c2208735031603bc32c807f021629ec49c81a380da216a085cca50216068a0d2d2b30e81068e2dd87b71001042e3b38cee81df062c6b487350e9e23bc30a810b002615d42dd80b701de1e5c2f980e514fa29ec0fa808f17322082077c0b7068220042ce8f3f0aca14ec3958e4d018d03963318ca4816f1edc6db407f93ce27944f183a31156198c482808f061501860f7813d019e192a017c07f01ca2a840778a3512a200bc5478ee5016e287c8ed83491ba2317455b89bb19163edc5a0879705ae023418a8877112622640308bad0c66168c10283d080c30d240d28205053e0b140308e60816f01fc51a80e5154203bc52d8ee5005e1c2c1b181a3215a1c740468893016e29246a48c0d18d2362454287970cf2069c7688a0713de0c9461b40b780fe28d40728aa101de296c77281a3215a1c7418d8585151e2544017815714d61a2405b415782ae0b9c39e41a3805e01fc0728aa101de296c5478a3512a215fc39f890301f629248e48c691b122e8c3cb8a6b034e281c39e83250e46114c25d81a318da0f9a0d3c3a7049a43846f1910500a602c408440fb874a08ec3b392d11bea2c1c18e8217019e193c1b090bb0a72028400b8f2b164103be03f8a35005e03bc07d8a1f23b6))))) (q (q (q (ReplayFast.packedGroup 6 0xbc1c6811302722d541318115104619e487f813900aa187c660861b0f76350c173930f0d7a25840f9838285cf19e46608d430c360b9c0a192b11e5614ec32642e78cf2036c8c584e10a76436c33b8960822b00bc1c6861b08124b945908253256213842ba853b093649ec25c823b0a96047c1d692ac80430074017838d022a0b9c03f801d022a00bc220838d05ce087c1b2862703ea008420490f319ba208a010c02125ca2c8414b825302110d96345801c85cf36ac6a1899f02060a9620488230cf2437a08ac7310a460d045dc407f940e0e844f7401d80fe00745c68115005e0a941c98a09142e24845078a1525c601ce3738072854b28845208a3f14161b9c1a48566822b00bc08a828521621f3417383931412285c4908263207221a43b382a485cf00bc08a8aa707220a1430c825f21621f344948a4104c60eac1b58735063e33b208ac5f3005e0454142ca490726287a08ac02f022a0e4c5f28284822b00bc8588a211252290451f8a3d1416198c41189050d0a096a00ec07f005e0e3400e811515aa090c85182e704890bde33c87f885cf00bc17b8b3305cd0bde4ff839d14810b9e0178e3305ce0e74659901d13e627f418d903925de1642173ce33144228fc0368372822b00741b1807f005e097c08a8a9714920e7c4f783bd0d92296c5359295151e38cc3e48ff10dce001208ac07f005e0d9417b811516aa00bc1b8839f144228fc1738a3886e32d544ec89df13b6279403683b685ef0d9412f801d00fe1f3408983bd05ee1aa41b842f796aa28b45438a5314c6290491d83eb18d201b43f385cf234e4bbc6598ccb134607ec17b8bf886e32d541d5901d0786298452891a706e10f0e80e86e71f661d5c08f841107d636241e1837117c6114425581a919f60f2a1b8c6ab19660dc21e1ccd316aa292c1dbd2ef19661bda1d5c3b7146d0d96017807f003a1b2408a87cd07562c441b28262875700bc36481150be6097c3558b11075627741db839f17d640744ec86e709561f9c6c4841107d611442da8cfb1c721c421dbca21147e1b9c57587e700da2fdc2da86f7116e111c00481ff104606a435f43ab8152185c36c902f18390d961cf8a21158628fa08ac9e7073e290200ec07f005e045400e824594920e74503401d80fe045400e8244851727d462689fa848b00bc8518245025315dc51e401d805e2b54075830f0bea00746f98cab124d045603f8115239204a40a5d15d104504a608a802f00fe29241cf89ef152e0c3c4cf85f5045a10ec59584bb16be2a3a08ac11500fe196458885e31b8636e428687850f063c5c0478d670da9045608a807f14ea36e40948b550dce1e143c1808f0eae1b546b38a5f181201ca08ac07f005e04546d0839f13b23b1c4f1411580fe06e418785f5020623bc21d8615037a2dc4326407f805e0e3403f814b13de0e841cc8a07143e0a2c1b2811486ef3b644a1880286cb2a5c52d8341105233344dc8a8f06ca2a745ea822d0fda085c711436590523b648258802851701fc54b802f029627bc1d08a07151e1b9c1cc8a1f068228d44a8838d022a20a466681cd217e1d9c3cb8ed9153a0a2c53591bb0a4a1b9c1a8c3650d222b3c1a843658dce17f426584c906a3203c380874b06a20d3c4d5428b8e9e214a08ac07f152e00bc0a589ef0742281c54786e70732287c51a895108821f34542808f0da2342c171889f119616bc1458114829701fc51a8a97005e0e340a58a1f23b60e5c5038a8f06ca0b1c8dd858e86cb044c4a88a850da2208c340868704b5052e03f8a97005e0e3451a814b14b60d940b182fb07a629aa1b2c36300fe2a5c017838d146a052c0898a850522267c2fa852f045a10245ea8b2510422a743cb829886732a141b18a9702260a4454785f508122c94647414b82262a5c4a887cd001a2a3c3738339098e4b8401c82fb14d646ec33c864f113a203c6098f0906a20d3c0a54339952e2a3c373800d06c625442208a850b5e323c368811594d6457408a8b3a84db175c531407f805e09b403f87cd1622098c1d089ff13fa2b0c4f942f1a1762dac31490f501be3a7c0cbc4f306c101fe136819700fe20a4017838d05e235e400681ef00aa0cd6189909116ce11f2189c339067e0a3c4fc84fb200a458a178c26d032e01fc017838d06260c744dc88290e761d241784313805e09b41c6807f05f6065c18e8313066327f41d089e4863b0bec14d882906720cfc14789f900f6242c42a846b002614c4323844301922ac2189cb11105200bc1c68749199a204c40a864f03060f9423b85e10cd6102421790f510420a3c2a98c99023e49fc4ac880f13460e841a881fa85f726e441481ef1ff20a3c370867113f242ec19f8be0851f1a645ff426d832e01fc017826d051e0bec18991a3063a41a40e6431d9aa22c4456142fb851e065c3e682d182261aa2147c34100fe20a4017838d051e0b4417d85c50e6a0bc2189c9e70732285a188d0bb11f6088c8d8831308e50bee03f828f05a200bc1368341032e20a41c6805308ce20541f2822304f6079c8d8843f13960c4c3f687f1042e3264381916685a30d044148767039a014c23382d10d361ad2147c26d032e01fc017838d001a06742968409217619c42e18b1b22c509b603f826d06821d246e1426d80fe065c017838d06821d244dc882904da204c40a864f07ca) (q (ReplayFast.packedGroup 6 0x342c5a08ee512da13f200ac01d01420084040844102da242409780150ece335402040158a7201e400a875d0c9e1e5c00c412fa17612e40208a1102b205bc0ca818d19f20362050c08100420074220802f001a04a40b688db12110206010801d21ce440c20480e3104620843cb805d22ba45648a48b611db631448c0864f0141017687985a480430074017802100ba01ae8f98399251d01760108081003a0d8c12f8441229a01ac8fa805d0aee3772035c0530e6e1974220914d162201ac3a781a511de189c14b87de81030074220914d010204468fa86810aee2392040c01d229a2c449738d0b09da0d8c12f85f30e9e06942ba8353209a0b8c18d88cb01022a3c5508ddd25e61b9c5ae84d304421c12040cd0b1d76206410186f080d719f44c088e48043007422081130196008403585810fd245d491f841d03b101ae2f98021003a044c973914d23e6107441186850d0e2c441a9882104b6455a010c02106c600740658113229a04bc1484021803a1104017838d1b5610244108ddd02da062a00ec02f00d6008400e8b8d010204445538391050a03fc85882e7104619e40e381dc822300bc55383910e62186465d867915a103fe3988169027e250c47f4081805e00840358b8d003a20bc5ac8081005e2a9c1c8802f071a2c5c39890ed18de036c07f84071a0634741b040ff8e6203fc40287fd067a04443c940ff9672171a040c02f154e0e4413c8b5880d70204010802f00d635e400680ff03de20a402a80e902260e34173833481ff01ac010802f0de60204220807785be03a43f4839720e901ae0408021003a00bc1c68731068201dc41480dd00d6014c2338805100e2454188857103ce188c785406b8f4e073485f90bb0ae21e5c48a806b10a9037641483410e62032c0ce852d2176170c6819191122a07148b14077803a00bc040802101ba051403b82cd0cc6329440987670b3d02661cc8a0c80ef0084040801d01ba05141a0802f071a187c0a580770f2e24544108409034631da03bc0dd005e0e3401080810c3e0514089809900ee15942b880ff03c606fc0a0912f0386072207fc099003a0374017838d0042020430f80770ae215941a087311a0604d49b881bf01fd04d604c801d01ba00bc1c680210102187c0a280770ae215941a087311a06044c06680db01fe44bc173801681ff05040a1846f06c209dc392407781320d0400e8731100215a407f80dd07aa00bc1c680cd0042020430f814b00f20aec03b8145022604d40f181bf028244bc1e781c985ce191a0dfc0cf0c9622c20dac0db208e050209ac7310026092c7c5910d081243344ab89611045026600e802101020374017838d0c3e052c0668731217606d479f87930e5619dc114933f019e026409a824b0fea10fc27381c5037a192c32341b5a1760d0440085c7013e46c415e8b7903d2118c03d414b86821cc42cf894301be07a489281411e5a4dba0a2d1db0295037600e8081004200bc1c6800d0c4205143da80dc828b00bc01082cd01ca04a206ec731028a037426b8dd281bb0d04398897f217603346b28f150a0a09dc400836101ba250a0a2c3410e6225fc85d91231a8a4cfc1338c35002601ec0f088e7028a135c3af84b70fe614720a2c51b0fe61a0a040c021005e0e340408d79001a01540da882903de18640a241b5805e008404082df01d235e40068055003a0e3408986f308821c2c3e6820903ea19e43438685165a0394085873f0f6a0a640f985190a8214e4174801303c6040409e80df06be250c3e3875e81d3281c1cb8a1e81030074017838d0e620d0404080e91052182402984671a8a0a4c40288070e4e1ed448a8f3f20fa4982074c02f010200741c680cd0e6203a40298d450c4e2e2c00981b50e36041a0dac627166a184447784e321ca192c0df927881ff1eec2db880081d30084040801d005e375426e812901fe0de407481c1036a2de40d1c3e5255903fe07f8b348253287c1cc89ee81ff19e440f87971c4d03a648a88b881030074010802f071a0b1c3988081020238ec58e40818196044c017838d019a097c0408a35150a287c8ed8a5b12062c9441181c90cf21a1c54e8615156e1a9425d884120cd03361238ed681030d040658731167a020472280cd09c643b45cf8614819b036c0668dc3109102063988b8a804300bc010838d003a020477180e915aa0914089812900aa0b9c0ee87b5031e02ae4b980ab03ca03fc0ef838716fe250c1298b4701b5063e34c820482530e34397861d06f2021c430897303ca03fc204814101b6135c58b872281d302040178021071a0074771824521460a2c1ce81288103008400e802f071a23d456a80619b560c3c6f98cab02062ca40fc4021803a00bc1c68021022a43fc030874d00a201fc19880e116aa03a417381a3010103a687f80e9031e0e0a070c79d10ae0274218874116d600fc25884d708bd018600e802f071a008408a811305f60b9c09c890314b600bc1c6811514d62a3c17d861b0f76027c87f80551372018460d864f22c63be49378c1106fe4ac45b58d630ac203849a38bbe86cb460c03042fd9222208a173c7cd0d51045661d87bb09ca1a74608837d05fa042486d8b6a8043007401090ff005e045451a807f02720efc52d4115803a008487f8441005e045410f879f03ea03940c7c18f0475045600e80210f9a) (ReplayFast.packedGroup 6 0x366c01883390d5244045768329103209aa00ec5e90052098a00cc5d110ce2a1200ac02f002a00645538ad5003a0e340108061005e007400a801900e609148518b330b9e2bec66f8203023d01ce522839d1405008612290e3073a08d200cc02f002a00641c8801d071a017412690e721c237cc25081c108760c140398053034e0a24010906f042e30ac8a54073805e005400c8391003a09d402ed0e3073e4a3a00cc02f002a00641428b8d003a1bd4089825f00ba05dc41180730ef21ef440a86ab17ca0e4c0974073805e00541428b8d003a1bd40bb88230ef220545f28191206a0e4c2308d9714710176017801500320a1400e86f500ba09e40bb877903ba387c6e1813701790176017801500322e3400e845d072647ca00cc015003a00646f1826121ce10245aa8021146a29245478a5b14d62a8441092311745008600a8bcd03b9006600e92e700321b2403991f480330074973801521c61044411867900ba45d200ac015003a00bc1c6801900ee01fc6bc83310042027c0408b55023e01b4050877918a220543278179016a43d43a0925d0fc603a61478648816b2d542ba820314fe207453240a193d60e84501409f803a26146e1806d15de1de40aa408198761a74607873d02ae0df44308ca50212193c5b1407780321aac00e8015088200bc08980810de603a40068077016a0e5c4908a1b1a2a283a03bc01d002a0204006873d00aa00bc1c68077003207bc30c830308e2051c0a48101159a004c56e830704a20d6423a40998c3208bc60e89f909ca089c1288af8810301dc017838d0c3615d400c81630e16044c00e808112a228d45478aa1237629ac0a98ee514fe020c34482fd14e5020e04b8916810301dc017838d0c3615d400c8163022600745aa8081130a020c13140818032058c00e8b5500ee00bc1c6861b0aea020404c8fad023e2fdc7588203088e29fc76d8a4b14c2299425580fa813300745aa8a3114ae2a2c8b58a6717ee1f9c255806d19be0aa407d8a988103027c0f7861d0b72020204bc7bf0a7e25aa041c71d0405020614786dd0c9e32944098767047501de00c86ab002a007401792e700e647d40b184c701d247cc6d88397010101ce59980728033007400a8441005e006403f8d79043e00840b68909209e08ea00cc01d17120054220802f071a044c00c807706c600b4385861b0aea020c5428aa122ba0efc5358d0b1dca03e2041c02f0032110400e8b89002a01dc1c6802d0c3605b4484853f04761efc705920d102a0f941a1402d8222453200cc113003a2e244158015088200bc1c6802d0e7a020c07482df003224241048b2d0cf2042c3cb809706a61c943a280ef0ebe42ec3ca82e102d62e543f740979b6a455a041c01d005a005439e802f071a36ac2048823104219e43cb805d21e61c8a02ec01d005e0e346d5840910420d4c024cc6122ad00b62f2800c804301fc96c83a104690056220801d005e097c00a86ab00ba008409480a116a2468c016877918a213b440a866d0cd60fb407e8ee50f320a9c3eb87dd11b21e8c2d6402d96a204a48d1877918a22054336866b0dda12ac04c802c8043017400a86ab04be110400e8113019600840978a35143e476c5478aa114b646ec5358823234e1a243498ab71d5e25c418a88a5108a01245e04021803a032c010805d002a025c4a88a35143e476c54789031542296c1a4882322da3abc5a080830ba21c747698c21231e0c2c317828307a20b1465f412f803a00bc16d80b596aa02d47588ee50bba3eb45fb82c9054e22bc1d1841d18ba1c2442f8a4b14c206a425587790dda32fa05aca57151612ac3f3806d17ee0f3204bc01d01960174010801504be0b6c04b81910bba020c17c918717ee0fbc55b40978196007412f82db0226008400a894904c62fdc0418521230d020e34b80cb025e19c453b405d8042007487384090e8e0174547890314b645b40ab8ad301f5017609f802f071a008400e80150e8e017404190e70862440c83680b516aa097c16d80e30812025c41186790282177403c8ca5230e19b4290414196aa295c545916b14ce01b43f389a317ee12f445d405da1ce10248818b1700b904fe01080970aea439c204824d06c6005412f8441003a00bc08980cb02c60e8c45588af108e01240a0813f1469050600e82db027f20843cb872d097604fc772830b14fe292c7148a60827f295c7148a8a81430a7c017402180420054355825f003a00bc97391f300d6032c6d88581014202065888bf7010204d65498a871f5a12ac3bc809d8dda2052040c081156e317420e8bf7209a455c42f86e71f6606b44d288b68043005400e802f25ce0084588809d23ea01ce2e780a1152e01cc54740a1a5de2c448d38a7f04062a4c1078a8a813b0d8c12f874f0e4e069404e857510a6028454b8a8f14b637744728e23239e413464981af044102862ba8b111b62020403c91a92542461c33583ac810319642e885dd234101e640e853f0ce619c40c4864c80430d8c12f84410226032c0b183a323ea22bc5998021152e377494a92f28043469c53f808d0406413454940158882020400a801d028a2e243f48b55083a31745a09159229231445629142802b020400e802f002a04a416691a30cc631445a8401994f20e6420a4015803a0284040825f02262e2400a8a8523b6296c4818aa124be))) (q (q (ReplayFast.packedGroup 6 0xfc42e784c1109d04e6335881503061bb42f09309095612942f38273059e2834225880e826f1cc4557411f802a04bc12f811f0c32329432787da825f082c096caed13f2005e00b8d770a7223ca095c071076a013c39a80ff0c3a17141b5933f0a3a12544fc8bbd024a357c32241258d2e1912085c01500e2097c61f83bd02160d5408fc329102a32940c18c9922ce4bac3818959177e17840138a5514a60804578410b84162bb448b8b9080e3097c0068071021602d4088c329002a0eec40a809f194a0fcc1f89147243a244c1c9841701221ba48128f21004d02d600a8021015b2bb405a4021802a2bb401080ac821701c407dc0bd06520ad465240ef844a25ea05ec01515da3a4c01080408103005457680b5002a2bb404080ad87c23cbc1ee8b43087a19340e0875b0a821d6433f8b0280e301c4006825f015a0ca46528819228e19b4335921d122628f46698393082e02440139024815b005457680ad016b0acc5e48f9d0f161d8a056c01515da003403883b500423cbc1ee8b43087a06dc32681c10a821652038c00d0372120438c8070810300547ce85c1002a2bb43c585390ffa2e7c3264071801a2c4401080411936329464c8913228e19ac280925b12b2243c4cb4041802a2bb41ee8409086a208c009867919d1008600a83e51f3a205c956878b0c9e0eba006c01507660084020807112a2281c5478aa1015a174404081ef156a003450f805514b6240c7698e05231e033c7448eaf028e0a9c30c870914d502060568015004201040388aa107762a1441587f70102287a056c015004201040388a8f140e0ecc1fc80ad03de2ad4006853314b6240c05a84a91c0102d652d8aa11d121aac4a880150c9e02d43948181231e2c1c8dd87671aee186434b8a77056210e205ac77b0b4e13d460a40ad802a0084020807115422a3c503895107660fe4542882b0102355c0068a1f0afe3e4452d8d111a1a3abc591831b0c9e32b2038c021008200542208113015a2ad400680b5008200540568ab5004211041dd807f00e22a2c7d680bd102e204c65287670bb225f40bf899b18cd02f600a8021088201c45458fad00fe0eec33680bd230e37c463c8720817b110400a8021008202b455a866d00e228540068a8b1d5e3eb44fe839714a201fc39e83bb017a20543908e8f024a18943cb8b73150d02f63b3878112fa2a1c106867b084a4b0a038c021008200540568ab5001a01fc0f78071017901fe0c8894880e31f9c2558441002a0eec03f866d00e20ca48c380ef261101c63f384ab088200541dd80710ef220546fa80ef904e1bb2038c7e7088200541dd8a03143601c4549897d0ece20544138df480e312ac11b86e716022d7c7f784bf00e102f63558db1125a283452b8c510ef23eb433685e11a3e292c30c88f6815b008402080150882044c1dd882b0102003404f80ad01f202f407740f9802a0eec49e8a7b228e2a2c40c85ab102e3eb40bd86ba81df110400a83bb0fce03bc4be8767102a03f440c88131bea060c390821d13f503be8a68b110cc601fa056ca5714a24a64628408187660fe4214847702464b32020c0150196020452d890300422a84547895104be0ecc1fc8441077645b407780410ba23b4c325918f019e0d8410b8e231bea402c3858d070efa151c75782a70a6e230c38487a30f9e134464440418196296c54780410e6e2a5c6ee80ad1eca4192077c0150196296c550895104be0ecc1fc8113150a1fac0d0804104f902f632c80150776370c2ab8c510efe1e0449e81508103008406584410226020405ac5570cb2174400a83bb18a217a449e8a51094e05443c08dc281030084065801504be11041dd8081065232948c380fd0cda19ac39083ef059e31e49848a8a8103032c010801501021aac12f84410226010439b8db1162202b48fa85cf15f64bbc66f8c71026a13147fa80e31d2e47cc057836d024a35f2056c3b307f2186434b834704520cec48d82930256183a040c0210196005422083bb013e02040208aef1191020600a83bb0882032c010809f0e7e097c6d8914d005a2c44331881906d224146cd881723e6018c3bc832716162a1a031c6631bee00541dd8a9300c602bc185404187f201044be407f902e204c169801507761e0c25580ac804300541d983f9004201fc5038a8f0102015448180b503de20a45f0893b08f210b44cc8a6b06ca0c4a05aca5b002a0fe4542877701422a740698bf5042e0d840678e050be2174c2ea866500e1028600a83f9005e2bb46889101143d020600a8441077600341b18d9b02722ad4535915d152e38cc613881f104606ac3d884f680ff005401087cd07660fe4089808100aa01fc0f7882917c224ec23c842d13322d54131831280ff1f342208015077601fc04fc329194a4ab407e91472532060c85486e912b22ff43904081802a00841d983f9088200342148ffb02722ad404083fb19c2250c5588f1902590206588801507760ca46528c99102a451c03bcf21030613ba010c01507660fe408980cb0a5a008403b8951151e287c52d8a85120634443bb8d0d005e2a744a28d4d17ea034c3b98d25042e0a0c1b08665136501de12f87cd00ee01fe2a4806080ef4ab41948ca51032451c336866b15661bb2030c01507f22bb455c840914e2208a017c3f91a45008600a80cb07f20ecc29687cd0226) (ReplayFast.packedGroup 6 0x341228a07104619e44108797143e296c00a861900ea182c30784bb09c6038c29a84f906ea02b413280c080eb00548cf811900ea0d1a040ca5b12062a3c0068a4902260d8c09f824f0c96033c040861914d6469c7e786891f3e106472487e4827f00345248c3f021746ec5358c21231e04fa07aca5b001a29240898a850eee370405a931d143e2cec5a0882107ea0b0470240b5801a29245428dc114b6044c00a8363016a00ec8dd8a6b22ba270c7028afb043220da05ac36302260502005c01d001a2a3c0388245140e292408980b502164c7450f8b411046002c1278d610d12230454b901d0dce233c16b8fef01e9002e0068245140e208c33c88210f2e29240858a1f213e171430e895102261fe408c88c114d63e5c09f83d718360f04252800a827f1aac4a880150c9e005c54e8bf518c628ea08cca1f140e00345248015152e467c46780ad12862bb45a380e30f51042e276800d1492044c00a83bb06c603ac0bb8a97237629ac80e86e715f6337c18583151f72203c420804b0232042c7cf80bf0fc90466535895107ae306c05d84a505022174100826e82172a5c80e831b114a225c35580150776193c3378c07030605f454e919308aa3a84175893e816b00740068a8f00e209145248951022600541dd8a851b8202d498e8a1f16762d044108d1107ea0bb446086651392198428089af07ed02d600e8a85001a2a3c52487cd002a03ac54b8487191e042a040c3a90286038c0818f9f14d500760388119027e02043e6801d002a02d40068aa70d561f3400a864f002e0ca440a80fd030619ac0b0870b02da28fc4fe8a1514a2454454483f1082e2ddc15c8067054e0a0c5a087ad118e237435285b10e123ea40d68dbd19b2114a0b6c00d154e00543278017065220540b0866b030603f408981630bc204e49848cd3042e086c0fd816f02da05ac5838417078105be34b8619024a307432489d50c1e1264272917b248104fe3e6801d07520464040800d187e01065aa80150082193c6038329102a060c335813f07ca00541dd85e12612085c16783610e42033c5838a4b14aa469c66f884e82b301040ac810e8083010400a4159802a193c6038329136a459a08cc08100e205640bc800d09da1f3408c865902dd04660068aa70226196416888130be60ca4588873f023228fc4fe8a87142a42e412780af1e2e105c60286c505ae0d3407a4119801a2a9c40b82d302261e0c08c824f07e6164437b8843227e27fc363804b1d5a208208cc2d3002a0eec5208a0b0e4217440578f170c7e05fc0ba868f0bde18ec08c831a82f3056404087cd002a0b440bbc3a9133e36ac081863909a90566040807102b200342768161118205b40b7c813194a1d9c693416d801a2d540b0870b0f9a00543278017065220540c18329001a19ac0b68a3f142a298454483f1196a2eea0b6c00d154e044c0b18cd30572019c4228901009605ac20b809110422d045008ead0f6505ae50c8a0f02d3469c659884e82c7282c0488a4282c300540b080b5816a205a0b0cb11002a0eec32780171ef20ca464c85e11e422054381870112b219b439082b90af2285c0a38a1882b300542768081001a30fc075810f802a043c020c817194a0f945768e930081043e5888363002a193c6038329102a060c335810f02ab326451f8a8715120fc40a3410f8652205464c8b11002a0eec38185e10e0225648d784a50e420ae410088c7021e02fc0a991a719663fc437b84ce82a7299453181478eae265a095c7671a4e0ca205acca507ca02165768f2f1b060f8200bcaed002d02063e681130a9201c4006882f0102052c55380b5060202140a992ac81f7024490e408181f604ac04040eb8e5e051a040c00d105e01c40758aa702960c0439788150102204c0a9d147243a42a4048c6e91026060c00a83bb1cae3534790895900ce0b2439088d51132105c41d8b770a9a02445ee414b816a0ca440c8b6c828f021c0a2c4351bf503ae00a80bd194a4ab41f280eb0e5e021c68c816081d700548a3800d162203ac08f8451026e0fc48a185010b9e4be46794137851627da08fc6b9147903ae1d48dab01d6172c9484071801a044c12f8071026e25445248a8f023e17440a28a5b120630848c785ed049e051c142931d143e3f3c4108b4107822e9c1ae41478ba21b241aa8a6b0d122f120a2c015023e04dc03883b5001a013c1de87350c3a17140b4836b028a4cfc28e807b092a2a746b08bbd0ade3f0c18f8232823f04dc0068a4900e20ed40898a85023e2c94204931d082e330c2fa8290823f04dc5428071001a047c98e8b24826f01c4095c7cd003b196408985d1003901c6006801500e225445248a8f02561aac0978a9d268e051452d890317ea1c043b98147263a404454b8137237629ac610918f1475051e00a812f187e0d542d94145801a0ef407f931d22c904ae0068a4912a2044c00a83bb150a04ac52d8dc1028a0a1498e8a1f167620845a083f5160e0bb42ae902b0cca0fdc4e441458256044c1b1835502830a446478a9682572a140068a49002a044c08f8285263a287c688883b1a1a2cec4108b4104f219e41fa919305da2bb4650411f950a003452487cd06aa06e454b810ba2ba208c20c803c80e301c4085812b002a04bc194825f001a047c40a80fd194a04dc09c813f947e2a245288a611966)) (q (ReplayFast.packedGroup 6 0x640128a1f001a0a140058aa11492044c98e902d18ea20843e884568077097c006800b004a00641428a8f143e2a845248113002a4c74816857f161620845a08a970f2e00ec0248a6b19662d3c18a82d71112224443f8f97047e076c602898d08a5012600a800b001a009400c8285154215fc98e8b0b152e20843cb803b151e33fc52d80f5068e2c1c1ff80a680771d9c0408b470166061482387a880330ea40128019007629bc535403b804a002c1d48aa11b5610245858075152d00660128a8f00320d8c0058aa1001a2924089803b14d646ec57d857f205a32cc18a82d7108a22444718049048a281c99c832518a645847cc8241009630046108b07030219ba024c3a9002a097c0778049049a05140fb8d3905b9012600c8363004a002c6ee8a9719262ba40fe823c80770ea400580251542005461f803b133e36ac31c8a851bba272c60185cb14b500660058025154200345248951002a0eec54780490ba200641228a07215a0c94816824f0616151c32d8f9b1842102413885f514d50066012800b003229ac34488e50a0e208a00cc025001a002c54786c91bc606e400c8db0809300940059179151e2a840068a4912a2044c0248245140e0c94816807314d646ec8d38cb3062a0c2c4228547231e12ac37f892a80e700941d48015187e00ec38380b4809300940058a8f06c62a840068a4912a2097c0248a6b2376469c659902d062a0c2c4488547231e240c37c8261101e377454b848b192501261d480250016005401d8dab152e10248e74025804a370c024802480871eb40cc40258086009404d800d16aa1de43c08a3f14c2114408840438136002c006804301122d545538113148a280c50d908b14ce45ac545807325ba337c8158451213e0cb47f781fa81130054067814500160204012c0730086022459985cf102a469c7ca8fad19be0364044800d0b9e337c7d688151f2a469c01286ab002a0eec51f89f50e423a241908e8f0fba1e9447e4089813600345308a391262428c4fb8c51064a19ac3368cd31846314c81687a315821c3c04440738086009404d86ab001a002c0898a45140601cc4a48a6710264b7440a866d07e2469c0cc82d50e1e32cc18c80c08087040c12f810b01e2010c59985cf102a469c7ca8fad19be036402185cf001a337c7d688151f2a469c01286ab002a0eec51f8a0b0e421bb475782cb0956022a021c0cf0e16026c0068a61147224c45078393082e204c62a866b008620546698821111e1bb415c811906dd03c60858103019e097c385809b001a002c52289491436422c37a8a67151632d44118c5525ba205434883f105721bb4427882101e2046625280348217040c04d800d02161de43c0893d147e298450a8393082e3154088d02d0331042e00a800b019e02040cd80250206026c355800d022629144a48a1b21161bd4533916b151631543c2859115fa21ec0ed92648207033c00a83b504be0094006800b0d96439c2048433086a020440a88130c9e060c6bb83ef1041035e0c18a8b14ae19ac1c240cf81ae026c00591f5166600340058fad019e20547ca85cf23d2469c66f80d9a05a2afa06bc0cf013600340058a4512922a4c533881507e20fcc65986f71515033e04d800d001647d459985cf23d2469c2288cb3018a1e048168afc818b2a2c549878510a1030643f92b6814f033c48d409b814e204c32c809a814f026c024c00b0cb217448bc873f0226155c3bc877f0f0224f402488168137009430c800b001a005461f869701363b243058ced159a138c08080130a6a45ec156835b044a1cf4426409b802a0034005802500e2204c0058025187e47cc006882d0d2e005430c864f024a275436f86db03d643a42af85891f3a01ec00982a307b644c4182809b014e47fc8aa40a799d6089c197409b876a08a482f40718ece45e41a382ab07fe04ea012c0d700e2204c038800b001a03048a39259243a00948a1881516663abc04d822b0d020fc4053409b996a2ccc0624025a28e002c92c864f00e2003400a80c1004a036440a85f707ca42a4591809b05621f0473a884d2262386439e40d98c9e01c400a80c1004a097c13c81111646205415887c107ca1814697816707c101c60058015004a1d9c8bc807d010200440cd81650f1e01c459186a302022e1c990864d0cea14e47ce867717920362038c0c1001a047c6268df700e2283a060c0c101af174432c800b002a370c40b899100f9030600a8025028a003403a800b00fe020440a881324b2450c0c18819147a302481683f119e502063b389a122f101d61d48015133e36ac08186390549012608985eb02fe019c15c88d510ca1f0c06b402580160034012914d23ea31348f4402580921964005800d022645348f4867d0462208c3098557120a370c01284190f0218c2024c00b0be6003400a914d23d2198c8d48817120a0f944098df70ece01c48f9899f061e012412c8213027501c60898393082e20841fa82ec80930ed412f800b001a45348f48663102e0fcc0dc8dab061e36c420488ef026a0124410406594c62a442e78afb00c90076228824f1b863d0c16985d10cb205cc00a83bb083244fc78b8550801700340898071003a29245038a8f048a002c02a890301ea020498e8a1f1682208403a824f0ba2192c7e7918f07820ccc8ee407594b600345038a490216) (ReplayFast.packedGroup 6 0x4c1568fa2806b0074016800b00060ca440a8ca5088200541dd809f1226451c3cf8d7901f500b60018329102a32940c180fd002a0fe422083bb0e620ec406680250cd61c8415f849702ca059c48a8723056e1c9427089cb1f4500a61d28114803b1cfc00d8060803305943979093221a45ec26b8166802f318c3904003802a0eec00b83291932006400191871026060c58889590e023c841538721050623348359195254200742a6841b08322b7c58f8a988033005c1948dc30031007600e860315210066014802d0032058408784ed02b1006600b83291026244c8a38bf5003100a600b8329005a204c64c80291e42006400b8329001600a4409864f19321a5c6828bbf14aa40fc4bc401996220ca440a801907e2204c64c8913028e1402016c0170882012a014cc9906522a1c544915f1b22339a00cca3f1622326419480150776204c03b8814802f1cfc00d800b002e006401491f5162200b456a90e3006a1aac005928f00324bbc588805b152627fc70e85591105016e977901d00b6334c0cc402d802e00a48fa8441005a005401d80730c9e35da02dce3313fa2a2c8ab832513522162014c00b002e005400c8b1100522b5401a83470d2e01c41ff82ab1026193c09d8b23024a01a46754029802e006458880150e7e00ec591864f102e204c3b3805b00520d1a02dc00b10260b4c00a83f908824a3c415914d08f607c41b491f300c6314475788a9116a2a1c1c0858a806b438c005928f229a075c6e08c7d169a112480e902d152500a64e883fa802f1cfc00d801515da00a400b803513f100a60308028806b0ffc5e94029817a052a00ec24f0ded006e2e88659002a0eec01288170bd20fcc1f880291fba204c2ad806705aa235443b8fb1090a363200cc25f003600641948c99003a1f3400190e3230e204c38183f307e219ac01382010bc2203a00ec01919320ca400d825f001620545888ca50306012c32c866b07e2019c46a8155003a1c0425287030db214a40ff8026803b006c00c8329006a007440a825f1622012c1f88ca50cd632640aa8153054232cc032403580323264194801b04be204c40a8f790306178402d89590e062dd4407401d80320ca40058015074e18e40fb8013102a0f94652864f0cb223bc32286490a76032467b81668033006c12f800b003a2c4400c928f23ea01742e792ef00e61964335806b23e603b49bd8e3721c601d440a83f105720a0c4448515006a35042648a8680eb002c94788111966105c31b80c480e74bbc2e78b11002a0eec40988171ce617641698cb315f61c3c0cc8ec3018901ae00a80ef074e193c3318ceb229a19e46bb8c270866092466340198036007439f80150f9a006409780ad00d6008200ccb11002a0eec00c85d10cb23f747a1826d04c611441f885e9102603442ad8835110a019c16a80091fae3dfc46a88771062160c039406b802a04bc05e401d8e7e006c0058015077601ac9478b1100ea01e432c85d11fba00947a188131d36162c06883f10ab6019c16a801d106a235443b8b41001214ac7d8407980ea006c0358b11002a01e4409864f0cc62c8c8a682b10d2e18146754079a3e6002c947801500e247a49118417229a1e3c22886870d0a20840eb80c50f9e1aea03ac01b001601ac588928f002a0e9c31c81f7002615d403a86590ba200947a188131d36162c169855b049e0a0c4b480c480eb0e9c0fb8639002603bc0268b2302be059c32784cd102615b4038867680d717cc39f87cd00d601d458886590ba23d0c40982d304c600947ee8e9b08a203442ad888509220ae46108f7f0df2129410388c7069615f438b8a1680eb01ac3e6873f002a0e9c31c81f7002615d45888015077619646e1881705a617440128e9b08a2156c03382d5110a235443b8f7f094a01ce295866880d7005400d8aed025e02b4010804d874e18e47498d090025006e220804b002a00ec005801b08820094030802d1aee0a3c4fc807901ce0fea012c659004a204a00dc4410036012e64c8329002a0eec409866d0cd62c4440a872112b20b145438a8922be4bc2024c8e706821bbc0f689431119006e00d8dc3002a00ec56d8b22807710ac1588fa28037110400d80258ba2196400a83bb102e17a416980290ab6054200dc0150ece00ec00d873f0882097c00583bb005e4a3c8f9806b16220d1c03e878f004a07c47c88c51102e1dfc757831501f21764422804d0ee900ee1fc82290676470a012c07d0f1e07c4031881680370ec41fc863925f634dc2148ffb081e44040fb84cd003615b4591400395162a1c0018a888033002c4ed8a390a1e002c00a83bb13b628fc51c8a411e2e023c284400d8d1e1094411400b804a0064006828500162a8452481130076281c19280492672314c2bd804b14d6287c524931d205a32cc5a78f9b11d6114a025c00d004a29240058aa1064a0a1408985f30096287c524931d205a31d422b404b943e292498e902d1076114c7d486b10e210126012803b140e00340058019050a2a3c550877b0efa4c7400680251492002c550832512a200541dd91151f360fda01dc00d004a006450f8a49007601247ab8a6a809300ec012800d0ba2012412f800b00320a145478a1f15422924089931d049e40b463a883b215a2c2c4108457011a2a1433c8a970f2e0c8c44588931d9235045d640498076)))) (q (q (q (ReplayFast.packedGroup 6 0x27bc5ef8fef0e7e254478b80af001a0c6c0a783570c9e196c25286e519f63f2c52d4025802a0fe4010842904f5008e3e6873f00062a3c542844f0141006e20490e72639005e00a83f900161cc43b583b106823cfc5c98d570dde1cac3dd8d028013061c2a140038036329432c800b0006006c652864f002e461c1f28009002a00b40118035004a275401b8c4b004d00d622080090006005c00d8ca5230e0f94011802d030601fc00a83bb0cd61c8416580350081008e0168022804b244c627813721121f5492c4023802a0094327800b0046275401b87e3004e0a3c12a84330715009e0d9882d0c8a009c36f90e90abe1624288932d0a8900de79780e8805b0054327800b0046303c34b812513aa1cf48748649265a009c0b38021021a4bf456e8ced061a33c44c34027905a127a011c64f122649642fb91468043002c00a9101259a0e94064819680371cfc00d80090016000c00b80230042009c1dc802d102a204c1f2864f002a002c02e8015001619245f686450192004429c87e10f2900b600480210016005c01180270772000c00a8767010200440b28043102e0f946b78d1917920aac6758ab10c9a065457f4027802a000c013881510260f943278037005a207434a8d76805b005468c86a7005a1cf498d403799d62a949488ce0805b00540058d190d4e3cec4d0853f0b1a165c4bb856f0815009e00a80030ece02040088165086a0f741f28043102d008601180150012000c00b83f9007625f43b388130c9e35dc0104025802a0fe400583a50f41008e00180150012002c00b802d0046009440a881307ca193c59187c105623cbc3b2884d17e6190c635873c804b000c00a8071010200dc3c7881702ca13741f28b2b07b9008e00a8003005a008c409864f17622c8a011c003002a020407b80368013016c4ca8003002e016c0128009004e16a412f8ca500fe0ca409c84ed0cd6461c0c1800b072200d4011816280b71cfc00d8015000600cc00b800b00120094013805b102a204c1f2864f19d6017633c8d1925da0f7c02e8d7705623cbc321876480bb450c67a8c730d99016e00a80030066009400b8009004e1d9c040801102ca010c40b83e51ade34641ee82ab19d619340e089f90a72150433f86768087193c6bb878e806708945934027801600541d390e121ce15cc3f1843520da031c013918707ca08441b04027849a005400583a721c2439c21a81f700261f8c2418c2b07be49bc7788e0b1b861932012c009002e000c03f8015077611040188025004e0ca48c38ca50306198c335872105960b3c0198041951237c49218a8a806b461c1678ca50cd6198c0c1832900fe00ce2f089591bea40946f68a991a3e2862013c015001600ec4be87671026193c3318bed1aee302433c91431ab633d2004c25f002e009c01a8033194a16a432c8003194a005c8c3832900fe002460781388067009c01a80170e7e006c0018015001600cc01b881510260f943278b230f82092c15886051e5e44140b340378006002c00a807101021e3c31381650d46205c30783e503820f7201ac25f002e000c03f80150776110401280350652461c65281830cd600243908c0f0596035c1f787d6806b00540018441004a00b601d897d18ca2c8a013c003002a0e9c87090e703ee18e4204801309ca00da010c82b003b0054005803b12fa2fb496886791a323cec6b88823131e323200bc021194a19640108329102a32940c180fd003a1f3400a83bb004e00b4355866b002e0fc4153828311b22254466804300b60174005803500823534694854d0a4d016e02180210652002c07e8ca5102a00b43358183002a0eec00e8027002e2b54194881507e23294335818301fa000c02d805d951205a4530405b89da20541f88283119a0a9c462800b00a200541f2870b0bc2016c3748d4d01221274252816b08be14a426d8d2a80b7002c4f48a0114ca06648d38419063220842298ead023604747f88f8d0bd9010e01083290016000c07e8ca5102a00b4355866b030600541dd801d004e005c1f88283112a0a9c46c864f0f9a303c092851f008227944fe8a8914a2399c2f390d70ede067c222890c8083002c00a83bb261200d4374875115be07fc5e7403593d228046228a54805b0074005802715aa00841948003102a32940c180fd002a0eec4899147001240943748d4d0d9a0244631821b1e421c84153828310d62334016914319661f2c3528afb1a521d2a016d21d0be60a3494c8ab3008e3704093402780420ca40018815194a060c32780fd003a005412f8009004e00d4020802d02720fc40b58a8914c2010c5bb4041874e010201ac7310d2e04944ea932d122a31bc53640278042002c0018ca50652205412f80090cd6060c00e84ed181e12041c8802d07e2008e0118329102a32940c180fd0cd60fc415c88890506002c0b584171682009c4f28a8901263492013c00b012235047ba400983060ca407e8913228e409437482cf1e420a0c01388cd001207fc294401793ea28fc00b8a42805b0074005839100420ca40b18a3e80431cfc00d8003002a1ed498a801d015a04b405e8020803b1104012800b003a00b402880030652205465281830c9e03f42208015077600d44ea866b0e420b2c1678857261227944fe8d7314a1012e00a800b00521a5c3248c8717e629b430a84e501ce) (ReplayFast.packedGroup 6 0x48c48b684f10cbe30643b6801c8017000c547800b13de001c54e8bf512a21f3400d8a0718c6003c14180d5004e1744011400f8f9a00ac0078017000600345248007153a18ac54786a50616207c410869117564c745358aad14b5009e00587cd003601440018a07001e005c003934713de0034524839f151e38bc0e880d5008e048452d80e30e5e303c2e28a6b2376009c7cb918f062e09a4204931d093a1c0c22f876726220e2a015c0030036281c00786ab002e002c4f7800d14920e7c127841b196620844118a6b03aa303c52d401b802e000c0068a49001627bc0038a9d0c562a3c5fa9347073e254400a83bb04be006c5a0882318b600ac185889b050607442d0402b92a2072c0d690271901005e001800d1492002c4f78007153a18ac5478bf5268e254400a83bb152e4bd48c98bd50eae339c8088513035e225c00b8c631d42140c17984ff01aa24fc56c862d0bd5005e001800d1492001c9a38a970eae2a743158ce7202206bc046889325ea144c4518bd717aa464c2458ad700ad003e001800d1492002c4f78007153a18ac5478bf5268e0e7c4a88a8523ce003c6e0894517b6005c503830b0636235c14184af133a38ba00bc00b13de29241cf895104be006c41088230f5a073a007c003151e001c54e9347001a292400589ef073e479c5ed8a85128a3704657801507762a5c8c9808f24e22f5c04682e3113e24fc44c88cb10360a72003c003001627bc0068a49151e25440038aa1205a003c3558017049e17448568bdf06160c6c01b84ed17362f62011c65b0bd5005e00a8003001627bc547800d14920e7c0038017001e1aac550902d12a2008c5038325004a29ac8dd91a719660c2c46f80270a8e314c7cc866f18422f62013c1d11f2a1152012cc0f068e1cf41ff82ab012e1fec4264023802a006c019882110461e5c33c8ceb13f2007e1ff82ab12d619041f04017954229244a88a971bba1b9c5ae8757239e08b402f8409263a30b40e880d506f60482007c003001627bc0068a49000e2a848168015073e2a3c4a88a8523ce32bc6e08f9106160b8c465800f002e102400d8a071b5225bc1f28a5b07ba0f6c670816502ce02541ef9345096225da00bd02d1f22370418d882108a60c8c3e98c56801f2a844a88a9711ca37745b28ddf08261994459801f0919001e39f8003001627bc0068a49073e2a3c4a880150f9a005c35580210ba22f7c00385d7152e29ac3da8dd514b6240c8c78023140e39e473384bb11b21cb400782a68047000c00b801500421744006800b13de001c54b873f14921f342eb8a6b1baa240c8c78a8f14b63084127839f12a2097c00d89370d8e287c5d38f86800f000c00589ef001a29245478017002a00845ef85d1049e1f3439f839f12a20eec373808f0eae26b404682e3062a0c6c40788f11126232c46a802714d6008c503881b000e22841a28417094a26bc3c48f28800f174400380bb017e030c29585eb0c96048431e864f0c2e17146a34023802a00843e6873f04be008c0124027802a0eec0b84025801627bc5248bdf073e254450f931d069632744d7865b0e29008e12f801506c60e9c0fb80ef091618e43938b5f1db2004c25d85bd0c2a167429e8108804304b41ff8084802f1f3400a873f0006002c4f7800d14920e7c54291e7089e37045768017152e008420483dd1f3a100429c815a804320845be86c6802f000c00589ef001a292454291e7169a370439f844f073e2a3c4a880150dce023c01e830b05c60c6c2f9889b1196005c503881b09fe22cc6c7828305fe257a00bca4904be013498e85a0801b000c54780150776003454e80171542452c8b684f10cbe306476d82f5058600760ff884a802f000c0068a9d004e2a3c00e88290042174400b8a071dc22fd46318023004a287a011c0030ba21aac3e6800b13de2a3c4a8834b069a143c2488a6b0cb618243a982a71d16296a00bc829002d008641486ab0f9a000c9a38a9d001627bc5478951002a2bcc0108017143e04a45038fef17ea318c0118c0f0096296c48180d30c9e011c7f5821b0bd2130c46b4023801627bc4a88a6b23763ba4248872902fa0354015401d8006003454e844112a200541dd8a850172000c547800d153a2fd454287cd004e002c4f78951002a008450f8d111a1a251469288d7003a281c63182830cca074c06a832a803b1cc4082400d804e0054001800b13de00ec0118aa1003a00d40108a1f001a3abc28790ad06160c6c53587271d9200de00185d1001627bc54789511206192c8c780d10a8e252a010c01507f200c40104035807625f46bb8c9f13f2025c073401d8006008c00a803b004e0fe454783bb10562a14654897d241a2c8c00e8d111a0d008e013801500760fe4001800b13de1ed40118829010a00b40128009143e095c287827f14d5009e2208003152e00d40138a9d232600dc41480250882000c54b8035004e2a748c98037151e002c649919f045a0ec41a087ed042e034c5748767039900de0018a8f0dce254400a83bb150a1d5c6498ce7202206ec34382d8806b000c5478a970dce254400a83bb154223946ee91cf0e2606bc2c18b5d011e0b6427b4027802a000c1fc800b13de008c4148085004a287c287802714d500b6414803b07f20ec40244027800600544148025143e0fe404285d1151e1b9c407834b0016)) (q (ReplayFast.packedGroup 6 0x354c54d823b1286172406f840506c1006e005879f0001002600083a71dc5001640c800a8003000c0048a69000a24bc001800b151a00040048a69000a19645238a950dce1ebc9758fcf10261e1400d400580062a540008009148e00140118a9b14d232cc719802d192a0c6a016c00b005a3294005800d0cd62cba016c00b0006291c6698a8c8047000c01081308013000c0008a47152a2a340118009140a003400586e70cb24bac80e8e5b007626b4141401b801a1c3c00540098006008c00d800500022a540018a47151a00b401b8a1d24ee20ec347868d16ae0024005403ba602002a01bc617074e11640fb8852804f174451340238016000c00d8005152a2a34373869700422a6c99b8e4712f1006e001800b0002003e5238a8302620392004c31b1b86003400584510b2100160018009000a2814000801b151900260018005140a00045238a3312c6000c0058001148e28cc1f58f430006002c0008a471466002400783eb0152008c3b38fbf117d008e81c800a8037002c0018a4714662cc4001800b001a2a5437392eb14d2407472d866d054e36243498691063500160018a33152a2a343738023143a001482a8a68800b000c0058001000a008c5238a330012006c00783eb004e3efc34b81250c922dc499d40278006171468287350079008e001800b0002001400d800f148e28cc00480231b1219e401d80530c46009c1d3881d0c8a19242a081b30fc6142c01b8337002500ee00185c50e6a00ec01ec9f9228a1e3419e8c1e80770e9c40e86450c9215043f18037002609241c34037874e06f41c488488047000c1d38005152a000400d800f0d56291c51980090be602a402980b1004600dc4fc91450f1a08a419e87970f5e1ec41448b470e2209244c9819b087500de0548697024a22fc324854102ba250a011c00300023e24523401b8016000c523836714650016001800f0002291c5198a95151a1b9c00d8a690b9e238400185cf0226097c1b183bd14b213147198d890d26000c54686e7000a180200dc0030016003c0008a4714660fac30c8f430d2e006c01180278c9e2cc2011c6190fb5006e2e2873506d6013c28e8495177a2ebc322400f800600045238a33026200260018e4718d100060018a8d152a003c00d88290002008c502802700122a6c01b89348013000c5348689187229644148037143a339401d85c507f220a41d98fe925c21bbc526859b0b2600242448ac8806f0fe41d28429156a4b34880847708f213cc0648492804f000c0078a8d003600040118027005b000c005802b8ba21964513402780062a5450283f91ab201440138a9b126a0e9405140278c2e1a7c2e283f9105200ec5ce86e500261b8c52684d903da01ec2b690628047000c1fc8829152a00b413d93371c8e102407380230df62c32011c00300450006001801b001e2a5454686e7146617440138a05005629a43448c3914b200f4000803711c100060018a690d122a542e889ed113a01042fe84cb00863e7c75080008087107c412404180062a545348689151a22742e886e70f5e1ec4407834f00023e7a01bc5c510523fa401b92e0807b000c0a640379aea0e9441480371286064c17280df21ea0d842c98954806f0e9417885630eb900ae0018027001e174400d8a95151a1b9c470800300162a342e88659074a028c01b40278006003c519801b10522a541d88341004e29a43448c390056296466690bf1db20532013c027005500de00188d28057000c54686e700de2b9a013c00b00060d041d88829151a1d24666874f10a6008e6518a588037000c0078a8300360fe4654401b8006002c0078a830ca619f454a8a331ad631740118a590036044c2f28a691c6638342fd8d0b0d59006e0018a830cfa27b400d881e8047000c02c8a8c8037000c0058a330cfa194c54687af00361e143c18823001a487c223401b99de002a007c003152a003c00d80211536007450e8023192e2812011c0030042391c54d83f910522a3454a83b10682088c4d8827b1aae07b4073828f004629a47b28a590e6a07345d48b930c8a19c439540238006002c54686fb26ba1f1200ec02107f220a41d289748037000c0078a95151a1b9c519801b143a01bc00e8a051246000c54a8023192e2a6a011c003083a045c45389ec803b000c00d8a95151a1b9c0118003003a4cdc00d800f152a2a343738acb0d2e20a485f92db0ce20c4200ec0030036003c54a8a8d0dce0074011cc4314d1007641483b10dae0b1c34b8125047219242a0886e803700340018a33001e2a5454686e700362a6c99b8e47003a29a42e78350803b000c54682ef16a5006e1d282fb13720a6c41486d71286011442a837706820c72007c00300162a0c00786630006005c576802f15722cfc5344017994a002a007c00315062a54519800f143a002c0018a8d0dce4bac0578d0b0da20c2c001800b001a2a345fb806d0505003e005800d00062a0c2208663002a000c005800f1506198c65283a5002e069487a87b925ca39b41848d2f12b9003e0018a8d152a003c52c8ca3266e006c534914f1871006e3a781a5002f1edc14c400f800600340058a830cc611040078015a29e0da2007c00b1ad21d3c47781a50b7602dc652400d80062532005c0031545001e65986a48007000c5478015077600345248007153a18ac0058aa12296) (ReplayFast.packedGroup 6 0x1efc2dc8db68033000c003800b002e28141928a8d128e1e5c66840158012000c003800b00262a343bc80188027000c0058007151a1de46e18001000e000c005800d151a004c52c86b71506005c39e935d14661de4502801b14d22fc459b8ee50c9e19ac3368015004e291c4d38d88802b001c0018a33166e005450e402780120e9404190f50c360a1a00dc0070016000c5468a590d6e2a0c00b8a33140a006c523841107d636b41c6838f0736090c4f6401b80060004004800700162a3452c86b715061a5c00b873d00aa4d7450281571072006c01786490c9e31fa00dc009000218640f783b301320522009c01b0026000c003800b00473d4c546401b800e000c00d800a8027000c519801d14d2004c50e800b001a001c65a8786802700241d2801f010643d430d874124ba1d343f1828f002619342a0803e803f001c001800b151a1de48be401d800e002c0048003151a1de4607917c802f002c00b800f1b85005e00380090006002c546801714b2007435b8a83006a0084011927710420024005800700062a3435b8a8300661e5c0138a690d2e0d1c00f8cea804f00240018033151a2fc43278b1b19d5008e00480031eda439a010c0830011007600180171466000c9ae8003000e002c546800f04be3eb45fb809c802f00240018483002e49dc41080090006120c00b8a4711b629a450e8a8d00160034003845119a63eb465a8d948037291c54691991465005e00480030016003c00b8019806a45f200bc0030012120c50e88db14662adc003800314d21e8c00ac0070016003465a8202801f001c00580030ef22a32004c00100064612003c00100062a7a000c003001e291c0048a1d000e00047ab8a688003002c00386591026002c0018001000e196499b8dd5004d003e005800f0006002c00093370f6a1d9c2208017105234849ae8014802f000c005800d0012287400386590ba22a0c33e863e801300240038dc30015002600580030012291c0009337126e04c4095935d0016005680a80068013002c004800f9b86001a004c00b0006000499b879d26ba001c32c80230006000499b879d14b22a34003802900b22a0a003c003003a29a400b89ed0012287400a8391148e003c546924d1466008454d800700310026001801b15ca000c00a8a47003a29a4659801b15362a34004890d0033002c0068cd308a203cc14140098006002c0068409002a291c0008009003600b4519933715362a34669881501e61c3c1f285750ff60f7448384f300320954009402d90d2002a00dc00300160054523800f003a00040108635146600dc00087b50eba2c647788cdb00350076001800f0002303c52c8697002a291c546802d0037000c005802114660fac81c800b00021ed40f985390a7e1d9c3af84211f7e192200bc0030016003c00a8a470002006c534801d24ee005c3da8021146600e414a80370ebd00e60058003148e28cc1f5806f0791005e001800b148e2a3454d80170cd619b4669800d000e0a0a01bc76720710076001801b003a003c00a8ae500020ea43da89370042063c02a80aa803b000c00d800f002a291c546801d006e2a6c00b8003001629a4335866d000600340058a47000e334c14140078006291c00389b6806f000c00080ff0c3a171452380211a4e28cc4a182f71b11007600180010e5e18741d480eb10c2021c51981e5036a31a426b8be88037000c0078015151a00044608c3f0c324d7460e8ced09ca138c0808e3b0a6a2be438f801b15364cdc6a6401b8002245401091f7055e10dc052400f8016000c00780158006006c00a801d14d200dc4f6803900a600ec502803d00422b9201ec003143a0e5466b403b9052000439883b10682119c99f880513f2215448a4039800600dc00e8a690b9e005400d800112a63a0401c805110ae2bcc4704039802a00044a98037003a1e9c85f81cd080624545d98854806f002c001801d002a20a400083b301ba00dc02a831317c2101485d85c30ce2458c34d86b506ee0ff201bc3b30b8a4b8401c8b5b051d007600180150002182452c8a8d00364d7400e802d95364cdc829401d800600b45028001003a182452c86970f6a07cc29f85410a7242ec017864913f20cfc3c687ab179645c400986cf020e33b2017c00313da2fcc30a84bb1cf100b60008609003a014c34b88290e620ec41a08467267e201c40289f9122a079c359401d8d2e20a41d981ef0c32472c36f85c313f242ec19f9090802b000c0058a830cc600549ae801d0047306c534401d8006002c00a80230c4e27b49ae801b143a2a3400e8a05072a354c54d802f0a2e28ca011c00300162a0c00a935d0046253c53440238016000c1d9801526ba2a34000801d00aa354c54d87b500461cb4882802d006e33040f48607027900de00087b512862b243af853909e61f1a016c0010f6a037c1af80db1592085429c87c6804700043da83b300361d143b2875f0a72250c3c690bb01be30f41b0401d8016000c5418015000234cc40c40158006006c50e801513da344c005800300022a0c3318dd519490056001800d001600043978a830cc6110412e80148037000c00083a5003620a400e829b022a26e417d90ff0e9a0c740288ccd06ee0384572401b8006002c54680011506006c9ae80231aa62a6c82788748047002c001801b26ba0e94546800121fe))) (q (q (ReplayFast.packedGroup 3 0x41d28015214a094c2148ffb07f200c4966910112ea048c279816710562f1c7e38360802b003c0058dc3000628cc00a80031b32001a00ac003000e004c546801d1989004e0088003153500460058003002200540154011800200240018007002a29640098a8d002e281400d8035148e009400c8a6908122fc432780211eda0e3c6bb8dad07ca004200dc003000e002c00a8a59158e2a3200ac0070016000c0118003000e004c00b8a05002a291c00f80190812006c1c78dad07ca00441478d6f05560acc4fc8cea802300243e08009000200441588f2f1a5e1d940b3853900d21e5200dc003001210cc7b6828f09b6) (ReplayFast.packedGroup 2 0x24000801107f200641148225042227e40b38b6309ae0c347534019801200441d880cb0e660fe49a18361051e03243268ab9026614ec0734017800e000c00980151ba2287200ac001002200240018015148e23b400b8a051786439a00bc0010022001c0098003151a23b43b44015801e002c6e180090022)) (q (ReplayFast.packedGroup 1 0x2c00780171d022a342208005140a4bac381821d0006004c00880010016003454688330362461a002c00f0006004c0038017146600145418a8d198a) (ReplayFast.packedGroup 0 0x7800b1b86000c0088001002a23b44db80110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473922 : (runProg 6 (evenMask 217) (s2473922,get4 s2473922 0) p2473922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h26 h42 h44 h52 h58 h59 h61 h63 h64 h90 h122 h127 h188 h191
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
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
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2473922 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2908,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z800 1),Z4043,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u90 Z1513 90),(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z287 7),Z3473,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z989,Z4143,Z989,Z989⟩,Z1640,(R u63 Z2388 63)⟩,⟨⟨Z507,Z3825,Z507,Z507⟩,(R u71 Z1139 71),Z1828,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),(R Z3965 u114 114),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1369 u89 89),(R u7 Z1974 7),Z2768⟩⟩,⟨⟨⟨Z35,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z35,Z35⟩,⟨(R Z870 u26 26),Z4077,(R Z870 u26 26),(R Z870 u26 26)⟩,(R u63 Z1550 63),(R (R Z2272 u106 106) u124 124)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3553,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),(R Z4163 u126 126),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1696,Z2419⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3909,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1176,Z1860,Z2639⟩,⟨⟨(R u7 Z694 7),Z3985,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1395,Z2016,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z4096,Z924,Z924⟩,Z1587,Z2311⟩,⟨⟨(R u1 Z383 1),Z3641,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1060 6),Z1751,Z2464⟩,⟨⟨Z576,Z3927,Z576,Z576⟩,Z1207,Z1895,Z2701⟩,⟨⟨(R u71 Z729 71),Z4003,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1431,Z2049,Z2845⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3390,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,(R Z4125 u114 114),Z952,Z952⟩,Z1619,(R u42 Z2340 42)⟩,⟨⟨(R Z469 u106 106),Z3743,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u70 Z1099 70),Z1784,Z2485⟩,⟨⟨Z618,Z3945,Z618,Z618⟩,(R u90 (R Z1316 u89 89) 90),(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨Z768,Z4023,Z768,Z768⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2122 42),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2926 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z808 1),Z4063,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1534,Z2214⟩,⟨⟨(R u7 Z295 7),Z3491,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,(R Z4148 u114 114),Z998,Z998⟩,(R u1 Z1650 1),(R u63 Z2394 63)⟩,⟨⟨Z516,Z3895,Z516,Z516⟩,(R u71 Z1148 71),Z1835,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3969,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1373 u123 123),(R u71 Z1988 71),Z2777⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3310,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u90 Z882 90),Z4082,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1561,Z2276⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3560,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1037,Z1705,(R Z2434 u127 127)⟩,⟨⟨Z554,Z3913,Z554,Z554⟩,Z1186,(R Z1874 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3989,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u90 Z1404 90),Z2025,Z2819⟩⟩,⟨⟨⟨Z162,Z3359,Z162,Z162⟩,⟨Z929,(R Z4100 u126 126),Z929,Z929⟩,Z1599,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3647,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1069 6),Z1760,Z2469⟩,⟨⟨Z580,Z3931,Z580,Z580⟩,(R u57 Z1229 57),(R Z1903 u69 69),Z2713⟩,⟨⟨Z739,Z4007,Z739,Z739⟩,(R (R Z1450 u61 61) u157 157),Z2060,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3422,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,(R Z4129 u124 124),Z963,Z963⟩,Z1623,Z2345⟩,⟨⟨Z480,Z3752,Z480,Z480⟩,Z1110,Z1795,(R u57 Z2493 57)⟩,⟨⟨(R Z627 u69 69),Z3951,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1334,(R u70 Z1946 70),Z2754⟩,⟨⟨Z777,Z4027,Z777,Z777⟩,Z1484,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3178,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z4068,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1538 63),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 Z302 71),Z3501,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z4153,Z1002,Z1002⟩,(R u1 Z1658 1),(R u63 Z2399 63)⟩,⟨⟨Z526,Z3899,Z526,Z526⟩,(R u71 Z1155 71),Z1842,Z2613⟩,⟨⟨(R u70 Z673 70),(R Z3973 u124 124),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1381,(R u71 Z1997 71),(R (R Z2801 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z4086,Z902,Z902⟩,Z1566,Z2287⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3598,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1045,Z1720,Z2444⟩,⟨⟨Z558,Z3919,Z558,Z558⟩,Z1191,Z1880,Z2680⟩,⟨⟨(R Z709 u143 143),Z3995,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u90 Z1412 90),Z2035,(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z188,Z3376,Z188,Z188⟩,⟨Z937,(R Z4106 u114 114),Z937,Z937⟩,(R (R Z1611 u64 64) u160 160),(R u42 Z2330 42)⟩,⟨⟨(R u42 Z425 42),Z3665,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u6 Z1076 6),Z1772,Z2473⟩,⟨⟨(R Z602 u5 5),(R Z3935 u126 126),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1235 57),(R u6 Z1915 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z751,(R Z4011 u126 126),Z751,Z751⟩,(R (R Z1454 u61 61) u157 157),(R u57 (R u42 Z2070 42) 57),Z2863⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3441,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4134,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1630,Z2357⟩,⟨⟨Z493,Z3810,Z493,Z493⟩,(R u7 Z1120 7),Z1806,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z635 6),Z3955,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1951 70),Z2759⟩,⟨⟨Z786,Z4033,Z786,Z786⟩,Z1496,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z846,Z4072,Z846,Z846⟩,(R u63 Z1543 63),Z2256⟩,⟨⟨(R u71 Z310 71),Z3524,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4158,Z1019,Z1019⟩,(R u65 Z1679 65),Z2410⟩,⟨⟨Z530,Z3903,Z530,Z530⟩,Z1168,Z1849,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z682,Z3979,Z682,Z682⟩,Z1385,(R u71 Z2003 71),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z4092,Z913,Z913⟩,(R Z1583 u127 127),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u1 Z373 1),Z3613,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1054 u69 69),(R (R Z1745 u106 106) u114 114),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z568,Z3923,Z568,Z568⟩,Z1198,Z1886,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u71 Z721 71),Z3999,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1426 u124 124),Z2042,Z2836⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3384,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,(R Z4110 u124 124),Z947,Z947⟩,Z1615,(R u42 Z2335 42)⟩,⟨⟨Z448,Z3690,Z448,Z448⟩,(R u70 Z1091 70),Z1777,Z2479⟩,⟨⟨Z610,Z3941,Z610,Z610⟩,(R u90 Z1312 90),(R u6 Z1923 6),Z2736⟩,⟨⟨Z760,Z4018,Z760,Z760⟩,Z1468,(R u57 Z2078 57),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3469,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,(R Z4138 u126 126),Z981,Z981⟩,Z1636,Z2382⟩,⟨⟨Z501,Z3818,Z501,Z501⟩,(R u7 Z1127 7),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2547⟩,⟨⟨(R u6 Z644 6),Z3961,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1353,(R u7 Z1967 7),Z2764⟩,⟨⟨Z791,Z4039,Z791,Z791⟩,(R u90 Z1508 90),Z2185,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2909,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z802 1),Z4044,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u90 Z1518 90),(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z292 7),Z3475,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z990,(R Z4144 u124 124),Z990,Z990⟩,(R u1 Z1644 1),Z2389⟩,⟨⟨Z510,Z3854,Z510,Z510⟩,(R u71 Z1142 71),Z1831,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),(R Z3966 u114 114),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1976 7),Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z4078,Z872,Z872⟩,(R u63 Z1552 63),(R (R Z2273 u106 106) u124 124)⟩,⟨⟨Z315,Z3555,Z315,Z315⟩,⟨Z1032,(R (R Z4165 u124 124) u126 126),Z1032,Z1032⟩,(R u42 Z1698 42),Z2421⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3910,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1178,Z1863,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3986,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1396 u26 26),Z2019,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z4097,Z925,Z925⟩,Z1589,Z2317⟩,⟨⟨(R u1 Z385 1),Z3642,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1063 6),Z1752,Z2466⟩,⟨⟨Z577,Z3928,Z577,Z577⟩,Z1210,(R Z1900 u69 69),Z2703⟩,⟨⟨(R u71 Z730 71),Z4004,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1433,Z2051,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3412,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z953,Z4126,Z953,Z953⟩,Z1620,(R u42 Z2341 42)⟩,⟨⟨Z474,Z3746,Z474,Z474⟩,(R u70 Z1102 70),Z1786,Z2486⟩,⟨⟨Z619,Z3946,Z619,Z619⟩,Z1322,(R u70 Z1940 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z771,Z4024,Z771,Z771⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2124 42),Z2888⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2927 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z809 1),Z4064,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1535,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 Z296 7),Z3495,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,(R Z4149 u114 114),Z999,Z999⟩,(R u1 Z1653 1),Z2395⟩,⟨⟨Z519,Z3896,Z519,Z519⟩,(R u71 Z1150 71),Z1837,Z2594⟩,⟨⟨(R u70 Z667 70),Z3970,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1991 71),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3311 u124 124) u126 126) u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z894 u114 114),(R Z4083 u114 114),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1562,Z2277⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3581,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1039,(R u42 Z1707 42),Z2435⟩,⟨⟨Z555,Z3914,Z555,Z555⟩,Z1187,(R Z1875 u5 5),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3990,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1406,Z2028,(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z163,Z3372,Z163,Z163⟩,⟨Z931,Z4103,Z931,Z931⟩,Z1601,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3651,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1071 6),Z1763,Z2470⟩,⟨⟨Z590,Z3932,Z590,Z590⟩,(R u57 Z1231 57),Z1905,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z745,Z4008,Z745,Z745⟩,(R (R Z1451 u61 61) u157 157),Z2061,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z972 u148 148),(R Z4130 u126 126),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1627,(R u42 Z2346 42)⟩,⟨⟨Z481,Z3753,Z481,Z481⟩,(R u7 Z1113 7),Z1798,(R u57 Z2496 57)⟩,⟨⟨(R Z628 u69 69),Z3952,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1336,(R u70 Z1947 70),Z2755⟩,⟨⟨Z778,Z4028,Z778,Z778⟩,Z1485,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z4069,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1539,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z303 71),Z3505,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z4154,Z1003,Z1003⟩,(R Z1661 u161 161),(R u63 Z2401 63)⟩,⟨⟨Z527,Z3900,Z527,Z527⟩,(R u71 Z1156 71),Z1846,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),(R Z3974 u124 124),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1382,(R u71 Z1999 71),(R (R Z2804 u114 114) u126 126)⟩⟩,⟨⟨⟨Z88,Z3318,Z88,Z88⟩,⟨Z903,(R Z4087 u124 124),Z903,Z903⟩,Z1571,Z2289⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3602,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1048,(R Z1742 u114 114),Z2450⟩,⟨⟨Z560,Z3920,Z560,Z560⟩,Z1193,Z1881,Z2683⟩,⟨⟨(R u71 Z714 71),Z3996,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u90 Z1413 90),Z2037,Z2829⟩⟩,⟨⟨⟨Z189,Z3378,Z189,Z189⟩,⟨Z939,Z4107,Z939,Z939⟩,(R (R Z1612 u64 64) u160 160),Z2332⟩,⟨⟨(R u42 Z428 42),Z3668,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u6 Z1077 6),Z1773,Z2474⟩,⟨⟨(R Z605 u5 5),(R Z3936 u126 126),(R Z605 u5 5),(R Z605 u5 5)⟩,(R Z1237 u26 26),(R u6 Z1918 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z752,(R Z4012 u126 126),Z752,Z752⟩,Z1456,(R u57 (R u42 Z2072 42) 57),Z2869⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3443,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4135,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1631,Z2359⟩,⟨⟨Z495,Z3811,Z495,Z495⟩,(R u7 Z1122 7),Z1812,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z638 6),Z3956,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1346 u59 59) u155 155),Z1952,Z2760⟩,⟨⟨Z787,Z4034,Z787,Z787⟩,Z1497,Z2170,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z4073,Z849,Z849⟩,(R u63 Z1544 63),Z2258⟩,⟨⟨(R u71 Z311 71),Z3545,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,(R Z4159 u124 124),Z1022,Z1022⟩,(R (R Z1687 u105 105) u113 113),Z2412⟩,⟨⟨Z532,Z3904,Z532,Z532⟩,Z1170,Z1850,Z2626⟩,⟨⟨Z686,Z3980,Z686,Z686⟩,Z1392,(R u71 Z2004 71),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3322,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z4093,Z916,Z916⟩,(R Z1584 u127 127),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z376 1),Z3632,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1055 u69 69),Z1746,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z569,Z3924,Z569,Z569⟩,Z1200,Z1889,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u71 Z723 71),Z4000,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,Z2043,Z2838⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3385,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z948,(R Z4111 u126 126),Z948,Z948⟩,Z1616,(R u42 Z2336 42)⟩,⟨⟨(R u90 Z450 90),Z3691,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u70 Z1093 70),Z1778,Z2482⟩,⟨⟨Z612,Z3942,Z612,Z612⟩,(R u122 (R u90 Z1313 90) 122),(R u6 Z1924 6),Z2742⟩,⟨⟨Z761,Z4019,Z761,Z761⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2080 57),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3470,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,(R Z4140 u114 114),Z984,Z984⟩,Z1637,Z2383⟩,⟨⟨Z503,Z3820,Z503,Z503⟩,(R u7 Z1129 7),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2548⟩,⟨⟨(R u6 Z647 6),Z3962,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1354,(R u7 Z1968 7),Z2765⟩,⟨⟨Z792,Z4040,Z792,Z792⟩,Z1509,Z2188,Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2910,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),(R Z4045 u124 124),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u90 Z1519 90),Z2203⟩,⟨⟨(R u7 Z293 7),Z3488,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z995,(R Z4145 u126 126),Z995,Z995⟩,(R u1 Z1647 1),(R u63 Z2390 63)⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,(R u71 Z1144 71),Z1832,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z656 u142 142),Z3967,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1977 7),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u90 Z873 90),Z4080,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u63 Z1553 63),(R Z2274 u124 124)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3557,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1034,(R u42 Z1701 42),(R Z2432 u127 127)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3911,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1181,Z1866,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3987,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u90 Z1402 90),Z2022,(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z141,Z3353,Z141,Z141⟩,⟨Z926,Z4098,Z926,Z926⟩,Z1590,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z391 u137 137),Z3644,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1065 6),Z1754,Z2467⟩,⟨⟨Z578,Z3929,Z578,Z578⟩,Z1212,(R Z1901 u69 69),Z2704⟩,⟨⟨(R u71 Z732 71),Z4005,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1439,Z2054,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3415,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z954,Z4127,Z954,Z954⟩,Z1621,(R u42 Z2342 42)⟩,⟨⟨Z477,Z3749,Z477,Z477⟩,(R u70 Z1103 70),Z1789,Z2487⟩,⟨⟨Z622,Z3949,Z622,Z622⟩,Z1328,(R u70 Z1941 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z772,(R Z4025 u114 114),Z772,Z772⟩,Z1481,(R u42 Z2126 42),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2928 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z814 u145 145),Z4065,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1536,(R Z2218 u105 105)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3498,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,(R (R Z4150 u114 114) u124 124),Z1000,Z1000⟩,(R u1 Z1655 1),(R u63 Z2396 63)⟩,⟨⟨Z521,Z3897,Z521,Z521⟩,(R u71 Z1152 71),Z1839,Z2606⟩,⟨⟨(R u70 Z668 70),Z3971,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,(R u71 Z1993 71),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3312 u124 124) u126 126) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z4084,Z898,Z898⟩,Z1563,Z2278⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3582,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1041,(R u42 Z1710 42),Z2437⟩,⟨⟨Z556,Z3915,Z556,Z556⟩,Z1189,(R Z1876 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3991,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1407,Z2033,(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z164,Z3373,Z164,Z164⟩,⟨Z933,Z4104,Z933,Z933⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3661,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u6 Z1073 6),Z1768,Z2471⟩,⟨⟨Z599,(R Z3933 u124 124),Z599,Z599⟩,(R u57 Z1232 57),(R u6 Z1912 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z746,(R Z4009 u124 124),Z746,Z746⟩,(R (R Z1452 u61 61) u157 157),Z2062,Z2859⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3425,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4132,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1628,(R u42 Z2348 42)⟩,⟨⟨Z484,Z3756,Z484,Z484⟩,(R u7 Z1116 7),Z1799,(R u57 Z2497 57)⟩,⟨⟨(R Z630 u69 69),Z3953,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1339,(R u70 Z1949 70),Z2757⟩,⟨⟨Z781,(R Z4029 u124 124),Z781,Z781⟩,Z1490,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z4070 u114 114),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1540,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z308 71),Z3517,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,(R Z4155 u124 124),Z1004,Z1004⟩,(R u65 Z1670 65),Z2404⟩,⟨⟨Z528,Z3901,Z528,Z528⟩,Z1158,Z1847,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z677 70),(R Z3975 u126 126),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1383,(R u71 Z2000 71),(R (R Z2805 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,(R Z4088 u126 126),Z905,Z905⟩,Z1572,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z368,Z3610,Z368,Z368⟩,(R Z1051 u69 69),(R (R Z1743 u106 106) u114 114),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z564,Z3921,Z564,Z564⟩,Z1194,Z1883,Z2692⟩,⟨⟨(R u71 Z717 71),Z3997,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u90 Z1415 90),Z2038,Z2833⟩⟩,⟨⟨⟨Z190,Z3380,Z190,Z190⟩,⟨Z942,Z4108,Z942,Z942⟩,(R (R Z1613 u64 64) u160 160),Z2333⟩,⟨⟨(R u42 Z434 42),Z3670,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u70 Z1086 70),Z1774,Z2475⟩,⟨⟨Z607,Z3939,Z607,Z607⟩,(R u122 (R u90 Z1308 90) 122),(R u6 Z1920 6),Z2729⟩,⟨⟨Z755,Z4015,Z755,Z755⟩,Z1457,(R u57 (R u42 Z2074 42) 57),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z4136,Z978,Z978⟩,Z1634,(R (R Z2380 u106 106) u126 126)⟩,⟨⟨Z496,Z3816,Z496,Z496⟩,(R u7 Z1124 7),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z641 6),Z3959,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1347 u59 59) u155 155),Z1958,Z2761⟩,⟨⟨Z789,Z4035,Z789,Z789⟩,(R Z1502 u26 26),Z2181,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 Z3231 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,(R Z4074 u124 124),Z858,Z858⟩,(R u63 Z1547 63),Z2267⟩,⟨⟨(R u71 Z312 71),Z3546,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),(R Z4160 u126 126),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,Z2413⟩,⟨⟨Z538,Z3905,Z538,Z538⟩,Z1172,Z1851,Z2627⟩,⟨⟨(R u7 Z688 7),Z3981,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1393,Z2005,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3323,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z4094,Z919,Z919⟩,(R Z1585 u127 127),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u1 Z379 1),Z3633,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1056 u69 69),Z1748,Z2462⟩,⟨⟨Z574,(R Z3925 u114 114),Z574,Z574⟩,Z1202,Z1890,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u71 Z726 71),(R Z4001 u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1429,Z2045,Z2839⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3386,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z950,Z4123,Z950,Z950⟩,Z1617,Z2337⟩,⟨⟨(R u90 Z453 90),Z3696,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u70 Z1095 70),Z1780,Z2483⟩,⟨⟨Z613,Z3943,Z613,Z613⟩,(R u122 (R u90 Z1314 90) 122),(R u6 Z1925 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z763,Z4020,Z763,Z763⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2081 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3471,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z4141,Z986,Z986⟩,Z1638,(R u63 Z2385 63)⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,(R u7 Z1130 7),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2551⟩,⟨⟨(R u6 Z648 6),Z3963,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1356,(R u7 Z1971 7),Z2766⟩,⟨⟨(R u1 Z795 1),(R Z4041 u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2911,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),(R Z4046 u126 126),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1531 u126 126),Z2205⟩,⟨⟨(R u7 Z294 7),Z3489,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z996,(R Z4147 u114 114),Z996,Z996⟩,(R u1 Z1649 1),(R u63 Z2392 63)⟩,⟨⟨Z513,Z3868,Z513,Z513⟩,(R u71 Z1146 71),Z1833,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3968,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1978 7),Z2776⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u90 Z876 90),Z4081,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1555,(R (R Z2275 u106 106) u124 124)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3559,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1035,(R u42 Z1704 42),(R Z2433 u127 127)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3912,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1184,Z1869,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z700 7),Z3988,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u90 Z1403 90),Z2023,(R u63 Z2817 63)⟩⟩,⟨⟨⟨Z161,Z3357,Z161,Z161⟩,⟨Z928,(R Z4099 u124 124),Z928,Z928⟩,Z1595,(R Z2324 u105 105)⟩,⟨⟨(R u65 Z396 65),Z3645,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1067 6),Z1758,Z2468⟩,⟨⟨Z579,Z3930,Z579,Z579⟩,Z1213,(R Z1902 u69 69),Z2706⟩,⟨⟨Z735,Z4006,Z735,Z735⟩,Z1440,Z2059,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3417,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z4128,Z957,Z957⟩,Z1622,Z2343⟩,⟨⟨Z478,Z3750,Z478,Z478⟩,Z1105,Z1794,(R u57 Z2490 57)⟩,⟨⟨Z625,Z3950,Z625,Z625⟩,Z1333,(R u70 Z1944 70),Z2753⟩,⟨⟨Z775,Z4026,Z775,Z775⟩,Z1483,(R u42 Z2135 42),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z4067,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1537,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 Z301 71),Z3500,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,(R (R Z4151 u114 114) u126 126),Z1001,Z1001⟩,(R u1 Z1656 1),(R u63 Z2398 63)⟩,⟨⟨Z522,Z3898,Z522,Z522⟩,(R u71 Z1153 71),Z1841,Z2607⟩,⟨⟨(R u70 Z670 70),Z3972,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1380,(R u71 Z1994 71),(R (R Z2800 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3313 u124 124) u126 126) u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z4085,Z900,Z900⟩,Z1565,Z2280⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3586,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1043,Z1716,Z2439⟩,⟨⟨Z557,Z3916,Z557,Z557⟩,Z1190,Z1879,Z2679⟩,⟨⟨(R u7 Z706 7),Z3992,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,Z2034,(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z187,Z3375,Z187,Z187⟩,⟨Z935,Z4105,Z935,Z935⟩,(R (R Z1610 u64 64) u160 160),Z2329⟩,⟨⟨Z421,Z3663,Z421,Z421⟩,(R u6 Z1074 6),Z1769,Z2472⟩,⟨⟨(R Z601 u5 5),(R Z3934 u124 124),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1234 57),(R u6 Z1914 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z749,(R Z4010 u124 124),Z749,Z749⟩,(R (R Z1453 u61 61) u157 157),(R u57 (R u42 Z2067 42) 57),Z2862⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3427,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z975 u52 52) u148 148),(R Z4133 u114 114),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1629,Z2353⟩,⟨⟨Z490,Z3757,Z490,Z490⟩,(R u7 Z1118 7),Z1800,(R u57 Z2499 57)⟩,⟨⟨Z633,Z3954,Z633,Z633⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1950 70),Z2758⟩,⟨⟨Z784,(R Z4030 u126 126),Z784,Z784⟩,Z1491,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z4071,Z845,Z845⟩,(R u63 Z1541 63),Z2254⟩,⟨⟨(R u71 Z309 71),Z3519,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,(R Z4156 u126 126),Z1013,Z1013⟩,(R u65 Z1673 65),Z2409⟩,⟨⟨Z529,Z3902,Z529,Z529⟩,Z1163,Z1848,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),(R Z3976 u126 126),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1384,(R u71 Z2002 71),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z4090,Z907,Z907⟩,(R Z1582 u127 127),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z370 1),Z3611,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1053 u69 69),(R (R Z1744 u106 106) u114 114),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z566,Z3922,Z566,Z566⟩,Z1196,Z1884,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u71 Z720 71),Z3998,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1418,Z2040,Z2835⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3382,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z945,Z4109,Z945,Z945⟩,Z1614,(R u42 Z2334 42)⟩,⟨⟨(R Z442 u26 26),Z3689,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u70 Z1089 70),Z1775,Z2476⟩,⟨⟨Z609,Z3940,Z609,Z609⟩,(R u122 (R u90 Z1310 90) 122),(R u6 Z1921 6),Z2730⟩,⟨⟨Z758,Z4017,Z758,Z758⟩,Z1462,(R u57 Z2076 57),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z980,(R Z4137 u124 124),Z980,Z980⟩,Z1635,(R (R Z2381 u106 106) u126 126)⟩,⟨⟨Z500,Z3817,Z500,Z500⟩,(R u7 Z1126 7),(R (R Z1821 u44 44) u164 164),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z642 6),Z3960,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1965 7),Z2762⟩,⟨⟨Z790,Z4038,Z790,Z790⟩,(R Z1506 u26 26),Z2183,Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z866 u26 26),(R Z4075 u126 126),(R Z866 u26 26),(R Z866 u26 26)⟩,(R u63 Z1549 63),(R (R Z2270 u106 106) u124 124)⟩,⟨⟨(R u71 Z313 71),Z3550,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),(R Z4162 u124 124),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u42 Z1695 42),Z2415⟩,⟨⟨Z541,Z3906,Z541,Z541⟩,Z1174,Z1852,Z2630⟩,⟨⟨(R u7 Z691 7),Z3982,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1394,Z2011,Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3328,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,(R Z4095 u114 114),Z921,Z921⟩,(R Z1586 u127 127),Z2306⟩,⟨⟨(R u1 Z382 1),Z3635,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1057,Z1749,Z2463⟩,⟨⟨Z575,(R Z3926 u114 114),Z575,Z575⟩,Z1204,Z1892,Z2700⟩,⟨⟨(R u71 Z727 71),(R Z4002 u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,Z2048,Z2844⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3388,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z951,Z4124,Z951,Z951⟩,Z1618,Z2339⟩,⟨⟨(R u90 Z459 90),Z3742,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u70 Z1097 70),Z1783,Z2484⟩,⟨⟨Z616,Z3944,Z616,Z616⟩,(R u122 (R u90 Z1315 90) 122),(R u70 Z1935 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z766,Z4022,Z766,Z766⟩,(R Z1478 u125 125),(R u57 Z2083 57),Z2886⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3472,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z987,Z4142,Z987,Z987⟩,Z1639,Z2387⟩,⟨⟨Z506,Z3824,Z506,Z506⟩,(R Z1132 u151 151),Z1827,Z2560⟩,⟨⟨(R u6 Z650 6),Z3964,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1365,(R u7 Z1973 7),Z2767⟩,⟨⟨(R u1 Z798 1),Z4042,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u90 Z1512 90),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473922 ok2473922)
