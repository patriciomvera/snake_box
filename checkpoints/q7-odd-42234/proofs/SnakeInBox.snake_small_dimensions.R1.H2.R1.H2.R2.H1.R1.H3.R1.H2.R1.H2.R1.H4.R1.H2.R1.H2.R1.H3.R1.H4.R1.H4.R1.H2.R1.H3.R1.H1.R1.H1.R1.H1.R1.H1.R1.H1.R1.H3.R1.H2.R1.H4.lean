import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 128657222615126) (lf 127005338443943) (lf 127005338443943)) (lf 125908377182403) (lf 1612345298024710182)) (node (node (lf 1433735) (lf 1105925) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 129207314768067) (lf 15906676941)) (node (node (lf 18143619751945) (lf 15435874311) (lf 18143619751945) (lf 18143619751945)) (lf 1396149973103722518) (lf 186923151433796) (lf 1720444884026638398)) (node (node (lf 14966579351) (lf 126455112319016) (lf 14966579351) (lf 14966579351)) (lf 139101174472861) (lf 69825498701855) (lf 3277089))) (node (node (node (lf 303109) (lf 3506533) (lf 303109) (lf 303109)) (node (lf 6789194545579406164104) (lf 139653010145376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 15638257865)) (node (node (lf 1543675923) (lf 1572997) (lf 1543675923) (lf 1543675923)) (lf 1369121227842879504) (lf 15906513101) (lf 16040943823)) (node (node (lf 10404224882845128286226) (lf 12483436602) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973658265) (lf 123709622509769) (lf 2040001)) (node (node (lf 8265006124671624741008) (lf 138550545711156) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691405471) (lf 8265145767599913156766) (lf 3375413))) (node (node (node (lf 79790579942186610048679940) (lf 3309935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204361715875) (lf 1646665) (lf 61030211084387)) (node (node (lf 29139004497941) (lf 15704563818) (lf 29139004497941) (lf 29139004497941)) (lf 3959840787) (lf 14027448519) (lf 1958065)) (node (node (lf 6241361947) (lf 15436226662) (lf 6241361947) (lf 6241361947)) (lf 105016045559963) (lf 14832853147) (lf 3514795)) (node (node (lf 55528894275619) (lf 14362869846) (lf 55528894275619) (lf 55528894275619)) (lf 106115557105825) (lf 6778806339) (lf 3277117))) (node (node (node (lf 1679505) (lf 3187075) (lf 1679505) (lf 1679505)) (lf 11879686315) (lf 7969930299079227113608) (lf 59930565189709)) (node (node (lf 1237015) (lf 12482723847) (lf 1237015) (lf 1237015)) (lf 103366442524820) (lf 14027448521) (lf 25233924152)) (node (node (lf 2214846487) (lf 123155503644696) (lf 2214846487) (lf 2214846487)) (lf 68723570810909) (lf 123709890977949) (lf 3293455)) (node (node (lf 125906229502117) (lf 136352864600136) (lf 125906229502117) (lf 125906229502117)) (lf 1663171) (lf 1603340847750348836) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487942) (lf 15034171488) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125908377247941) (lf 131407143297191)) (node (node (lf 1695919) (lf 1187845) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 6241755211) (lf 9298226494919463764140)) (node (node (lf 10330428900450345582600) (lf 16643981319) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825639449) (lf 990910679573102740) (lf 2089213)) (node (node (lf 53328528793625) (lf 139649252048936) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808194401697948) (lf 123710025195727) (lf 3309861))) (node (node (node (lf 1351813) (lf 3424615) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123400) (lf 138553766936676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118210990497987) (lf 16712016101)) (node (node (lf 3422740499) (lf 14228168788) (lf 3422740499) (lf 3422740499)) (lf 106114751766697) (lf 8707854109071898132676) (lf 16040911023)) (node (node (lf 102814874558611) (lf 13422960712) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184553) (lf 123709622493337) (lf 3162371)) (node (node (lf 2885984291) (lf 116560715481146) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 1843297) (lf 3506485))) (node (node (node (lf 7379382255801213173892) (lf 3424627) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 1477220814650114056) (lf 13355938164705535475786)) (node (node (lf 83417800140907063963435012) (lf 16912523388) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 29140480991253) (lf 14966972619) (lf 1908945)) (node (node (lf 6241624093) (lf 16644186232) (lf 6241624093) (lf 6241624093)) (lf 104466222637226) (lf 1810525) (lf 3211529)) (node (node (lf 55528894341157) (lf 15436611686) (lf 55528894341157) (lf 55528894341157)) (lf 7121298999747529801888) (lf 6913024035) (lf 3391811))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 8560262142083443753096) (lf 68726792429645)) (node (node (lf 5838659603) (lf 13422362631) (lf 5838659603) (lf 5838659603)) (lf 4228325427) (lf 8265082710607389065360) (lf 68726792364093)) (node (node (lf 4228112411) (lf 136349643374616) (lf 4228112411) (lf 4228112411)) (lf 106115557187757) (lf 139103053766861) (lf 3195157)) (node (node (lf 8412526040113757855876) (lf 14631469140) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55530505150531) (lf 129757943210180) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 89462576903014139050622984) (lf 16644784248) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8412670172896167501956) (lf 127558852591782)) (node (node (lf 270353) (lf 10201636888) (lf 270353) (lf 270353)) (lf 11745452199) (lf 7315529805) (lf 61030076833839)) (node (node (lf 119307817394327) (lf 17046683655) (lf 119307817394327) (lf 119307817394327)) (lf 8120639513) (lf 188022797295638) (lf 2089153)) (node (node (lf 123705863954589) (lf 116560312827956) (lf 123705863954589) (lf 123705863954589)) (lf 4228341791) (lf 122610245099727) (lf 3162411))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 138553901154406) (lf 58827831894059) (lf 58827831894059)) (lf 127008023060679) (lf 136904835899561)) (node (node (lf 1220755) (lf 1785989) (lf 1220755) (lf 1220755)) (lf 434227) (lf 7449747535) (lf 131407411994831)) (node (node (lf 120407194820755) (lf 14362484822) (lf 120407194820755) (lf 120407194820755)) (lf 1116998273120665752) (lf 136904298930329) (lf 3227907)) (node (node (lf 87650737709102135901454371) (lf 125356808634426) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1144019871287689374) (lf 1585320401457348640) (lf 3424567))) (node (node (node (lf 368645) (lf 3252619) (lf 368645) (lf 368645)) (lf 4094009387) (lf 119310502125765) (lf 13355938164155175485482)) (node (node (lf 99516339626131) (lf 1105937) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608782372) (lf 16040845519) (lf 811059)) (node (node (lf 10805813397) (lf 17046839422) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 68725987057741) (lf 3244301)) (node (node (lf 99517145063587) (lf 17047224446) (lf 99517145063587) (lf 99517145063587)) (lf 5033746499) (lf 1876069) (lf 3342661))) (node (node (node (lf 385031) (lf 3539325) (lf 385031) (lf 385031)) (lf 15906349229) (lf 120410416455883) (lf 15906726117)) (node (node (lf 118207768879251) (lf 14362001415) (lf 118207768879251) (lf 118207768879251)) (lf 3825524759) (lf 1745043) (lf 1711436585126035516)) (node (node (lf 6375858207) (lf 102265856147496) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 139103053717661) (lf 3424537)) (node (node (lf 3154452519) (lf 128657088397396) (lf 3154452519) (lf 3154452519)) (lf 55531042054213) (lf 129757741613220) (lf 3424597)))) (node (node (node (node (lf 873787397950718084) (lf 3375461) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724719606218129416) (lf 126458870415456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 47834058006599) (lf 136904835916005)) (node (node (lf 1319057) (lf 12080685108) (lf 1319057) (lf 1319057)) (lf 16040452263) (lf 14027432139) (lf 69826438291503)) (node (node (lf 7969822186296669536392) (lf 11275477032) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279021593) (lf 14430036119) (lf 2072801)) (node (node (lf 123705863938201) (lf 125356405981236) (lf 123705863938201) (lf 123705863938201)) (lf 8523341871) (lf 140202699612319) (lf 3309867))) (node (node (node (lf 1237127) (lf 3342701) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 139653681234026) (lf 102815948431523) (lf 102815948431523)) (lf 127008023109831) (lf 15638012073)) (node (node (lf 29138736029715) (lf 15301910628) (lf 29138736029715) (lf 29138736029715)) (lf 483379) (lf 6375989319) (lf 140203773452495)) (node (node (lf 981871590655615122) (lf 15033573472) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 9150593986187843240088) (lf 3350935)) (node (node (lf 93469629776035) (lf 138550948364346) (lf 93469629776035) (lf 93469629776035)) (lf 12953575613) (lf 15101272225) (lf 3391803))) (node (node (node (lf 630829) (lf 3449251) (lf 630829) (lf 630829)) (lf 7315267629) (lf 128107132035269) (lf 129758144315562)) (node (node (lf 117110136316053) (lf 11274616839) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608667668) (lf 53331750395977) (lf 25233924152)) (node (node (lf 14832607389) (lf 12886147096) (lf 14832607389) (lf 14832607389)) (lf 68723570860085) (lf 12839366271999003951132) (lf 3162383)) (node (node (lf 125906229436579) (lf 123158724870216) (lf 125906229436579) (lf 125906229436579)) (lf 13624713411) (lf 59930162274341) (lf 3342663))) (node (node (node (lf 1302673) (lf 3441023) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 129207314784459) (lf 139104127639781)) (node (node (lf 1253401) (lf 15033171975) (lf 1253401) (lf 1253401)) (lf 4228177943) (lf 1794243) (lf 69826438225983)) (node (node (lf 10671579287) (lf 117659019165736) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 1826911) (lf 3244315)) (node (node (lf 6912532515) (lf 14631485526) (lf 6912532515) (lf 6912532515)) (lf 97926681115943859833552900) (lf 61029808365607) (lf 3359063))))) (node (node (node (node (node (lf 548899) (lf 3277149) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 136353804124246) (lf 127005338427555) (lf 127005338427555)) (lf 117111747322053) (lf 1612349146650951718)) (node (node (lf 1695879) (lf 1089543) (lf 1695879) (lf 1695879)) (lf 7449468971) (lf 981897982156300482) (lf 15906676909)) (node (node (lf 10330428900450345598996) (lf 15436144742) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1396149972701069334) (lf 186923151433748) (lf 17114587327)) (node (node (lf 14966841503) (lf 128654135607336) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 69825364418639) (lf 3424547))) (node (node (node (lf 565253) (lf 3539301) (lf 565253) (lf 565253)) (node (lf 8560118009301034123428) (lf 126459138850916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98530627489893313900199942) (lf 15638257833)) (node (node (lf 1812111379) (lf 13422362629) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 14832738501) (lf 16040943791)) (node (node (lf 1270031589472165906) (lf 1572881) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 136901614280873) (lf 123709622509721) (lf 16711950529)) (node (node (lf 8265006124671490523280) (lf 139650057355316) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200686117051) (lf 9371954918371161194654) (lf 3391797))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167055019) (lf 44535120453701) (lf 61030211084331)) (node (node (lf 46731190542357) (lf 16643981317) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 14966989007) (lf 1941737)) (node (node (lf 4093911069) (lf 15704342545) (lf 4093911069) (lf 4093911069)) (lf 103916399583387) (lf 14967070875) (lf 3547567)) (node (node (lf 29140078370853) (lf 1786048) (lf 29140078370853) (lf 29140078370853)) (lf 12953559217) (lf 6778806307) (lf 3277119))) (node (node (node (lf 1417349) (lf 3219847) (lf 1417349) (lf 1417349)) (lf 11611234469) (lf 8560226109437932765320) (lf 59930565189677)) (node (node (lf 1677910035) (lf 12483354682) (lf 1677910035) (lf 1677910035)) (lf 101167217803412) (lf 14027432137) (lf 16711884985)) (node (node (lf 4228128799) (lf 125354526933016) (lf 4228128799) (lf 4228128799)) (lf 11658617006051033448476) (lf 121510733455565) (lf 3326223)) (node (node (lf 6641602578041397330052) (lf 138551887888456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 130307766132933) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 15302606948) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7822338331541218279556) (lf 130857454854342)) (node (node (lf 927837191354318982) (lf 1089553) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 7315497035) (lf 1957999)) (node (node (lf 88520954929301) (lf 16644104312) (lf 88520954929301) (lf 88520954929301)) (lf 8120639541) (lf 1761367) (lf 17114833089)) (node (node (lf 53328528777241) (lf 102266661453876) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808193998979228) (lf 140202833862875) (lf 3408169))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034107016) (lf 139653278580836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007083520195) (lf 15638241481)) (node (node (lf 10109040946669330530323) (lf 14362001413) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 11879686313) (lf 1695823) (lf 17114718415)) (node (node (lf 120407060603027) (lf 14227767313) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184537) (lf 136903762026697) (lf 3187075)) (node (node (lf 6644080675) (lf 117660227125306) (lf 6644080675) (lf 6644080675)) (lf 140200551866527) (lf 53332690051105) (lf 3522869))) (node (node (node (lf 7379454313395251101828) (lf 3473779) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064430763) (lf 1477224663142154248) (lf 13355938164705535475754)) (node (node (lf 83418980732527781374738436) (lf 17046683653) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538930286629) (lf 16040714443) (lf 1908913)) (node (node (lf 10805813403) (lf 16912449553) (lf 10805813403) (lf 10805813403)) (lf 104466222637210) (lf 53332555767885) (lf 3227913)) (node (node (lf 88253503491431971867082756) (lf 15705047146) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 7181459523) (lf 3490115))) (node (node (node (lf 918828892453732484) (lf 3441021) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685025453) (lf 1663051) (lf 68726792429613)) (node (node (lf 5838725143) (lf 13422878792) (lf 5838725143) (lf 5838725143)) (lf 3825623063) (lf 1761493) (lf 208915598770268)) (node (node (lf 6375596059) (lf 138548666662936) (lf 6375596059) (lf 6375596059)) (lf 106115557187741) (lf 139103053766813) (lf 3277077)) (node (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (lf 55531042021443) (lf 129757943210148) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145828) (lf 16913219708) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 401425) (lf 11274616837) (lf 401425) (lf 401425)) (lf 12819226795) (lf 6241755205) (lf 69826438324303)) (node (node (lf 6789122479188201341064) (lf 17046757502) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 188022327394326) (lf 17114603713)) (node (node (lf 106113677910169) (lf 117659824472116) (lf 106113677910169) (lf 106113677910169)) (lf 8523341883) (lf 140202699612375) (lf 3195179))) (node (node (node (lf 319495) (lf 3178861) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 139653412798566) (lf 58827831861283) (lf 58827831861283)) (lf 118211393151171) (lf 128108474212521)) (node (node (lf 1237139) (lf 15033171973) (lf 1237139) (lf 1237139)) (lf 3959857203) (lf 5302214727) (lf 131407411994799)) (node (node (lf 120409073901723) (lf 1785873) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 136903761928345) (lf 3260675)) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (lf 9371810785588751483038) (lf 12986944728738600452128) (lf 3473719))) (node (node (node (lf 630789) (lf 3375481) (lf 630789) (lf 630789)) (lf 7315234859) (lf 128106595147973) (lf 130307900137643)) (node (node (lf 117110136283283) (lf 1187975) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782356) (lf 8781650092566125297862) (lf 24831082546)) (node (node (lf 12684894365) (lf 92369177608216) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 68725987057693) (lf 3260685)) (node (node (lf 125905424130211) (lf 116561655005256) (lf 125905424130211) (lf 125905424130211)) (lf 6644359235) (lf 59930162520133) (lf 3162439))) (node (node (node (lf 385055) (lf 3359103) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 129206509478091) (lf 16980484331)) (node (node (lf 118208171548823) (lf 14362402902) (lf 118208171548823) (lf 118208171548823)) (lf 4228276263) (lf 1794263) (lf 16980484285)) (node (node (lf 10805829787) (lf 12886278184) (lf 10805829787) (lf 10805829787)) (lf 139100906021045) (lf 9298167940976811344076) (lf 3490073)) (node (node (lf 56628003282983) (lf 136353669906516) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 1062977070777794724) (lf 3473749)))) (node (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 128657893703776) (lf 97318121824421) (lf 97318121824421)) (lf 56630151028807) (lf 128108608659657)) (node (node (lf 1450129) (lf 12482723845) (lf 1450129) (lf 1450129)) (lf 16040583343) (lf 13758980293) (lf 13503516619794991923246)) (node (node (lf 7969822190145161576584) (lf 12080021521) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703145) (lf 999917878962077846) (lf 2072769)) (node (node (lf 123708011454617) (lf 126455917625396) (lf 123708011454617) (lf 123708011454617)) (lf 8523341855) (lf 140202699579599) (lf 3178801))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 138555109113976) (lf 129204227498147) (lf 129204227498147)) (lf 7896134315035445444742) (lf 136904835670185)) (node (node (lf 46730922074131) (lf 15435874309) (lf 46730922074131) (lf 46730922074131)) (lf 417827) (lf 7449731143) (lf 140203773452463)) (node (node (lf 1286173) (lf 15301640209) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 9150562459341049888920) (lf 3416479)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (lf 12953575601) (lf 8302034753247350751392) (lf 3440955))) (node (node (node (lf 9887797121271134814212) (lf 3473785) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094009381) (lf 128107668906181) (lf 130857655943338)) (node (node (lf 117110136348821) (lf 11275395112) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447589) (lf 12396576851988690042896) (lf 25233924152)) (node (node (lf 8117414157133615939732) (lf 116558433779736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860077) (lf 123709890978005) (lf 3211535)) (node (node (lf 99517413531813) (lf 125357748158536) (lf 99517413531813) (lf 99517413531813)) (lf 1614019) (lf 1603340847750594628) (lf 3424585))) (node (node (node (lf 1433745) (lf 3473791) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 120410416439491) (lf 130307900350669)) (node (node (lf 18143619768341) (lf 15033491552) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973103820838) (lf 1794195) (lf 210015244632158)) (node (node (lf 12819095707) (lf 14631108648) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 69825498701911) (lf 3277083)) (node (node (lf 6912598055) (lf 123159664394326) (lf 6912598055) (lf 6912598055)) (lf 112713432342723) (lf 61029808136231) (lf 3408215))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 783718705347707014) (lf 138552827412566) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907840344261) (lf 13208364209366475784230)) (node (node (lf 1433759) (lf 1106053) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 1053955576194228418) (lf 139104127590605)) (node (node (lf 10330428896601853558792) (lf 15704342535) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1515577) (lf 186922681532436) (lf 140203773386943)) (node (node (lf 8191210140627843104918) (lf 136350717116456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 69825364418591) (lf 3195173))) (node (node (node (lf 1122437) (lf 3359079) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 128658162139236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 98531217785703672605851654) (lf 136904835915977)) (node (node (lf 3422724115) (lf 13422862408) (lf 3422724115) (lf 3422724115)) (lf 11879702697) (lf 15906480325) (lf 17114718439)) (node (node (lf 102815008792731) (lf 1573009) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280857) (lf 119311441666201) (lf 1843393)) (node (node (lf 1335331) (lf 12886425658) (lf 1335331) (lf 1335331)) (lf 140200686117039) (lf 9371954918371161129118) (lf 3424565))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167022243) (lf 44535120453641) (lf 59930565173291)) (node (node (lf 46732801155093) (lf 16644087928) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834789) (lf 16040730831) (lf 1941713)) (node (node (lf 4093878293) (lf 15704662122) (lf 4093878293) (lf 4093878293)) (lf 105015911211163) (lf 14698504347) (lf 3383707)) (node (node (lf 55528357437477) (lf 15033958496) (lf 55528357437477) (lf 55528357437477)) (lf 12953559201) (lf 7181492323) (lf 3350935))) (node (node (node (lf 1417373) (lf 3375485) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 8560262138234951729288) (lf 68726792478797)) (node (node (lf 2080579607) (lf 1572871) (lf 2080579607) (lf 2080579607)) (lf 103366241058964) (lf 15101206733) (lf 136904768684216)) (node (node (lf 6375612447) (lf 126454038577176) (lf 6375612447) (lf 6375612447)) (lf 11658900734477227884572) (lf 139103053766869) (lf 3522835)) (node (node (lf 8412490009117514285188) (lf 139651399532616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530236715075) (lf 130307766132901) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 15436824678) (lf 1384489) (lf 1384489)) (lf 8412670170696942895236) (lf 130857454854310)) (node (node (lf 1187857) (lf 1187973) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 5436448837) (lf 69826438324327)) (node (node (lf 84122774184073) (lf 16912449543) (lf 84122774184073) (lf 84122774184073)) (lf 3825541145) (lf 52232641372183) (lf 2089209)) (node (node (lf 10625473221738958618640) (lf 12886376500) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1564735) (lf 123710025195679) (lf 3457321))) (node (node (node (lf 1105927) (lf 3359083) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 128658296356966) (lf 1400875) (lf 1400875)) (lf 118211393167559) (lf 15638241449)) (node (node (lf 10134659219) (lf 14362386518) (lf 10134659219) (lf 10134659219)) (lf 12953460905) (lf 5436465223) (lf 17114718383)) (node (node (lf 120409073885339) (lf 14228267092) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 119311307448473) (lf 3195139)) (node (node (lf 2886000675) (lf 14631256122) (lf 2886000675) (lf 2886000675)) (lf 864796144299262110) (lf 53332555735073) (lf 3359031))) (node (node (node (lf 237585) (lf 3506547) (lf 237585) (lf 237585)) (lf 1417261) (lf 1477224663142137864) (lf 13355938164705535279146)) (node (node (lf 86321931657363) (lf 17046741118) (lf 86321931657363) (lf 86321931657363)) (lf 33538930286613) (lf 14966972615) (lf 15638077617)) (node (node (lf 10537361557) (lf 16912621692) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 68725987057749) (lf 3178765)) (node (node (lf 88255274378863047984037892) (lf 16644571256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 7181459491) (lf 3178821))) (node (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (lf 12684992677) (lf 1486230763086635074) (lf 13429720636300764741676)) (node (node (lf 84023517438318590189256710) (lf 14227767303) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228325415) (lf 1794261) (lf 208915598770236)) (node (node (lf 4228112407) (lf 139648178307096) (lf 4228112407) (lf 4228112407)) (lf 139101174472891) (lf 139103322218709) (lf 3211543)) (node (node (lf 2751782947) (lf 125358553464916) (lf 2751782947) (lf 2751782947)) (lf 46734412161093) (lf 1062977070777794724) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 10920724715757726105608) (lf 17047437438) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 47833655337027) (lf 130857387475110)) (node (node (lf 663569) (lf 11275378728) (lf 663569) (lf 663569)) (lf 16040452267) (lf 7315497029) (lf 69826438324271)) (node (node (lf 7969714099905612644488) (lf 10201735192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119913) (lf 1540282755446259734) (lf 2072825)) (node (node (lf 123705863954585) (lf 14631206964) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705583) (lf 122610245099679) (lf 3244331))) (node (node (node (lf 581639) (lf 3195245) (lf 581639) (lf 581639)) (node (lf 10994520702001000833058) (lf 136355146301546) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 16712016073)) (node (node (lf 1269907) (lf 15033475168) (lf 1269907) (lf 1269907)) (lf 3557187619) (lf 6375989323) (lf 140203773485263)) (node (node (lf 120409073868947) (lf 1786001) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399019) (lf 9150593986187843240136) (lf 3285391)) (node (node (lf 11476967587) (lf 128655343566906) (lf 11476967587) (lf 11476967587)) (lf 1144019871287591070) (lf 1585320401457250336) (lf 3506487))) (node (node (node (lf 368669) (lf 3408249) (lf 368669) (lf 368669)) (lf 3288703013) (lf 128106595147913) (lf 130857723322570)) (node (node (lf 99516339658901) (lf 10200743943) (lf 99516339658901) (lf 99516339658901)) (lf 11363446580124630417428) (lf 1712209) (lf 2039929)) (node (node (lf 12684861589) (lf 98966247473176) (lf 12684861589) (lf 12684861589)) (lf 33539064504365) (lf 68725718556749) (lf 3293453)) (node (node (lf 99517413499043) (lf 117661166649416) (lf 99517413499043) (lf 99517413499043)) (lf 11880144576919061954627) (lf 59930162520101) (lf 3211591))) (node (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (lf 1433647) (lf 120410282221763) (lf 15906726093)) (node (node (lf 963853893275631750) (lf 1785863) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228276247) (lf 1761475) (lf 139104060407996)) (node (node (lf 12819112095) (lf 109962437656616) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 9298167940976811344028) (lf 3162395)) (node (node (lf 6912548903) (lf 138552693194836) (lf 6912548903) (lf 6912548903)) (lf 97926090784102505085681668) (lf 1892455) (lf 3490133)))) (node (node (node (node (lf 73733) (lf 3424613) (lf 73733) (lf 73733)) (node (lf 101716168335525) (lf 136354475212896) (lf 101716168335525) (lf 101716168335525)) (lf 56630687899719) (lf 128108608659625)) (node (node (lf 1712273) (lf 12483338298) (lf 1712273) (lf 1712273)) (lf 8781505959783715651750) (lf 15906480331) (lf 16040943847)) (node (node (lf 7969822190145161560200) (lf 12080783412) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703129) (lf 123709622509781) (lf 16980385985)) (node (node (lf 8264866511433774596240) (lf 128654940913716) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11732696719070832476190) (lf 140202699579551) (lf 3211569))) (node (node (node (lf 1630343) (lf 3211631) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 139654620758136) (lf 129205167038635) (lf 129205167038635)) (lf 8486466154191170060422) (lf 9150634525732254580904)) (node (node (lf 46731190509587) (lf 15436128358) (lf 46731190509587) (lf 46731190509587)) (lf 417811) (lf 7449862223) (lf 1958125)) (node (node (lf 1946378261) (lf 15302008932) (lf 1946378261) (lf 1946378261)) (lf 11584834533905444192282) (lf 122610379350171) (lf 3449251)) (node (node (lf 29139809902627) (lf 13423345736) (lf 29139809902627) (lf 29139809902627)) (lf 12953575585) (lf 6913040483) (lf 3522875))) (node (node (node (lf 1286289) (lf 3506553) (lf 1286289) (lf 1286289)) (lf 7315234853) (lf 128106595131529) (lf 1941613)) (node (node (lf 7822122132367603810436) (lf 12080021511) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996881045) (lf 12396644407632502292496) (lf 25233924152)) (node (node (lf 1302559) (lf 117657945423896) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 123709890977997) (lf 3244303)) (node (node (lf 125905692598437) (lf 126457259802696) (lf 125905692598437) (lf 125905692598437)) (lf 13624729795) (lf 1603340847750594596) (lf 3457353))) (node (node (node (lf 1695889) (lf 3506559) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 129206509461699) (lf 130307900350637)) (node (node (lf 13745439023113) (lf 15301640199) (lf 13745439023113) (lf 13745439023113)) (lf 1396149973103820822) (lf 1744981) (lf 210015244632126)) (node (node (lf 14966579355) (lf 123156577386536) (lf 14966579355) (lf 14966579355)) (lf 139101174472885) (lf 53332690001951) (lf 3178785)) (node (node (lf 96218610196643) (lf 125358687682646) (lf 96218610196643) (lf 96218610196643)) (lf 125907571876035) (lf 1612349146651181126) (lf 3424599))))) (node (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 139652339056726) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125908377215173) (lf 128108608413863)) (node (node (lf 1695903) (lf 139269) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 1679437) (lf 139104127590573)) (node (node (lf 10330428900450345598984) (lf 15704580202) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825639465) (lf 1531274456545656852) (lf 140203706269886)) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (lf 9298023808194401697964) (lf 12913153249393488019486) (lf 3227941))) (node (node (node (lf 1220741) (lf 3408231) (lf 1220741) (lf 1220741)) (node (lf 8560118005452542083208) (lf 136354743648356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 113812943986883) (lf 128108608430249)) (node (node (lf 1812127763) (lf 14227767301) (lf 1812127763) (lf 1812127763)) (lf 12953460911) (lf 15906611405) (lf 16040911055)) (node (node (lf 120407194837147) (lf 13422362641) (lf 120407194837147) (lf 120407194837147)) (lf 106115288604825) (lf 136903762043033) (lf 1144052860462039232)) (node (node (lf 2617548835) (lf 109963645616186) (lf 2617548835) (lf 2617548835)) (lf 140200686117023) (lf 9371954918370892693662) (lf 3473717))) (node (node (node (lf 110512261243017) (lf 3391859) (lf 110512261243017) (lf 110512261243017)) (lf 837765199746654370) (lf 1477224663142154308) (lf 61030076801067)) (node (node (lf 46732801187861) (lf 16912449541) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834773) (lf 13893198023) (lf 1941681)) (node (node (lf 6241361941) (lf 16643981329) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 999920078253801626) (lf 3178761)) (node (node (lf 55528894308389) (lf 15302393956) (lf 55528894308389) (lf 55528894308389)) (lf 12953460897) (lf 6913024067) (lf 3547567))) (node (node (node (lf 1679517) (lf 3391869) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 8560262142083443769480) (lf 68726792478765)) (node (node (lf 5838675991) (lf 1572999) (lf 5838675991) (lf 5838675991)) (lf 846777897163456660) (lf 15101206729) (lf 2072701)) (node (node (lf 2080595991) (lf 128653061865496) (lf 2080595991) (lf 2080595991)) (lf 106115557187765) (lf 121510733455517) (lf 3178773)) (node (node (lf 8412526040113556504708) (lf 117661971955796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734412128323) (lf 128108474179749) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 15705260138) (lf 22542605918217) (lf 22542605918217)) (lf 8412670172895966150788) (lf 1071984270166769830)) (node (node (lf 139273) (lf 10200743941) (lf 139273) (lf 139273)) (lf 16040468655) (lf 6241787981) (lf 61030076833871)) (node (node (lf 119307280507029) (lf 16912539772) (lf 119307280507029) (lf 119307280507029)) (lf 8120639529) (lf 188022797295686) (lf 2089185)) (node (node (lf 10625756950164884652048) (lf 109963242962996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4228341807) (lf 123710025162911) (lf 3522857))) (node (node (node (lf 73735) (lf 3391851) (lf 73735) (lf 73735)) (node (lf 58827026554915) (lf 136354877866086) (lf 58827026554915) (lf 58827026554915)) (lf 127007486189767) (lf 136904835899593)) (node (node (lf 10403094675) (lf 1785861) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 6376005711) (lf 140203773485287)) (node (node (lf 102815008776339) (lf 14362001425) (lf 102815008776339) (lf 102815008776339)) (lf 1116998273120764072) (lf 123709622395033) (lf 3219847)) (node (node (lf 6644129827) (lf 123157785346106) (lf 6644129827) (lf 6644129827)) (lf 1144019871287689390) (lf 1585320401457348688) (lf 3408183))) (node (node (node (lf 368657) (lf 3539315) (lf 368657) (lf 368657)) (lf 3020251173) (lf 114912455614661) (lf 13355929156955920744490)) (node (node (lf 99516071190675) (lf 1187847) (lf 99516071190675) (lf 99516071190675)) (lf 33538661720085) (lf 16040714439) (lf 1071986469257216176)) (node (node (lf 12684861595) (lf 17046683665) (lf 12684861595) (lf 12684861595)) (lf 103366643761306) (lf 53332555767837) (lf 3195149)) (node (node (lf 95119098552483) (lf 16913006716) (lf 95119098552483) (lf 95119098552483)) (lf 6644342851) (lf 106993846205060452603936802) (lf 3195205))) (node (node (node (lf 385041) (lf 3506557) (lf 385041) (lf 385041)) (lf 15906218149) (lf 1486246156383649867) (lf 13429788191944845393964)) (node (node (lf 87421443301523) (lf 14228185172) (lf 87421443301523) (lf 87421443301523)) (lf 4228325399) (lf 1745091) (lf 208915598639164)) (node (node (lf 6375596055) (lf 98967321215016) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 139103053717709) (lf 3227927)) (node (node (lf 56627600613411) (lf 126458065109076) (lf 56627600613411) (lf 56627600613411)) (lf 55530505183301) (lf 127558718357668) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3309923) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145800) (lf 125359358771296) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 56629748359235) (lf 15638257893)) (node (node (lf 1187977) (lf 12080021509) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 7315628109) (lf 69826438291535)) (node (node (lf 7969822190145161576596) (lf 11274616849) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 1540282755446259734) (lf 16980582593)) (node (node (lf 106113677893785) (lf 123157382692916) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705567) (lf 140202699612367) (lf 3260715))) (node (node (node (lf 1122439) (lf 3309933) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 138554169589866) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023044291) (lf 16712016041)) (node (node (lf 1220629) (lf 15301640197) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 7449731147) (lf 140203773485231)) (node (node (lf 837756402579759250) (lf 15033171985) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 8265118743802991411352) (lf 3326211)) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (lf 1144019321196232862) (lf 1585320401323032608) (lf 3359035))) (node (node (node (lf 630813) (lf 3424633) (lf 630813) (lf 630813)) (lf 4094042157) (lf 119311039013061) (lf 130857723322538)) (node (node (lf 117108525703317) (lf 10201653272) (lf 117108525703317) (lf 117108525703317)) (lf 11363464594523139899412) (lf 53331750412361) (lf 3080313)) (node (node (lf 14832345237) (lf 102264782405656) (lf 14832345237) (lf 14832345237)) (lf 33539064504349) (lf 68725718556701) (lf 3326221)) (node (node (lf 125905692565667) (lf 14631370824) (lf 125905692565667) (lf 125905692565667)) (lf 13356277955) (lf 55531981545509) (lf 3227975))) (node (node (node (lf 9961593105864873607174) (lf 3408255) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 129206375243971) (lf 15906726061)) (node (node (lf 963857191810515078) (lf 1785991) (lf 963857191810515078) (lf 963857191810515078)) (lf 3422871575) (lf 1761427) (lf 2089087)) (node (node (lf 14966595743) (lf 116559507521576) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 9298167940976408625308) (lf 3195163)) (node (node (lf 3154436131) (lf 139652204838996) (lf 3154436131) (lf 3154436131)) (lf 97926681079912863791333380) (lf 61029808365639) (lf 3539285)))) (node (node (node (node (lf 172037) (lf 3457381) (lf 172037) (lf 172037)) (node (lf 128105521160357) (lf 138553498501216) (lf 128105521160357) (lf 128105521160357)) (lf 56630687883331) (lf 16712016103)) (node (node (lf 1204243) (lf 1572869) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 14027432133) (lf 17114718443)) (node (node (lf 1269787) (lf 12482723857) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 119311441764505) (lf 2040033)) (node (node (lf 8265006124671624773776) (lf 136351522422836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405487) (lf 9371954918371161194702) (lf 3309873))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082649251) (lf 139654889193596) (lf 102816082649251) (lf 102816082649251)) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 46732801122323) (lf 15704342533) (lf 46732801122323) (lf 46732801122323)) (lf 3959840803) (lf 14027448523) (lf 1958121)) (node (node (lf 4093878299) (lf 15435874321) (lf 4093878299) (lf 4093878299)) (lf 105016045559979) (lf 14832853195) (lf 3482023)) (node (node (lf 55528088969251) (lf 14228652116) (lf 55528088969251) (lf 55528088969251)) (lf 12953559225) (lf 7181475939) (lf 3178813))) (node (node (node (lf 1417361) (lf 3539321) (lf 1417361) (lf 1417361)) (lf 7315365933) (lf 8560262142083443769540) (lf 68726792478821)) (node (node (lf 7822230220957683957892) (lf 12080701492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366442524836) (lf 114912858317001) (lf 25233924152)) (node (node (lf 2214846491) (lf 14630977560) (lf 2214846491) (lf 2214846491)) (lf 68723570810925) (lf 139103322218715) (lf 3260687)) (node (node (lf 125906229469349) (lf 128656283091016) (lf 125906229469349) (lf 125906229469349)) (lf 1630403) (lf 1603336999258325028) (lf 3490121))) (node (node (node (lf 1302663) (lf 57349) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 129207314800843) (lf 16980484325)) (node (node (lf 18143619768329) (lf 15301927012) (lf 18143619768329) (lf 18143619768329)) (lf 1396146674166186006) (lf 51132995510293) (lf 210015244501054)) (node (node (lf 12819095703) (lf 125355600674856) (lf 12819095703) (lf 12819095703)) (lf 139101174472877) (lf 69825498701903) (lf 3211553)) (node (node (lf 127004935774371) (lf 126458199326806) (lf 127004935774371) (lf 127004935774371)) (lf 125907840311491) (lf 1612349146651181094) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbec55c87b097631c6c4a6472d90c61cb25d2c305174929ce5398076975f104c2894bad81ce144a5d5c71b12492e9617f82b117492ea6328864b091611b25d3c9510e222492060c0c105a529860628504904b29844124ba5923a0c6c4924ba38e9a016a5d0c7fb0a252e7e55886ee94a3294442b4b9d818a140a5cdc3f10bb52e1e1f88b990bb51cae18b86da8e531cac3944b85883a143a583ca510fe12b0636b80c5157f21743a0850295632c744354aa38bb6294440e473b8e76219a543c0770d361d8440488408fc321843f0438987b2126c2074387871201941c348738b7a16fc517869d14690e063a2887314ad0dfe1c0837e8943128424f85e894ef1aa4101860c948f10e45c348878946102a43fc017086e182c30886a904091e36251840e8e7f00fc08446df8ad629da35cc3270336046a028cb67148e224c187805088ab0df41704117885e182a028cb67170a2d9c5608abf1156291c4498117114601444438021003a21fc3c687dd042a0864558827905422a1c3cd411795aa223c44f8b67157e22ac5bd88a70a5a0c7407080d9022e066c45981930232291c4498b9b1176008400e86df10a6216c3a2873f10e61e3410a81eb08aa232c17c8b3488ab115430a888911021aec35c808a88ab22244408aa308aa2c1a55fcb67148e224c1878abf16cd2e6e5b38ad5111e220400d8ad716f622dc45380d909e213bc17181d900312e06310860c948f2d9c523889706162e04523cb670046007c52387ef114d291e5238b6715aa223c182832117092e6654986d696bb0c2c5ae4b9783a22e560fe82268fdf14143f7873b8e762e4e42a86d697231bfc5c7c879171b2c7c36b4b8b90861f725c4cae90dad291e56a888f1102006c5234b819702225a5c3c6a70c152e165ae8896970719742f44b8196ba2d9a5bfc39316692df645f865f116d2ad6011801d15692dee36d8b1316f32bbc42a4b07960e07ac3064b778e8a1fe42874b758dd62dce572886496e3149c3724b6796ce230a5b7c74510e62cd25b6cabb0a1d1ff642c87fc96d729ec2874b6990ea1fe25b3c721113d2d9630f862916a92d8e0ef862d0bd52d862e28b5f883a17f25aec021003e0ac457d4b5b8ce217aa596c4af16592c36011801f16192d661b382de900f0c6c15683c88e7301dc39c87628e6b1d7c39a88070b0d2d5e1ac833896ab22ec5a188b696a71fbc434880e96a30dcc37a4b4f826a0d423c7c68100d51d0e3a1878e969b19c43674b4b8d2e1bea5a4cae510312d1e59f86ee968b207c5554b43804600845684b41880e17a259fca4f0f492cf652787f0967716f42fe4b398b7a180259bcb13114d2cd62bd86fe966710c43054b31852e022a39ec73d102129e653c8872965f15fc2da8b2d89621bea595c7bf06c92ca643487a2964f2b3c37d4b2590d2206a591c85d0ee720543b94ab995721bf2590c68d0c092c7e39e88568eeb21843ba4b1d8e7a215c36c4b1b8dfe12f437e477790c61dda56ac0e715a92c6636d8ae70dfd2c5e28784bb0df52c563a288730dfd2c4e011801f0a091e9e3d3821516231cfc3c64b0f8d0e01aa586c54d0a0d2c2e42a8b0990d2219a583c021003a2b2e565821495932b243d64b0595660b423d5c7430f552c0e156822896030ddc37a4aff8fde1cec57ec8550db50dfe1bf806a95f71b7442a88690f460b523a0c7410fe92be640c8af78e8a2114369481f8a0a1fce40f88430fe52bd62828af385aa2bc63fa87a9902a1ea2577c8690fdd2bb654087a695d7077c1114ae98dfa2b9e4298ae590ea21ca571c31b15c30d9c56f4ad78b7a2b5a56fc1df05bd2afe011801f157e1b7256acad511552b763708adb8bfa2b66556885295af008c01085df15261b7256ac4f3115d2b4e20d85fc95a316f42ef4acf959221ca566c3370f6f1d143db4acb95821e32564c74510a61b72563c2b3158b008400f82d49587101c234472f80ee1cbc3ad47df90ba11243a087de95831cfc42d86e0957f2154275873b114e1fbc2824abd8842143c25e85fc8e5f1cbc3bb812295771ff455cc85910f12ade21886108faf21443eb4ab5883a1122559c6dd15232a443d14ab18046007422484ad08991e5e41f8796955f0acc1ac82d0955b21d44124aab87e2177a554c5bd0bb92a9e2f785eb094a1a0c0354aa58bde17ac252840a9537133c54d4aa38d76133c0454aa1848a196a54fc69d0cb52a762df865f0c9120b6432887510592a6e14d808a953316fc3284a97847e0d4254ac51101ce2582549c81b152321a442a4a8f8db22872546c0eb01d22a22545c961018a265a3d9c7b31057210c4154a8983f207ec52aca5500092a1e39580eb0eb201da542c0b70a052a0e0dd85f095031cfc40f4a7f81ce0bf253ec3f10a0129ee3fc8a798e8a1fb2535c005039229aa53bc56900d529d632b865b04e212740354a738eb629c602d872f0e9d1ca6394800494df120432c4a6d800a29ae02d872910c21d32534c6dd05f6299e4298a6590ea1eb252eca5d0eb1298e3fc8a618e8a297e42986d694bb21843f34a5b8e721faa52cc3670695295e1c986fc94ab01dc39688630eb5294e3ad807694a31bac527c73d10d52936422887510a5292e1ec8654949307fc3084a4789de13c406c801903a20b8a522c1df0bdd290e5208a43061e077c4b94a43860a0b7c520c30b1319) (ReplayFast.packedGroup 6 0x215c42c887910aa21a43d188670e2227dc156892b114e23b463989e717ae15ec61e8c6910362644158830b01fa32540c387cf17e20f2240dc71113ee1c6c4fa872113e605cc4e9872513d61b5c42b885910f231cc4f38b35073224ac476857b187a31a45eb8c911022215443488671036229c1b3880715c2061c4f68b2f0b6a326403b84d90dda1d8402d880904b6210455485dd0b7e1a6a3e7c5510dd2016c1fcc25d05a103f636b885510d2219c64b885310ea1eb4158830b19261a2c42b885910f23244408885b10861f743d1820d1256229c4768b2f00ee1d6c3ac886310c21d3c3e78747192a197464c89ed0c5a1b3c26a85b50b6e1be42a886e907f20bf416980fd00810fe6225844d07960fe264cc6690cd6016a64bc55306c21bba64ac6ed0dd60d841af855100b5324e144828705f532461cd8c8f8b021bfa646c14705a51cd639a80768eab016c404875499172c243fd4c7d81c20bfa630c5510dd5212642c88490da530462de89ec908f1b5c2de88550e5b21a463043c38e5a00120b9c17306362644158832913e60c9c4ad83050db2214c43a87ad0ff2211c4f6863318ea039c17f82fd0e2227dc63e81eb0d160f0a423c173060a0ca44f9831b13221b6442988750ff21eb4158832712b6211c63a80e705fe0bf4608871113ee31f63928c7c982307ac073868b182227dc1e1c6f90a2a104c2fd83c2982330443834c8984f609e417d484782e60c1419489f30636264436c885510d2211c158862713de16f43694c8786a602dc1694a5b836a079a3c7c047022505ce15681728ec706dc1a443c38c2627ba0b9cc750c7205cc1a98367078a2644158872113e61e3c36b885510a621a443a87a30f5a0b441e181bb03d608ac17f804701ce256a0b9cc75088224ac47683c9030e05cc4f986d710ae216440888790e2227dc38d872513ea27ac5eb857b165e2ae459a82890b6a16c403b85510ec6296c26d41738c7224b43918c8102e532165b986ec990721a443386ec990314cc3724c7f8d5e1c1a63ec9f313d615ec6024c7b83d60bfa2f6c4050bd931e634686fa94bb297403b4c77848a0d220b9c34b02e60f221e1c35307860b440dd822298eb279c639c4f313d105ce0b9814b033931c633a865498df21e437d4c6d880a17a253ac3510692053c53a478f860a0c2c4c8836707911a0e341878e8fa721843e94c6b85720e4c19c43b1885e18421d7c3b1010a0eba633c41d18ce1b5a634c753107e1e043a688610eb221e437f86fb051220441cd8077165e12ec0c6831101ce1b6c633cbed0a2930f643588110aa630f43774ab98736161437f4829957220a2260c43b0982133c3674571852a09222b7c5710ade01aa632c6d915b21802631c2e305be055406e4aa5954a00ac2f74c61908e1b4a62fc4430b5d317631489c698b7074c2f54b3180762cc262cc8f70115315e2a383e109092fd62de85bf14592ed65da8bf517c93156430875895db2bb41684c5387b21212627c6d317ea143a612cba712822eac4a68c25129224f449a8549189e24e42ad892d0dae307c42a83f110d224a443386eb18a318846144c4f975625346128949127a2f1404688890a9215ec36b885510ae21a442c8867102221e437786eb0b5e16c45eb8b350286097c32f8669165a0a2402d869b0e9a20ee430883a989b14fc32a4c4b85660b42624c5010fe6177a623c7b305f5311632f86ea982f027404b8413083a305a621c1f50c0530fe2768934984b2eac61f893500ba01846214b4d813a026c34e8b4c8a5714ac6124b3d967a14023f8c8590fe12c1e5838500988713b42bb4c418e42249240ec85910391dc642c8770986f30dc43d4c3f8e4624923edc8590fb530561c68c14987b050c2d84c3b8b8a1a345e74c398e4a249261bc82b0bf930d6345865698670fc42834c31864e0f22617c6d9185b0c141888bf28fff143c2fe882b0ffd2b9e57386fa98572fec37d4c29813a026c32e865f0d9e1a744a24c2783fe1832612c62f1585308e5f686e09587027404b8ac29843047448a4c1f8dae30765bc85008feb077c30e85ee8f531fd43d482d29677107459d47b58f6a0bf217cc2f90c051d763ae8076983710742894adb95b61b5a60cc6170bd1204e40a8812982f1184494482d905a192a60ac0e105f9304e0dd85dc968f2d1c1684c118af22f92607c3590ddd30362de8bbe98172dcc3774c0996e61bea603ca510db130165c786fa9807071c5544c018e7a1b5a5ffc0c505a92ff62de8bce8f6321643d84bfb90f22fe642c88288f6b200440a87b497ef214c1588af697eb1fec434884694f710741f8850f14f614025f9c11b12292afe55f86da8e7b1cf442b4bf186a61bba5b5cb6b0a052fbe0e38ad097cf03145f3850297db2da44294be797ce1fb23a2c7450ff214425f4cbe905a52fae34586ce97d32da43d04be78e8a1fe45f2c0e70a212f8e5cc8aaa97c30d4c37a4bdf973217725eec6e115261772526c6d3149a1b725edc5bf0bb92f6634685fc97af15ec37d4bd58a9a140c59e86f0908b1d144228bb497a7293c5db4bd181ce24525e7c1f50bfd293e527881c979b10743004bcb8d1a17fa5e4c3ef0bb52f1e2a686ea978b24c45e1c4f312692f062758930977f07d43004bbd81c604125ddc0b70a092ee62df866107e6176a5dbc65f0dd92ed615c86d29767)) (q (ReplayFast.packedGroup 6 0xe4c17e4cbb8b8a1a3439688770df532e6267843a996f18643054cb58db632ce4298ae511ed32c61cb839514e532be18a86d896df2dbc4294cad8572329a655c095012216d262cc93518b11f4e409850f0b5e0f4e1e984ad0a06140405f8443091a1f4a654c2b30e591f4e1fb87cd0fa61ca42e484248edf1dbc3ae4ca78e5a21da652c18d0e6e1e02002c0350966109400287d8994721dc47b4ca18a96327e1f98500993b16c4597854b14e5326e4b983151319326643c8b1f192b1b64641c30f061625ba63dca15141231d62bd89f898e70ae417d44c3898613342334a75848a29d2634cb0b176d319606d837b05c13156073851498a70c441878952981b1a0c03584090be12f2e14a829903712ebe1018614969b09142d68656964316b432a4ae18112132432d8267048d2a6e310860a951b17145e5491391ee2692485c90b121f28e432f8a2a921728e447d8a2a920f2fd4481c65f0bb523fe426881511f716fc2ed48f787261bfa479ca2b1312303451948ef810a169a2d1c029004e0b8a2cfc5a3010e167a475c6bf0d861952473c18101ed012e04b804a91c7039c4af48df80ce04da46dc03d0076185246bc5bd0e59234e32b85f1110b06d444248d1838e2aba464c2e305c209b40f248c18c4a1b92458c1c705a1223631786e484cf1954133865a910b098c0f14881838a2aa200cc8ad003121a6454886890c7228443148619192218242cc8b510b121464628850909f2334427484d91822132425c8a5109520fe44c883e906b224441a4817917a205a40ac8b91029202644a88089003227440047e391621f8a045c88d01151f2e44687ca8f93222c3e44037804a00da016c88300591f1600d87c490cf00a4433404b804a012a024c0250091010e04780428083023c0204045811e0112021c02f008501060178040808b00bc022408b910a022a008c0110115003e007808a801b0034045401991e60062434c8ef0031218e473801890c3243c00c485991f60062428c90b0031213e4898018909b241c00c484b91d6006241fc8df003120d646b8018902f240c00c481591fe0062404c8db0031200647180188fc723dc00c47cb91a600623e4c8d100310206040801880ff01fc00c403d807a006201dc03b003100de01b8018805b00b400c47c591020062041c083003100e601c801880b71f1402d40058f8a001203bc80900ed1d4e41f87528e6f20fc39b4733907e1cca398c8510e611e1e42887868edf21443b7474b90a21d2a3e3c86310691ef643187e28f27218c3c9478590c61e123b4c8630ed11e464308790836321640d843d590d20f523dcc8690f7102ae3e380aa8f071f1c3de4757902a1d5a3b2c81510011b4e42786d28ec32134369475f90961b4a2e7c8170b9d0f563e483d48eaf1f2c1ea41b18f0606c2055c765015501de3b080768ea71d7c03b405b8eae016a3a8c75100b51cde3a9805a800b1cdc00247338e660012398c7310009184e188861290ff004443f4a8980622a3252dc0331511130601e84c0910f16f463248758b8a2c82076c03101d90a8604982a0831b02440c6418f8122063a065c01f0195072e01081ca839b00840e64423806a108a212c03508490fde01183f687eb008c1fa4043803a010a020c01d0081137604a84dc89b7025426d4045803a0112064c01f0191219e1318a5a90af185c5a648438056221a3c6c02b0f1910fe01e843e887700f421d443d807a10f2206c02b0819012e01b804a89d3027427440dd804e037206fc02701bd0abe04d82ae834302640d041a38132068a024c0370091067604c819c8ff300f454d40f5807203d2104c03b0411081601d820481ef00e407b440b8056102a0f4c02903d1067e04c819e840f00ec103420b8076082a207c02b081d1046015841083cf00a40f341e5805207920f1c02903c51eb624d8c52871300ac1c4461381ce1b6c42988750f5a1fe418081eb175e184a420c1590aee20c6034838a905f011c08d481b97ca256a07ec0fd0e4227cc1d189f7071a1c944f586d710ae216443c8b3518e91f7642188308e9b1d3436d47cf87321bf23d2c04702391e8e5678bd68eb721643d2475990d220ba3a7cc970d2601dc3ad88630e9e3254333866500b51d3664188548bf705f41a545ad8cea19dc035417398aa01da080c267049103f639089f302e6274c15687110e361c944fb89f513d6206c18283270636256c4c885ad0dae21544348867192e0ac442b885910f2324442988750f5a204442d88430fba1e8c106892b114e23b407e86fd0df60e642bf80770eb6218c3a7878519321f3c377835f00b6124424a85b7089a03fc08082ff05aa069c0e640fd85621b5c42b885910f2324442988750f5a204442d88430fba215443487a310ce03f42fd857f096212ec2d7844b0dd2040416945fb8562324c345865d192e24ac45388ed00ee1d6c3b0886310121d3c4208c990f9e27b4377862d06be1b3c02d84d5092a19942d784470d361be42fd82fa8b5b1b5c42b885910f2324442a886910ce24ac45388ed192a1d3443087590b5a1bf437d83990afe01da2d6c8a712561b5c42a886910ce32543a688610eb21bac158885710b221e4648885310ea1eb442d88430fba23b434580fd192616b403b8697097627bc225862301fe31ec306481b8e4227cc38d89f502e6274c39289eb0dae) (ReplayFast.packedGroup 6 0x6f647b82b30b0215fc2bd81bd122e23644c2897719061b6c1c98a571a2a21544298aef14ca2e743b741bd89b21dc41c985ce80e315fc2c081bd072a01c226cc4d90ee3338c4fa44d989b208463b882b3195e214c53283930422336601880330605084618a8caf10aa2ca456382108ee328ec39ec71b1399030615983570181173e18980c50e7a01c42bd8d1e80e30314189857f0b020acc39581bd10aa01c459485cf05a91cf604a8091011e16dc0848771102106f6062831305661cac66c885510ba2bbc5948773158e0b540de8d25006200bc08244d9812a02444a385b70e7a32ba108c31509b2084266cc31519b135a61ad86ed04a60cda6b3c397072a294a6b2cb2d0976112a6b1c66b110132f615c8cbc9ac31bfc1ca83970dde1bac2d78d1106b612445394d5f83ea29a2274c49909d1357648e800d0022003c41f4d5b892a140269dc54d13d12ace5088ab1126623d44578ab3163a34ea6acc6db1421059e0b380a70245355e5588c0e9aab10746214d5184f6085a401c4d70832112a2acc5590e6e200a402cab106b224dc45982b3181e1bb4402814715660b4a402c4970ab2201466c805a9a73003c4044d17856621544298b290f722b9462583370dfa097468b4355801e214209ec2b306b204f20afc2b306b2057c43588650eb61edc5728c4b06aa0b4c19c83370dfa1bfc0de80a305061604091877b0f2e08dc3d0c6471091057e1598359181e1bb42a887a11a7e057c6a88b5d1185057e37f887910ee21f43b8875b0f72204c56282d3067229c439b80a31a721fa43b5807502ce057c06585b5020e00fc26d4d519a9a35446a9c6db121104f664b886b10ca1d6c3db813c9aa315fc2c082b306b2303c37685510f4229c43aa8a53106e354437e887910ee1d6c3dc8d390671354615983590d2a0a0c19b866d0f761d6c46847a185661e826a7c92b114e27cc18a86d91a9b0acc1ac885510a62c2459487b915ca303c64b83390dfe15442c08d38998b15446624d4b814214426a1ca711a86294a6a4c68d145d351e3bf8a53031a351626b85b49a8715fc6888b2d0aa232942da4d418c8a08da56ac01f003a2b540824d3f89da24aa69ec44d124d34ee43c87bb181e154464b8395072e0acc1ac8c4b06aa34e40de8a710eaa0cec52987990afe08dc3a786fa9a730acc1aa82d30e6e028c3bd812299b32acc66c4d3782c616c2566c2b310d621943ad88490f6e0ce419b81af0c8e08dc02a81c3024602fc16b47a186aa094c56687a09a6b25f41598359143a0c54547885510a62c243dc8ae50dda0cdc37e865d0c8608b43458657143533ee323823687cf15fc2c0854d181e21ac58f83e7192a26121f3c54d181e21ac3f883e7062a24244a38a530eee34cc67d81229a6702fc28143e78a9a303c43587f1161a21bc409886515ca2c7c3ad82b306b21b6c6258cf906aa0b4c4848947037a02fc1f34d3190561d7a58bc583162d34be25d850e96db160c5b68b4a9a5b0c54159835910aa214c5848b290f72303c3768cd9189633e41698497037a02fc5d187510e622bdc3ba87910b96048c11b833a87cf0f9c688c57f1a210f9e0b983e714a534ae2df899c817b05cc5298cdb157e14041f983eb174602f41e14d2987e21122693c621166534960b98a5319b62afc06180bb07cf2e8c1f383c29a47170c2e083c29a3315ec2884cb7996e10dc5524d13836e091a64ec4f31409136636d885516520d5467c885d1026214c57281bd0b9e34641cb83950df213623d4c7a90a051cce1f8850489b3344c0c68c9c84230acc36d885516520b5406280bf06aa33e4562885d1026214c572885b16221ee437e86ff0b0215fc68e873302e6294c3a3877d0f362e8c3bb8cdb031a048c2db833d09b206b402182a10421348604780930431347e2798a029a3b09f414382129a2f0a0c53947338db621545778d168b9f1b6c4298ae50dfe15fc2c086fd10aa2ca467c87b915de06f401082b30e661ee457781c3037a071c01082b30a96336c3aa8a530e5a1a5434c82830b9e0f3c19b82cf0a091cce68a87330a02346e1e7872c8e671ccc398877b0eba048c141833c9a331b6c42a8b2919f2214c5728aef0df61bf42c0857f072a345e0b9875d14a62e8c66d83e70e62345605f8abe87cf0f9c280476f85fa324c3b780ec9a271df43bf817319b6344659685ae9a1f21e458f86db139934362798a009a170fc42f04d0995ca244a683c4f313f9341627989c09a07172c4244d0189e625e267fc23b0cad33f62a78cfb818e140a67cc2b306ae031c1694cf78e3625ca67ac011001a00ea09ec2d3027a0ce2679c03f042d122e325848b0ca133c6051812299df19c46754ced8cfa17c2675c6170bd5334e0e385bd18061a646694ce9838e1782673c4ed13ed1cbe141872e99cb13cc4f34ce38e3626fa670c5c70b92295266fc69d0c1533761f1850499b7153c2a58a7099b30c541aac2b306a92bc6578850695e703145798b9c99af17143964cd58a963312669c5df14a612545384cd18cde016c41c4ccf927e24045394ccd8d1a0e0636c838110a5332e3468a56999307cc0f78a54998f1b5c5084cc589b216ba661c5ef0bd209bc0f144a1894213a21aac35503860b42660c7e117451f4e43c887d0fe21ff43e9884896ef2ddc4294cbf840a005c0d98aa48fff171420e87fe997b))) (q (q (ReplayFast.packedGroup 6 0x2b2417d85a3117219fc67585f3102e18b46e845a395f607ac0128029038e225415682250c721b74452885507e22bbc2824531800e0024005827f0e2e218213fc89d0e2209fc29888990b4637fc46245a38e2214c444c88cd0b460e4c15c888b11061b6c42a8853163e2c243dc8ae514ca1bf447b8b1b05fa0bec649816f00ee1e6415c83931ad2009c0058009000e00a417182e506360d4c40486ed066e07b432182368a6316a4466800b0012001c29887231b3e21426cdcd9b10d1367e1ac83930572222c441801b0e9a1b6c42a885316122ca43dc8ae5181e35a437e88f716360c4c24b872f0ab1343e01380251b3d14c60138025060a0c241858891118a14c46cf427f913a002c0048007116a09fc41f8d0f1c271c844624d0f8b46343a708c00b0012001c2a68e0f89da21a213fc711119a22741c982b91116220c013800b0012006c00380291bfe0b8c1728851060a0d4c36d885510a62c243dc8ae514ca1bbc6bf8d69066e324458d82fb0aa22e8c13f81729c1b12dc1e6c3cd08d934de2be8d369c1703ac2884d0f801600240038d0f1b91382639b87c106c5381e27987e29c0b17f430185c7151137fe01380291bfd380e1a9874c9c03009c014837d05c9168e182830b0b4622626ffc31f05c5297e57b8a5e9bfb0d9c1a44c8f872e323a6fdc48d091e14026fcc149028a140a6fbc39b14a537d610082a3053937ce1ac874c9be31cec3764def94e237b65298deb8732324c37e4de98486195a6f3cb090ba61baa6f2c30500160024003831b064e20fc41a80c505aa2bdc2eb85049bc733a40e38de189fe0b526efc69d1a4d174e577872d0ba614026eec4db031616da6edc0250052376a5eec1c717b9376e156822a9bb3182c6ebc6110d5208126eac5c10b861ca257ac1c715e9374e0fa821295db2bb46744be9818a2fa45f24dd183ea20226e7c3f31b9b0fac5364dcb95ee21926e4c86917b713b43f1417782ee067a33ec1c917b519ee33e867b00d5371e0fa85c705fe03a43984dc581b20b826e1c35305c90e1620f842114a90e0e1c1838500d5370643586ec9b7f0f5c21f4235869609941a841ad84fe06b411a410186960d3c14981009b7b077c2f54dbb903a1d6c2ee8db98da20b4257ccaf90bb536de0ef867d0cf60b7c171815500d536d649c800f001a21626d9c5c3056a2122535c1c114d536c61af866b0dd936be2e182b50e5936b601a8a711b4d36ae5328af705fa0bec2e380e301ca296a6d4c31d16b1369e25c817114a5369617e828505fd368e319804708c917962f285e70951368600780110071367e0cd811c9b3b1a743064d9b804e00ac2844d998812306269ec095011e34f26cbc2a1042506a60d4824f046d36562128512984706ac0e64b7798461442321c7bb10f20cdc32186fc90e32ddc36c47838f0621c26c9c7410ec136466c78a528e6703143994d8f9a462bda5ddc3dd098e10ea57ac3f115e92c3e1f18bba8d0b1a145874d219a42071c49d4d8d87da111a2b6c027005622a42b685089b1700d401885129b131d1c02142798432085413c82a09b0f016c3f54d859a12214a6c1c3151399355e64d86d8918323046ab87211319360630f86e49aff154c6bec35d0ddd35ee32e85e907c614026bcc25d0dd935de1ad86ec9aeb199c3764be18a922f82108c2b905fa1dbc05080a704222afa6abc8c1133e320c460899f132e268c36d885315ca0e4c59a8d4f932613cc4ca4d4d83ea31ca6a0c5c903de17fa66cc61b168123060388cd91312230469aca3d1a5b1c844e848c194420c5468788c113ed345e3a5875099b301c4566ca3f11f31c6c4e84415882a143a460c4ed142901c6038816b111b1c844e241af835e3502141c533111905ae460816b050625dc2a68c0f10ca2b941c98b3512f213cc4bd42839a4a05ae460835900e20acc47c83930e4226fc2a68c0f10d621943d887b715ca0ce437f8b1b0dfa05ac66c89230505136626c893285070acc43287b7066e0a0c03b87530f321dec5664c378bd617c4317840a967f2cfc6074ab3967e0b4a47cc8f909da270a547c697083630dc5a548f98e4201c2460c0710e2a201639089ce82bf104c287413d8a662302038c071027a2614183815e87cf19c42f4415f943a0d64159815f072627cc2a68c0f10ca1edc5728339066e1bf41f386fe82bf28744c2815f142104f6038813d11f222cc49b897d062a20144f58a8f1a6a0e5c1ca8d2c900b13f418a880487cf0a0c1f3413d86162b3c0388ab311b2224c48b83930dfe2c6c2c086d9027a0d6442a8b09181e1bb42a88d16956701c46878ab30726353a687c54d1aad2ace038815f15661b6445789331a99057e1c9813d09fa0e4c0af407180e22e3c4c2830700e22e3c51d871b1a1d35ce30b867f0bd535c651a85bf144d01c603888f69adf00fc2244d6d831a1d4c3c04d6b83ea28ba692c4ed12f534561c98a6783ea1b645338c7280e301c4680c4ed09d631ea189c2b3062501c60388ce5991a287a66dc61b16651cbe15982d306720cdc05f816b0e5d323638d89c480e301c42e7ca13037b1c6c4e14071837a01c447b43578cf21bd2189c357191901c62bd80711a01084619e833904a20a0c66d8a5280e315ec1088ce5062616ac0628071011e251c0848b23195d01c62bd80711a3d08462bd8ce50af6084426cc4f3125d) (ReplayFast.packedGroup 6 0x1b5c4298b6910aa2ca45778b250c4e246404c809701c21184182831917e5118607089410c4e24646128c2f127a027404c809701ce245408a8c2107c6057c2304c21816e01ec03c807d0a0a24b406c8d5d038e380a438c0610eca3094617850b013a025c2338413184221c2617c09d013215e42bd85bb1271308604c809700f20c1418889151587046c08e80ad01ed1d960308941013a026404b861b1586119c234892d08260f8c60b87fb0eca2bbc42e85050db602dc18283111841305e04e8099012e143c28985790af6038449c85bb0a9214045778855185d018604e8097182e1b5c4298b6900c23844494850f082618ac2334e1196d22e1260bc6d710a62ab4572857b127201e403d807d18b202642bc809d0b76156c496855f129a15242c18585119e023444486d7183e21541f18aef1612305c28186eb0dde051424a825f14e2294c34c8603050a1bf2030cc39127215ec36b885316d230fc030850f182e0f6c2074e038bbe1b4416a4dbf88ce36fc2344e0186e60d226ffc9bb187626d26f7c2450cb1374617182df02aa37426f2c2df1bc70dbc1b8806a9bb70b8c16f85eb0bde05542528dd184e201aa6e4c2890af634640b6850f09762a1a6dbc3a90d6e1c1a253c4a702b201aa6d0c81d0eb636e42ef4bc98cd22f226cfccc50b5e16c426b814314e5366e01180210bc1343e2b682bb0e6133d602d88390cd9318e48a800f0022003441a438393fe35344d54007800e0e0a606c0071b411a1600386848cf7001c33d4bed800e36da5b7c00719e92d360038c0c967f001c5a64a75800e29d2040c00701012c860038b2080ff001c03f4039800e00e2041c007010500ee003803a807b001c01e48db800e236a2b7c0070add1a0e00386828b5b001c2d64af5800e318a1bfc00706fd1b7e00386de954f001c553406b800e01aa55ec5bd15ed2abe24d84829553098c1234a6b8b7e2932473c30b05622c12466c57b0b5d23161f983eb14d522e634e860e8eaf2af420f846f0ead22b62de88ad115222d445c48bd8a2612e428848a99552220445448b99992294c109825914e122d60f98d1d0bfd22b60e288a9837e29b2452c0e70205228659f8aae91231acc6f4481f87e2207c44848998b062d2a448c1c715ea1b44555488b8d1a1bf2441c3e50b82177a42fcb2d09b91dd63a380408e671ad42cb870682c7058c0b286fe8e3b1afc38345d3856e1cb22d1c1ad08da19422b6c2bd0e5914c625684dc8a5316dc25784da86cb380c172416b86e60b92003c00711410486311860c80c72c6c3b740298f0e0732013c4b90bf9009612183a906a1006e2c184190a1d002e2e087308013153428040079c2605ac0138029000e22641b382e4800f05ac38888cd0016002400380631012006c01288b880571a4c0b94025805600a401288bd0157185c2f7402586161b6442d882b0056002c0048007005207d4546884d0ce217c200dc365038e0c2c15883331116006c36c885510a6217c5928b0916522b945328db105aa0b441b0851d17461dd4291802501720484055452387360bf40b786fe8a3b19a4674808b89261baa012c02506161b6442a8b0905621bac2e9800b0012001c6e4402591220c2c0e382b10db2215459482d106c20d4c16a8b091b622174409885314ca2b94592888b1106009c012800b0012006c00386e917ba378c67485bf0b8617044348493109a1ca453880a105fa36941c68d4314a60d241a588b50956090c0cd8529011605e408a40638016002400383650ada018c38e40ab8562220c00d872d1b5e170439480e3017202aa031c00b0012001c5ed8711119a0d942b6816b0a62147445c85a30a921b540058009000e1f8c03184f30a75018e0b580630056009c0128009000e00a4193819b0a46044c07b88e702fe021409983510a8e092432985f08a3b0c2c36d885314ca2b9442d8b8b10aa2ca45848aef0b46229410682b11116220c0138025003636c428e88a90aaa155c1f88de514e21ccc3a488910082066c291844d022622b459680e115723694529451d8b46229418586db10a6299442d882b056200940058009000e00a428e8529115a20d407382ff05fa07ac15682250c46205c2de841d18ce1be42fe45318b4622942a4830b0016002400388c5106a1b6c42a8aef055a14c445c87331b3514c618586db10a629941588063004a0024014862d0a6219c4112865d03d61d3417d8353071a0d24148824895930e6c07282fc918b0c9c687489d8db622565f685128e3b22d470887e28b470c2c1588025001600240038029055a18e46ed8225064e07ac41a86db10a6299417f80e71c0e00622b6c3650e2223342b68725116915b618582b11116220c00d86db10aa214c42e8b0915ca299440986ef0dd6325c6488d1106be197429888b90cd237ba298c02b005218b42f9436580160024003827f8e362182108c3650e6e1f020b5c711113a09fc29885a3112223340058009000e21444308e01107e0c2c0b582110e3a22d2108c3931116220c00d86db10aa214c3dc8ae514ca2cd464786fd163608420b5c009000e002c700883f061623341c982b9004e0094434856d116a05ac1938ac905fa038408c851f0db62dbc456456d800e002c00488690a5215b22d1c00b0012001c6e488cd000e0024005886110a20c44700883f07260ae40158029018a)) (q (ReplayFast.packedGroup 6 0x24860da81e48017002c5d3491d8a0e02dc17348cf848a195a444caef0a011da600980de8ecb386462c451d864214b406c87a483db30e43b2893881db0ac417f408d8d4a2e02005c769128201f403d8079124235740f68919038e31044a480ed122a0c5c61c8939126a21545848b25119e02344448bab129a325c6d8851d1b5e1d4400586d1056e2f74398888318a224a2005c889011a31044a4807d00f601e44908d5d187224e40768915062e24d442a8b09175625346d88c97164a07b448c851d0ea236bc0e38b29119e0b5439680b900151da63b48bab12991dfe1b686f48ed324d442a8b2500fa01ec03c89211aba07b448c8c03038e2b4424a85bd01da245461c893910ba204c42d882b1612233c0468889192e36c46d7872d1746016c15b87290fd60f2c44185fd0d2e334c26d81890b0216d20f6c07d00f601e44908d5d188225240768915062e30e449c893510ba204c4298b6914ca2b9442d8b8b124a026c04c8bab129a07b42bf8b1b165e2d2c37d838d12821a2c25d8623185231543a6893106a62ccc1e4860d125207ac6b280ff174907b6620894900fa01ec03c89211aba30e449c80ed122a24d442a8b09175625346d88c9710a62994572808d11121da43348a7103d91db634c86fd050a387a0f6c317119e02340f64769987224e464b8317119e023444486eb0aa229c40f6c2b1159237b2076c92500fa01ec03c89211aba07b448e82b1125a03e449a885d1026214c5328ae510aa2ca46208949187224e4467808d11120c2c6488769064e24640e382d5018e02fc3968d230eda1dfc076818d1b4a2cbc52947699882252403e807b00f224846ae830b124a0ac449a885314ca2154594809b0132025c3b481bb038e246411081eb05f60bfc1c680e10792321c089491d926a214c5b48ae5187224e42bd8511166a0bd461c89390af624d44298b6915ca2154467808d166a1bec39685bd0b7e37220f6c07d00f601e44908d5d1882252418581ed126a214c5328855165201f403d8079124235746208949124a026c04c809705621da40dd81c7123208840f582fb05fe0e3407083c902260d4c48e47698562026c04c809711ce0b541a980b70792305408941ed987224e45e0851f126215ec6208949126a214c5b4852d1252105427e80f910ba204c5328855165201f403d80791242357449288cf011a22241938919038e0ac447382d5028a352c06587670ed21ca40f682fb07320e6c6a3492192422e0a5fecd010dfd24866208949171e31044a48c3912722eac4a6854d124a026c04c892106ce38a41e48807060a246436d885510b62c2441586eb188a19744a2834914b2385432a868b0d3a2ff44a04e1580f601e403e8e1518b138a661c893900f601e403e838d166a389660b893092432eac490894c926b310449a4921987224e462089491242323c2a689250dee026c04c807b00f2295c47b83b70afe389418283c906a6389e39d86ee9c4b0e4c15c8c39127215346208949119e023444486db10aa214c58487b914ca1bac6bf8d69192619a45394dc5863a37125e0cc411292006c5e04e238e2e2532605cc0b0df9322e2bd854d0a1e322c3754e21892e12442db4d458afe351270ac4811c29387e2de85fe9c3b197c2df8bb70bba0d4c0dd82de9c3721e43fe85109c3313ec27c87ca9c2f08ac11481b303cd385603c805d1c2a004c12281369c2b01ec02f87cb026a091a48ec0b705a6036448e409d813a026c32e865f0d9e185c49e4e138dfe05b42884e038aae1bba6c7c55507da14026c3c099012e017408e811b015a037a697c3f1183d30be25e8d2e962f2da45728b16985b07641724c2590f221dc3f88b090e8a1402610c0dd05c9305e2798c5887b70f6c5524beb8dae2a4c2ef4ae7826a0d3a551c65f0bb9294633486ea926b1b5c4a447658dae153452845659b0e136a2afcbf9179d156e2a683f11545118615c8d3080c31d8c102401b80c225042ad861700c224f436b885315ca309461784611252157c5b486ff0df60a240b688cf011a006c52988cf111203a417a8d8e8ab7118449480611282157c07085650db6214c572885515de142c03e855b127a30946178765125a1bec345860b09de10ea3b2c0e10132025c1f887648ab7118449480611282157c07085650db6214c5728b6910aa2c24467808d00f62224573894d0ab630bc37f86fb071a05b4345828917d619743a686eb06a6052449a892d0aaa006c2878a53082629c4307835f06b62474490892517e71d8c5718204926b13bc285807d12692fae04e809b0d9d24d621d860a8ab72b9c4a6855f01c2159436d885315ca2154584809d01361524375865d0ab62fac37d455b95ce25342af80e10aca1b6c429885516121524375865d126a2da42bd850d1272156c4968c1717a30f8c2f44ae78cfe157c07085650db621545778ae6970730fc4964ae78bd20f8c0708099012e30fc49687658a0a02dc08a8bd08acb026404b8c2c8abf1594496876500c21b5c03d807900fa21544298aef16122da42888d19185e316449c8549184a157c280894d0e8b0f8c5c186ea8acb1d9404e809b0e8a152449a855b0aca24e44a6857b0dae21545738b090d161bac438c65d0d9d1d9603089410c2e01846128745985e1b5c3a2885288c301843b28c25185e1b5c4298b690a2201844a0876510e2) (ReplayFast.packedGroup 6 0x92a712c1d30bdd388e3468c2b151938660e882de9973183465c86109c2b07642f84e1194ae281a6f6c241001d37962e28a4c9bc71854306861b0875376e27584ed13f137462bc84cd0df618546e4c68d13fd0da61b5836900d5369e1588cd69b33186c03d437586ee0dd4035482d8b7e2edc32f882c950f1bf458d8a869b0f0c141718c82894f195432c82950d42208a005c00b094d35b60058de49a77002c6ed40078016001a606c00b18191a1600586848cf7002c33d4bed80162fb25a6c00b16992cfe0058b3e94eb002c53a4b2180162c82007c00b001d0036005800c8023002c008456f801615ba341c00b0d0516b600585ac86ff002c1bf46df80161b7a553c00b154d012600580488ff3002c3fc406b801601aa69cc25f1c110ec631083b08acf002c02e800d0022003c01e860e8ac7002c2b3856300d5344e27784f105c6074401c4aa38b7e2a8a687c26d03cd0d56005801106a9333e00581df1b7a17bc2528dd099932ab45328bbf196f1b4417f4caf83ea286263ec00b1bc5314606a831d05c12b0636b885d1026214c5728855161215ec2a68bd7192e16c45608d110dfe058c14483d09657153462248238016004469c45fb830617ea3a1c30703ea16f40e385df1032208c5568a650e861eac70f860105f60bfc45a821305a20b5425d816d04ae05140b98b2a98832fec70f4c398cb2195414a8246983b002c007800d002220021eec4c707ba120a23ec01708fa092255bc627156d302635d870697d31b142dd4bd98c2e18325e2c3f1088d2f0e0a28a709763186c3064bab825a0d3a5c1c68d1339245631c8914970307d40fc81ca96f307ac70f44e98a9a15ec53d887910ee21f43f887fd1612204c28085030a1e1bac37788cd07e60514210866b0ac912fe25f84e896df21dc52b47b587260ae43da430387260ae41814b4181de01fa598c8c113152c3e13082ae95e708b43254af183fe089a570cc091889145e2c286ff02da145a481c5bf12052aa615c898a92a3372c375494d82fe0eb24a4c0650aed24f6005800d181924e62de85da926334ec504492d8016003c008800d10c124a621f892588ca119c24f840e9233011c1154915808e08a230cc29900bb002c02e4071858601c2295c2b10a550cae30c832a920f18fc483467d8cc619f22bac00b029a01aa2b9c57300ce15d2462c6d11a1d1d9601088c4870b00d41c240718dee01c238bc033199114e618a8bdc8a570c245f443d1812235b2195ccdb196d0ca645d8cce85071a046cc400587a20012129c4d115c107b62e28bd8835f00d46d341178d5e185204ec253035d026e1488d12813306d455440978016003c0068011102d01f6005800f001a0044431407b822e01e6005800d0022003c46d405f80162cc202ec00f16dd006e51f8d191409002e03e807b00f2006c6ae805d00160c2448a400b80ba0c14005893d013a24a404c82831291017603e807b00f2006c6ae800b127a02744948099129214ac496862f124a30e449c805d0656245415880c5175625340f6854d0cba17ac2f481bb07c62bc45ff405d812e02644a489251c4601f403d807900363574158800b127a0274494852b125a18bc02f81ed178a19743fb85eb0f5606ec0f18bff0026017448a4097801624f404e892901322524295892d124a0ca404d862f012e08ac0dd807d00f601e400d8d5d187224e415887170506253448a854d15e502665c189250a7224645d88c391272002c49e809d125218cc03e807b00f2006c6ae809b0132025c0f6854d0cba1b5c42a885315de2ca45328765056224c448a8327045608a40dd81eb05aa02dc63e878e926301f403d807900363574005893d018a2ffc28381bb07c617ca3b2c07d00f601e400d8b808a7314e45d5894d187224e40f6865d0eca24b42a6800b127a17a41f18c1d00fa01ec03c801b195e35723b2c09d1252002c5a0893c80371d944a4801b1262006c182809d1252002c49e809b012e077c319822a92630c3c48c4765801624f404e87651251006e005893d013a24a400d87658c5e249438b894d03da19743b285ea8f970ae417f401b803614e6005893d013a18ac494401b9292249404e8929001624f461c8bc31262361c4a8801b1882101c1fe892d18a214e43e5831d0db607645bc8b0e9b0f2524492870b129a2bfc5e24c51929224c44928c391272026404b801b0db614e4429831d019e2da462881129af70ae466b4d47872631ca5e2c1ed0cba0274494800b127a17a45e2840712592c3e005893d0bde2c3c1714bc5801624f461c893903da15346bd49458026076457a4941840a184242bc0b70a0d027649287210e221c6c4a88949187224e403d807900fa253436b885315ca215c4a28d4703da1a2c346809d1281215e4a88949001624f442b89410dae214c03d807900fa2f147088e24978b30e449c857b1789359605c82d49a9706ec4734d4797ae3892620c00b127a31042f4476580f601e403e81d90ec9321e28a8abb16693106005893d0cba19fc62047a7807e1e9c5ff4c41929a07b662081ec98a3038468c4c3f8a9a301a0f6c949187e07b44964527818a0c24169405d80ba037c04c809700f2149a614c30917fd149e6c38527022530562bf8b4a978303645d3c32105c52e961ac86ec97030c2c6ae493584b6095c109455b8b7a156a293c52701ed)))) (q (q (q (ReplayFast.packedGroup 6 0x3b3e51b8a311876261a659ccb30dad37fe4d98dff12e13b3624d83d908153a6e759814d0d5613b41d28eb91d350e0e1c189789d970de41724e9b89f213ec74f8eab10c221a431483e306aa3a6c764c58b1cf636d274dc547026e019c74d4ec79b261402762c41d1add3b0e51e8a3513c2280c517888b083a3b065fd81ec95ab2b544474ebf93562f944ab4ebd89f213ec75dc86110d2216473d88509d73021c3d68ea0994f1714653888a9d6f23044dd4ac7958e226a75ac9cb11162722759c6ab09f213ec485807f07593ac604483ac829b13b40a64ead9d3e01f2755c7ad07b2020a5c1cb8313353a1e18589a29ce30f5c21d48ff90b63aaa46fca370d1a28c20a6c8df071223fc7388703029a3a8474348ff8d5605341c48ea107c63a7c008800d125a103442688150cbe23fc540885b0dae18d41aa4ea59482273246fc3891d421aac0a683b707123a8474f88df1d493a7e27c84fb0105237e008800d11be103a0a6c6ab121502be057814c921713e427d80808e03242c51f441188b2127c208445388a60f5c20646ab89da1aac00b8e9f0e02179c756800f0266060c2a387ad08f23a6a756c2971d4708fc0dc4e6b87520eac00747019d3e1aac00b838d07c6103c1c4840d00ce01a46f7845b08ba114c7358183001e017c1cf83a91d4618d40c1800f07520e7c11f805f0af237bc009838d1d5a2d4406f81b9037607a410f84f301ee04644e88701139a3abe71586d88e032fd442a8853164a2b942ef87430e013ab66f78579071a2d245c889d09d4708fc2bc8625037206ec75186ff10f22c7c755c6d713993a8e5158a391ce628f2735cdef071a39c42a38133068a003c02f829b075206e45d781bb0c6a39aa74fc6ab1d4618ac74f4ea985360a4c32b4ea7931228f44d18315131228cc6af8a3c9d3f1aac7518453002e0f8c20783891d42019c74f8013001e04dc14d85470caa3a9c2798baf0b4e3aa439183ae9d531c640dd838d1cd72fd45a48beb1cd52d265a48a3c9cd739ac5154ea7802604dc752c7030a8d2be615c8af89d47005c206840b0bce126c74fce9f1d43060c0bd85469d3f003c02f8293037105360a681369d3b23044dc4bcd940e28cc5e689e48d5713b43554b5785662d5a355c0171d3a1aac2388e9b8c56102a73ec5c50bfd2a2e5458504995f32bc4be46ab8d5602240438e7d076d0dfe1bf86f49cfb3a742f386ab0112021c00b80130b2e3a6c09b806700ca102c22984590c3618cc26986b5049639f274ec6ab0112021c00b8013081e0e2403381371d360eda73ace7513d90ee61dc86f49d37165c2a346ab89da1aaa74bcbf51d2d3a6651289fd1446276c20e81ec9d2f177c483899d1d2b071c4c14b49946a289c5178a3b11162d244834e81947a28fc36b8a93121539ae5fa8e9b0e862fac6a4cd4914691d0e512868d14451aae00b86ab0c6a18a420646ab8112021c00b83e30e8618ac2f3862d0c2e102c033849b1bde1aac73585790b2216247408e878e360ed2740c08900260e3410481b9067e3a1c73f8e8b1d02278c50287ff146d3a0637f88790fe22c7c36b89f30012287273fca3d147e27dc73d8a209cd71d0c00b862b0816126c30b862d0bce022473f85469ccf1b5c51746ab8c56165c35584f31cd51d0e00b83e3081e0e24206806700d237bc31086391d2e399c2c485430e8607a40da8b51069e0d9c39347438af20ccc0448013071a3a0437a8e870e853a3e74789a29ccf005c1c48e9707c6103431086391bde2fd41c685471cce0d143458e9903763a5474dc6fd10f2207458f85df0dae289a74cc0891cf93a2e7458a309d133a2451f4e978b2e1aac7334e95947a3a4e5f58a2a9d2328bc4c08e8d14453a3e51e898914563a360e38bea8e872fd43a18e890dfe21e440e8b1f0dae28d44838a269d17240450c8a2f13de266c56089fe9d1328f44c48a2b121e14e44d14e878112021c17280dd1b520ed270cc3231c311d0e514890d129628c44c389a105621d0a742ca3f140a15ec50f4e779cee27f2741ca190af627fa740c33f1cf939fe1a28e7c97eb2fd451285c5144539f610481b89cf7153460f4e79940615ec50e4e778af6285a73ac54d142d39ce2df8bea9ce3151c1a086f49cdf0ac417d4e6d8562357a735c5e7002e102c24d849f0a8e134c1a2843d0c0e06e2734c54d1389399e276840f081a127c22984d288af115c732c49f081536ae0968155069d33866d58af707323382731c6691cc3097c5394e5f80d6397623c8b209cb7195c33a85ad175731f45d54e5982fe05e41a84e519ca2387a1c7c38f0722294a72bc1df1cab0c6c1734e3b801e38ea729c2ad0c4608a2444c3f1111138be03583791c5d2bc60e88af09ca32b6436e4e4f8c5a333a726c2c115ed392e30586150c3a0812724c1d31549391e0ed82e69c8b0a8c11041218d4a0482721c4370079390630c86109c7f185435386a9001d38f621b86149c770034008884e9c731e1c3a84e37890230e2579caf3069138d6008800d001e0062298c4490a621132591c319007e1b8459181049c670c6401f8aca9c6310b428d45b98096046408985b90a6914ae15286ce84232f9c5ff852b0a9a153c2a581c9042100ae34a802a9b1b37ec6c647ff8d1a1ffa44ac8950dad38be06a82e086f30dec1bc806a9c5b13e427d88169c570c444ac4e2984ca) (ReplayFast.packedGroup 6 0x295a77bc3b908b202bc31686f50e361c64475849b1ded02be27680ae9ddb3b3c5fd8eec8f5b23043d68c949e67332c09b4ed187263b425e6cbcd026d3c960738cbc979b1b5c4298ae5199504c651e8a39146626244f28a070b8a0c3c20e8130815f13cc0574bcb8d1a301209bc9b51d72260a098cbcb0db902be1dc862b1d9a116430b862d02623c942f383e30496361409b8f2d0dae15e442a885b10a6151c577882b15ca02bc7958dff1b0e2f3209bcf250772185c31684590c56092c09b8d85936e28d44c28a2f057230ec2e28d30826f116479283b90c56185c316824b02621c947668d85026d092e4dd8a391466262415c81f50b8a092c3af4f318af61ffa56ec315083a2b72797c68d15b22d7a796cf2d1cce1b5c51a89e10ffe280a796c85510a62bbc57286fb1e561a3451889ef00122862795ca37143600244f84f2993963c9e34689c89d87142c6ed4e1194ae269209bc54709f604da6c2c5791b0a1b5a098cf2508b20ee42f3862b0c2e18b42768130979b2f347418efe979b2a343468caf164e15ec70847ad95b237fa125c82b179904c604387ad09e602141f1840b00d2092c10481b900fe04c42a385790b1a39fc76186d710b6214c4158ae511ee37fa0c0c9b9135e15344d44179830205e273cce7914793b0e4db83931d8505e60bc85469e4b13b41dc862b1d9a23aa75cc2b9061e3ae2791c9af0af626aa790c6d710aa2bbc788c9bf1e22273a22cc70908b12a2e54589ea88b33c6c22c4f1f86760ce414082369e3b264400489969e3716640a6871c88b313b422c4f1991fe2692562cac5112d2f2e42d882b177d2a5619781128e2710745df44598772179c0a68a950b1613ec3838713179604dc2a384cb00f904de09b80670296102c22d84590b752a561dc814d07c613ec54a87331cf61adc5a4890a9cf70d540078e7a952b13cc27d871d07c618ac30b862d0816019c02585350af21c440cf80f7139e2a544db8a3513c228bc501841d0b8a3c5e15c8c4e952b1b5c4298b691e2a1fbc60f80b71e1e153408a8a949e2b27bc4f38b8513a52f2e5e5890a9e2732ac49b4f1180122712787c9fb0a9a279a786ce3903953c2e3f78147183d3c265fa8eee91b701e45d788da9e0f03a41c240ad815a00e2464c33111913c162a68a189e07195414a86589e03295c4d84eff91ee26ca77eca410db13bee0e781b89df32b945bf4ef7800e23044d243b987723bd6276838911d53bce1ac833a9d730e4c6af4b499bda195a093c12702622d240354e5183ea3942711cc9b164d35ae4e889c117ae27125a4ccff00fd2aa65028a31170a278a3c6c2b115510ee61f183b909da13cc27d878d081e10341c4806700d2188431c8b490e361c646b585470af22744711891310f22c7c73386d703ea26126b5c137010a01fc12589d10412388c0dc81bb1d7235ac4c24eb997ea3ae2711cef3146a28745178a030af6388a779c6d710b620ac4e58e81951a27225a4cb491d013bc61c989b892070e4c4814b4996922fd47784701945628e451f8701149e3112778c6d710aa216c4158dff1ddf0ae43964eed937228c46658a36920726c448189b4969326dc1c98b48877305341f184ed0e3a10342c587090c421c441dc89ce9dd7071c4d043b993960ee4774ca2713da39d460f4e73838e39ca773c9c7188a272a772c58909a53b8e18589989dc328042bd8a1a9dbf28b473689829d4f268c1588ea69087210c3c64edd89da210a76dc9b7181e267a76cc30f1abd3b5e2b0806a829b13e40a64ed59706295a764c15702b20b920a6c4ed02993ace4d580e712ad0a6e1bc8e56829b0a6c0a688438c56210a756cd5713992bfe57f85009a9b307c4df48ff86b22632382c7b1163e1b644db89851a9a28ba355cea9076d18be1bc82e0853713b414d43b991fe2a0448343b38dae215458486ef139d0a6e14d814c868b2084540874110b61b5c28089f2853713e43c64253857229320a6c4ed05361aac1c6870504a613ec0a6862f07fa0ee20a6c2530306053414d8ea90e0a1aac1c68ecd0caa134400886290765094e0a6829b04a60d14725c62b1d99292e63e82e4853713b414d47058d56094c1dec4fb09f20e8c431429b84a60534355838d07123a8427d83450536195438284d1002215e420686351d650a6e14d8a4b01010d162a383450cb10ece00683b884a713b40a68e4b1d521aac1f183bd0306094c0088ead080a18bc764892d06fe0eca764c183001a00442bc838d1d6600341aa80111d9221a21dec14d1c963aa435583e309f23ab422d8459080a18bc76984fb077a0dfc4314ed389f601fa1dec86910c2020c4288c1f0a9a36d42dd83bd10c53ab67668ead08150ece38183b29c971aac0a684ed1c953ae65f589c69c970e247508e4b1d3e0e24008840f1d5b01a461c4e4b853619521dcc84f0af23ab20a6c14d0c520ee23efcbfb11150ee6355814d0772242c75c838d0fbe392a759c8511722213a725c4fb09f23a7c428884f109a00f436b885315ca1bf4445868b1c96025a756c6ff171e21423efc3a30fbd3a6e4278019109a212c3ff88169cf724b46da8e7b10d11f7e1d48eb91d590ee675983b91d351cae51e89e51312268c5198a0712da1074395803f0fbd3b164ef8983145a280476289669da3222c4d982b306b2190c5d24e9b9d363ae4355890b076d)) (q (ReplayFast.packedGroup 6 0x3c9c39589c8869b09b41a64b7b945e07b451a44a3945e26145138bef133d02be05784a309da2dec27c840e981b0e4c4e84a9580962a525e9c97913fe28040fa8e7c96f713b405784a30c5613e42054b539056216c7564a9783ea25da545ca35183e27c2544c5c50c0129b601e80390a35298e5a98500815f13e405748359372278c5188a05143e10742bd8f168aeb15d450d44af93be260c7198966894f1b242dd445d9322071c4bb44118822277a22dcf27164d115e4e08be512b1114e00882070539111e4ef8a63082328b45c28a00881b1ba4283436d861e25ca1a2cbcf12fd07a679486fa83371054544417982660d420bbca35144a26742238982829b1334268861481c3080c00740af89da02bc79e8629015f13ec27984ed015e129c0a683e30336103c20684110712114c0338069090e116c22e80df08ae0d1437a835306da1c2477a86390e321afc5fa81e9095e069441a8c9b0dae2154429885d164a2da43b9881301c204cc0bc85470af205dc789811515aa271c4df89c913822fac2ed8f0b0fde362c287851104ba028420f8a6c81c313b4279883509f6037c0cf80e0906b2fd47478985144e267c5178a351cf2071c6c1868d1b4231ba070cbf509e63a3c36b885315ca03844cb899317062f5a070c4ed09e61b5c42d882b10aa2bbc4298bf51d2220d4269854306a206dc54580e1022a271c4df88e714c2071c4a948359d4607ac4e388e7151a3a52257c851107e20544048e7310990d16276819b071223ac0a680af0336115c276840f00d2129c206863903d2019c229838908220f8c5fa84af1ba22fd477483450bce3a5c40c882115ee1d047958f1d058a2f4a2f3ceeb130d12be276840d0c7213ec1f18851107e2054746880888af13b40cd86210819111e0e388e68337185c0cd443d96f6229a0cdc4ed0336116c76684f309f6129c1f1843d10a220fc42587c50f9238b400c830b083a1b7442a885b10a60ac45c5882b16d2335c2238b851836213425786550d16381221ec0af094e179c0cd845b09da115c76684f30a6a1c6421e840b00d2019c0a68def0c5a1c9427984ed0a6a2a5c75e838b0ec63a8c772868b0262273436b885510b6214c4158ae50dfa27244e58e7d05e6335a395cb611379066e30b85e709f613b425383e30c56102c03380df0e5630347338851006e21a441f803906161b7442a8aef14c220d408a819b10c5399e05784ed1d9a102c24f806900ce13cc21e84a7029a37466e887250715374675e87631d461afc7724c0d8e5613ec27683e31d7613cc27684a70e5618ac76680af07c637bc3168c0d1cfe3a2c7968e790dae21544298aef15ca3cac3468add17ae279c7828c1e981b1cac2768e7a8e571c6405786f506da13b425384fb0c56102c03380df07c61cac428803710d220fc01c807f0fde03140cf811510691cae27984ed015e1bd41b684a709f618ac205806701be3b342f3814d07c637bc384862d0d7e012c74085790a8605dc1a8823f036e1cac08a80e102f2303454588531aae399c4f08a03147a1ffc51a4a8b8af22b945b4851114023744503472b8e5627345458d569d03012c27984ed09f6037c2a381330686067c07b811509e613ec740872a9517215442d8aef17162a2c7988ec49e4309141a844a789da129a78dc3671b893a6e4e388438cbe272a253c843094d308651d8a3f1462281451b89e30dae17147974a978b161c72253ce9b081a18d425345758a9a27c2253ce9b081a188474d80af081a05342ba84a70c722a5c2798c2097a72f4c4834c2196a20f8c27d840f090e3aec6f7806900ce3d146108b511bde0f8c7908ee8952f053405783e316a213ec2538f1b152d0d1677485df17d60d144f98a3b0a9a2872774cee91451129e74d840f090e01a403380af16a210340a6857509f60f8c2798ebd0c721c3c2538f4518423d0a7a2c1e5036a0d241b38f43938e3c864e88bf5139a26fc4e086d710aa216c4298beb1e162c944158ae516d22c5c7678021120e176c6c58943145a19ac55c88618eda29ca253c63f1bde129c4288869102e205401687c50f92218400c85bd183e1b5c5f5855710aa216c429885d038a1d4402d872d10562da43f2875711893af6099858d0a8d3a6e3148e9a9d57242c1244e9b8bce33ac74d4ea39d46003a74dc5e7015e05342ba84fb16a20f8c315840b00ce308473d8e9b1d5613cc73f8f2d1e4239e2755c4fb1bde218a74dc0af029a15d45a884fb0bce18ac20580671cf618b41f184f311d63aac2bc85890b1a3a6c007823f0a860d42755c4f309f630842a38ebd016e3aac09889cd0dae1fbc42d89ef12ee3d064158c3a9d7b0b941a181311d0327344e58e8103d606e44314e818dae216c4158e809cf71c3c73d4c2186ce36a46104e7b9e3602bc27d814d07c62a5e75e871d0b2e150c54b8e7a9e7f1a7c72f4eab946a1fbc4f8457589360e2463e85e706920d2c52581350aea08f411c8eaa9e7327142bd89c091df022447740af89da02bc79c8f3d8c6a103279dcb3d1ded3ce631480ae9e6f3b744f74f059e1e281276ecf0514610ee617282df064a0372057c0af1dba0ee256ec9d913f6286450d897d132e171456e4ef79e321bba22cc07f00f902be1dc861708b23bdc1dc80af1e6e18ac38d89d109e6272c4e28f319382272479889bc9e6f1c640574f358d16) (ReplayFast.packedGroup 6 0x19e40ec800708f230e223dcacf1c21114e3ee887a826304dc2f1867f0262114c23d85f103c2076436f8c3906ae11e4003447b88f61cf409b447b826e19fc098871b0c5a26945e689c888a704dc38c867f026218b42f1847b0cfe114c2f8447b8f5a11ea3d3c31b03be2fb42f8471381aa0b9a382c5c70bf91b3642a8b09163e0d645d2865d0d990be620e82f918350ef6185898e82cb0c2c4c84137877a178c09b867102ca1c142f881e103b230e42408d548e0b28fc4dd862d0ce2178c4d182b306b217c451e898913460c540dd8b0482cb04dc33883bd0bc605942f881e103b230e42408c990bc6059409b86710be207841de81d90c5a30e424087051c5a3ae427d88088e0b13ec4004165877a04dc338862d02ca1c1451d44dd8e721fac26e4705933e26dc159835907261b344c283070e091b363dd8879066e1bf4329c22d186905961de81370ce218b42f18164820f05bc083464386b20acc19b438387260e0a2f2c5c91b8d16e60f98d5082cb32544298ae50b7205944d945b98b72295a0b2c78d1906325442a8b29158a214c532885b1056238448f8971131607d46af82ff073205942dcc68b11a5059659385ff1a82180c0d785c70786028454182d4820f059408344dd8892112c24684dc826f0ef43168137137628cc51c8989147a0ae41878de4826f0ef43168eed077a18b409b448b86b60d7419a848b196104de6c281370dad0d561878970826f215442d8853163e2c244158ae51bfe179409b8a2d05720e4c1aa86430dd90d56516885315ca295c480893f057217941878a650a4600ac42a87b916120e4c6b488bb06ba16e45d183550aaa13b44f74137987604da2f1c5e3015d17964c08ccb130516e649f8901117628b433282b90a46295c0158ba2895f325442a885b10a62c7c584882b15ca37fc257899d1336158e61d896e895f3ccc7688a2c88f71e345178a35130a267c4db8307187607d41c98c4688b7151c329834e877b1b0c098435590aa216c584882b0dd63b3a1a1c20713c50cbe1d583a9001a0d52134c6d7088e27244298b6910aa2c24134845b0a1e3c12134c4af13821bbc20e820793a615344ec41e3826202bc2f881e303b20ef405785f103c607640f08269065e31f41b38131040e3aac1a84207826a04cc1a18e9f0c5a081c03e86ad01020a7423a86cd0bc90cbe755834883c702bc2f881bb04d218ac3168131110a158c0f1801311f21c445f7812d1b560d441d584ed065e13cc07b85b90f4e11ec36b89c110aa216c41589c90b8a335c158898f0e2625ba47cc0af069e1b24096806b0a8a12a22b1c62d110a04c413681d715ce3a7c1a48355871a0ea41d5809706aa208c5a98d5c84d304c405785f10e2209a40ec854189f2134e27d8862895f278c20e8a0488f712bc516445b90b620ac42a8b090dde28c44c385c5177d09a6388870f0c5a22141348563108215041a742698e1e13b44a44131815e04c413485f10866114e31686bf110a195a134c26911f204c2134c1310e36273431680af026217c421988850e321c6c13481d703661b7c37a86c90d7e1b2c1bb806b095211c4229838d09e6355c4298ae5162a3a0c4458ee088a70d4414e8133001d09a63168131015e17c4219871b193622140f1826d0dea2b9c13485790a7a0d341c6845b08a510ce5a881e10dbd09a605781310be21c6438d862d0d921afc4318d5710b620ac64d843304d2355c4298ae5071a3ad2229cedf133909a60f18269110a0d340998452886711ec2698413086636345168e8308b536360f689ca9aab13ec4274c9989f621425bacb750df9217e05785f08a2f0e3464c86fc826302bc31681310a2e35d46d08e3b10be35d46d08e3b026636347908d549b1b0e347534d558be20d36442834d03c52a5618e8e2e8a2f04c46d08d750c5618b4057851718862a5442fc5f103b2217a54acd751b42310c2f881330376221432c8d5508f2078c0358f211b5613b472c83a102ea2a543d34d5584da0d3a621c00d06a9145e098862b0c5a02bc6aa85f103c20764279851710bf13e476945179b4235d404b8011001a38d43e48809109600b420e86d710aa216c4298aef17162b945b4889909da2e1428b8c4310d215ec34586991b1a36d432a8e5f0e72360c2a283710fd6217c225803f18c6066406a815a9aab04c46d08d750c5618b405784f31aa92ba61c6868b15d1355636b8d550be1310e42d882b1885355642d882b110a29bc32b868b15d20e340bc8097001e003471a88091aaa212a6d0c6a31bd1360e2ae8ed69aeb11fc350865495bb1c944e447ff86be35d23cdcd390ddd1cae1af86ee8e2f05cc3cd82a0826313b4315862d015e1cac2798717026213ec6d086d715b213e427d85f103b2399c716471782623a2c3ff86d710a62da438b8a01143615ec20847178dae214c572885b10562154577868d03da2a3456e8d830df612e4782892f115625e44f389d51326160469984170e2d399e4048c3b1099252603489489c0b25f461d8a1a8fff278451a8a031cf21ffa6e8c0190af621626c1cbd715b90a4e1a5834f05260922395c7250e551e9e51789f3130a27844cf8969060e0ac40fa87a6895f260c0fa84ae8e5713ec315862d09e6360c3954da18be213e40ec88509b0702bc2f884f903b2218a5f7c26d07152d4e1878e6c8e5727044e5813116a6))) (q (q (ReplayFast.packedGroup 6 0x19ac545400380aa040c0018c011e25000e0818055026218f4220800311da27d445389eb0dae215442d885310ba2c7c592808b10562b944098c3d1ac607cc5a58a8a96a72d2c65886fe8f3735fc6584003861e000a12cc5b501531f9c26d400380aa2c9c34581770006019c72e4003826218f42208055020609642de86d910a62da4593869715ca1bfc3cd8177193a214c57286ff071a16f442d882b0ba621545928b4310ba204c5848b1f0116358c00183cd132e02a4456c9af0b5732c42ab8d7c84b316f436c885316d221545928b4310b620ac2e98b270d2e2b9437f879b10ba204c5848b1f139e271404580030799040e187810283df29c46fb40a986f202a452c410382621b6442d8b1102ee18f402a8c050faa1b642de885316d22b9437f8725139e040c3cd89c08207214c57286ff071a2d2c2de885b1056174c2738c990882142c0018913131a02f663e80bb869602a61a4812d17dd0156098863d16a607bc3308cf7061e1b6467180550e36248a02ac85b105607cc2de85d310aa2c945a1885d0ee62c445778719088202f402a80591102071412c8ad104320fac646857f0b0222b40b98747008602ec28185ab0e5a02a408140bd8e32110405e8c8c83df2d4c098863d088207bc4c089ef14621b5c42a885b10a6217456e8b0916222b944098a191dba2f1c2bf85810dde19a43358c95183e0c3c13dcd1d0dfa09ec1428212983f176460f4c95920224fc0b98c950651326633a80af17d907be5a981310c7a11040f7889311b2245c4bb898717ee25f42bf85810dae153442a885b10a62174584808b10562b944098bc70eda19ac5298173193229c43f38ddc97ef1c944b941ef8dae2fdc5a981310c7a0c3c0f74c998afe16042a681731a861bbc64ac7e70286143626d85b683df216c42a8b25162211040f7894b13ea287c05e8881038a09646e941ef90ba204c64a8855164a358c045885b105607cc2de85d3168621744098b09088207bc4f5857f0b02294c0b98a710fce154c26d86ef028616da0f7c855164a358c42d882b03e616f42e98b4310a629945728aef0882143405ec85b105607cc2de85d310aa2c945a18aef0af615fc2c080bd03de1d7264ac095012224ac49b854d0b6d14365e68b1b0a192fde36b8b5318362fdc623c725139d07ce0f986991c3d30d624b85da97ef2fdc3ea4c1b8e4a248a602c093011e07d410b4bf790aa214c572885b10561db45928d630b522f3458d830f10aa2c946b185bd10b620ac2e98b4310a62994577850c97df08f40354bed8cea11e42ae84a88fab1c944df408b96122c94334808b1271174e01a80330c01000e2de8855164a1eec6b18b4310b620ac58481c7068a177c538875107d61f5400185d30e612f362de8855164a1eec4298ae510b620ac3b68b4316122bbc37c81711c3e17f401984b915061cd25a9c13114462d4c5e1c71b138d2d4e36b885315ca28a44f688fd127622dc42a8aef16122c545708a171cea15fc2c08bc70dde14042818a5304be12545e14b158d321f3a582c495183d2b8639289c6953b11e4254487b892a1baa1a2c3611c0507be3eb800282ef04c40bb834503de13b443d4a518aa22942545c05b14e21fac52984db02c616d243dca2517ea21ec5454a9984c62482545c6d710a62b944f88a37117e24144a182c310aa217458f8b251612204c3dd89cb079a1c9450d479b8a220bd452643cd978e153461e8d610f3507be1a28a2d026228945fa887b0dae21544298ae5146e260c276830f164a27c442d882b0eda2c446b18aef117e24144a189cb079a2c6c3928a1b0b0202f403b81bf03de1e7c6cb4a838b0a294c4b78a70817b160405e450d9abe07d415d850c879b27c45928d6316122bbc1e6896f8aae37e43774003800607bc21186008f770fcc33485da8a1b1804180850d02de1eea1e6c9f1117e250c37c85fd1b5a0fcc2aa8a8a868b05dc09883451302288c1e68b93104a22ec480893f05862c945848aa3120e31145db81c5092605245c787c18e6e1f0437d86ff0d2632c41b143cd94461b5c42a83cd104b198451843cd9176240449f8b2516121d645518907188a2edc12d84930292016c5d187e5079a2a74015858115ba28621e6c4b507990d163468345104a25bc60244b38df621dc3ac8b0910f220745708aa3120e2edc54e849304b605242598cc1079925be67b89171126261c36b88f990aa216c4298b25161220ac5728aa3120e31145db81ed0eda222c12d8493029236b2412c30f1049234e5928b091c3920963468e50868b04c44bf8825187505de0bb834510f71c6c4e5434582ee0d14330c71b13910d160bb871b0689158e5fb86d8868b04c46ab885b10562a344298ae511161a3471181ed162221543ac8b2519362fd44e3856312e619f414284b91a420e4c29c81c70cc105de0988177146228a44c388df13420c54728417782620d140bb47bb817a1cd20bbc983133a0c5436c885b105621545928a2517ea14e43358a2d117e24144a181771dbe0d845e7839b0d2e334a257c82503d90d1664a84af10aa2c941a289811336288c28bc1c715450d1664a885b105621543ac8b0917ea1a3428b8345176e197c1a98af28cc306bc2ef86610f261ef41e581ad08da2a623d6c429007904de4d9868d136904c609b871b026227421abc7ad03c21b7c1ab47ad84da) (ReplayFast.packedGroup 6 0x24dc3c482b31b622f3436648178dde1bac12f883e8b072e9c05787eb00d613ec09d85a910a62b9442d882b10aa205c279858310b30acc1c986cc8b072c245778b251336263c4c8891b112e23742c18992902f214c572885b1056215458489a91316226c470891f136620046d8808b0eda16cc5d18bcd02ba2c6c0b94019839e116c001801909f618e4161855b10aa2e9c10687890af615fc2c0881709e63c1240bc8551612083431c8ba705861e246bf86ef0dd60d4c12f8669102e074416f831b127116ce6ba85b3001d1e265928a1913b222cc4f5893710b216f404583f1034a2e6c555866b03961e2478587548ab7215458489a7135226bc0c089b30ab62d24377421f82ae3b2410f82e0974f005c71b481790a62b9442d882b102e00b43e487c510c12d26334885515de269c4d4889b123e0fc42838ac1828a34e200cc4fb0af2360c27c80af0fd601ac31c84f300321afc6ba81d10c722d240c884a7157b14ec06a8ba6927335344de83f1137d00664298ae510b620ac42a8b0915de2c944348817005a212c3e487c50032160e1f885bd01161db42c18beb1272097454145b38d462d220e7c45b0262073c57086d710aa214c5848ae509da04c44d88a291cea16cc6078998839f13b40e7483f8dde1bac3348abd0afe160441f8c0f06ba266c48d889711ba218241fc89b107d2af64d78c0f132d20fe4c588e1123e2b044d941cf88b62af40e784f31d09073e00186d710a62b9442a8b0909f216cc0e784fb107d073e1558cff039e1a2c1a986ef14ae06022d9c4f900060aac27d85b30302325479a8cfe8b67076c5f881cf010216ca55ecc9d000520fe41f8801102e0acc55e41cf839e08ec1394c9d8e4a1b5c42d882b09f213ec431823b19fe3bec34581eb1c3e2722226c04108992fee4f18d2f13e916ce03f8083006e00ec110831b00f9116e2bc8131000618e42d9865d0b5a13b409686d710aa2c94584845b15d228a222dc65d0dd61bb42a4835308b52ba651889e313ea0fc449c45b3826216cc05786d715d22de25bdc4791bdd2ba64298ae509f21fac5bd806b09f604b4574881496f708f45fd4b7989e639da2d9c4ed0b652b0664b88608b67000c31c85b30dae21545778b7b0b661b5c42d882b10a62b9427c85bd0ba62de45608bfa992b21a42a6885897f7195c32c868b0a8a1bf41c683509583091427984fb1d0a006441f8869158221625bcc0030c7216cc36b885515de216c4158b7909f213ec2798bfb048a3742646c0671cbd2fee5d584790cb12eae5d5806a96f30aac27c84fb16f22dee4ee89ef1dba29f25bcc23d00d216f45bd886319fe3bec3458b7895d309147908ae90cad2fb66d0800e96f70da407e827315ce06ec0e78be310951fae2728bec80ab0dbc15580548b671afc39284f909f6195c122886289473b4c1da4055847a076c13940038d86000c38d8c8c8007000c02a84ed0945157e5178a350d1a251c46184b30df62fec5bd44a393e604c45138a3b130a230c4848947145e28d432f85bd1876209c5928b090ada241c3dd8c4507d6155c454405589da000c2af899f147604c45138a2f0b7a26144a38909118618f422089f315a2015450e854d1126220425187f10ffa2fe40f984f3140613a468c850f1a6636cc37f816d0709128e408886b10f2325c5a586fb00b629c434c87eb14a6136c0b185b280ab157c098863d000628bc5688c8d13e628ec51385bd130a015443c881d1ac61eec25140558dfe01541c989b68947267c5138a2f0b7a251c48488c310f221dc40e8db310922c2425182b7068a373202ac4e719320da402a86fe991b000c4e64a8b8e4a27322afc4ed000628ec0988a27145e261431e89f3139a1c9454589b7191a16f42208c950d2e2d2c2af8878992b287444085bd112615344a388c3193a21dc43e8b09102635fc02d87eb192932762de8a1d112615344a3890911861bec37f86990f3621ac437881d10260fca64aca1d09b616ba646c00315a327343928c8c9103358c335888095170d9c56880bd14b20d2423c8a8b0266090c6ba801095a335d45684c8d89e639e2568c39f0742310a545cdef026a2142449c6690f7622065278bc682ef23dc4d7400389da000a02ac38d0175000e098863d00aa000c5118661146227bc45d8901127e11044e487250dae286476e885510a6217458f8b0915ca204c61e8bc70df61bfc68886690cd60a24545400380aa04c40bb863d00062f0c33980af15a2110438c888112ee1b5c42a885310ba2c94572881311252c060068822912725f448b88d9112616f437d8b4b0d320fcc2a4854b0a9e2fdc54588c1049a25c4580806a91031c6433980af19c62b4422086d710a6217457288131e2616f437d86990dae215442d885d164a2ca441588130ba62202568c67308f2138c2b484a891032d2c5a185bd0ce632341f985490a96153c5fb8a8b1102071412f8ad109fe0dfc64d82d913190fce2d885af02c605cc3f384db07e612442ed4c0588f2138c2544bf7800e1bd2001c055026218f42208003116e24ec47e89ed14522b8450b8e750dae2154429885d163e30f45848ae510262f1c37786fb169616bc12f869909222a2a081c5f70a1d000e02a81310c7a1104001889311b2245c4bb898717ee25f436b885510b6214c42e8b1f187a2c24045882b15ca204c5e3876d1696)) (q (ReplayFast.packedGroup 6 0x112a0e5c63f003204c400186390396230c4848947145e289c4f08a3b13e616f454781ef133e0b3c3fd824d13c10b3e1f885bd164a2c2455587bb1b620d140e08ba30ea21f84237872d056e1cc420b83d483df28ec4f981ef136e328c4f985bd0c7227841f88b2515de2c2455581bb151628742a686ef0a0e27341a980b71ca9093e3928a1c83df18e44f081ef0ff609365c28d1e83df18e44f085bd07e22c942ed865d049d072e31f80190262000c31c824d03de072c1678cb313610b3e31f81ef0b7a0b3c4dc89a10566297a167c5bd0c7e0b3c54783cd11da24ac45389a913221b5c159835910aa214c5848b290f72022c5728c0f03221bfc6b38cb10f26051c0a082d703823c7a1e6c5bd151e0fc45f186d70042215442d8853164a2bbc584808b171620ac5728b9b1a7a174c37f866b08b616ac4c542cf914623a449389a713a6263c36b885510a62c240458ae503220d145a941ef927e22ec4ee8a2313de28c44cd86d710aa216c4298aef16122e2c5728db1068a1bec37f82891b1e2e8c41d869b097612c45e241cb8c72072c4ed86d710a62da45c28d06839718fc31c85bd03de231c4a589e313ea072c4d083f117c607245fd84970d9907be2de863903de1b5c42a885b10a6217458f8b2510562b944098b430eda174c5a58f13059e1034572808b16122bbc2de83f117c6116c1e68996859f0b3c4e941ef8c721b5c42a885b10a620ac572876d16961bfc0f7840d15de16f41f88be308b6122e392898c88b72bdc164850483df274c4c7892711d2228c584808b1b620d140f7424d8c7e006409880030c72116c126890d129628c451489e313ea072c4dc85bd151e2f8c36b825d10a6217457288130dfe273c6b387250f8e287c66a866e849b116c00c8131000618e4245824d127e240445d89dd13de26cc36b885510a621745848ae51026064437d86ff051227241cb87251dba28646cf86ee89170b0c31c88b7127623f44ed89ed0dae2154429885d163e2c245728813138e1c9450b8cd50799093622d82c3003216f42458a8f049a1b5c42a885b10a6217458f8b251612022c4158ae510262d0c2e986ff1e2613944f589a90a6306443cd44e58dfe022c5848b250b7a2e6c33583cd11590936245845b0032000c31c84a7049a01ac09d8b8f0b7a2a3c37f8725137e16f41f88be30dae008442a885b164a022c5c5882b173634f42e9866b19622692126cb8f049a16f454786ff0e4a26944df88e51246227c36b88551612022c2d5448b8b7a0b0c00c80030c72122c39289bc894f139464c448b93a6249c47488a30dae276442a885310ba2c7c4498b0915ca204c1e6445b8006015400c86d710a62b9437d86ff0d160e3464680bc881b03f44df42cf86860fcc4ec401980322b42127c4f909f6214412286bf0cad015633b8054839f215442d8853164a1d644158ae5151a07b44458285097206bc20b87930f7a2ea41c981ad0cc6093c2ee401989da00620c8c66b1aed006600c813117ea000c31c8191116e24ec47e8a230e86276c5128a2913da1b5c42a885b10a62c243ac882b15ca2a340f68b6111160a1425c841702e206bc39a87930f7a15345e386ef0cce199424585a283972e645744191826200640018639039e1b5c42a885b10a60b3c5fa820d10aa216c2538b2515de2c245c5819117ea215459284a70f76214c572885b10562c2457782c30396156c3c8857f0b0235fc5958bc7161a250c4828a2d0cd621820e5c2c310aa2c2459284a717ea08342d4840d15462edc622825b039510362d48855164a129c5fa89df17c62e6c0dd825d08b5073e00c813117ea000c31c820d0dae215442d8853039e0b3e592882b15ca231c4a58a31146e278c4fa8ae9151a07b444583f11772198c16741cf90aa216c5928aef16122e2c253840d032306442c1854d13be26745cd8db1039d103642a8b25094e1eec5848aef06660b0c2988791165615345e38b0d1286277c37783f1158210323c8ca19143622cc49b88f88a63215459285310b07197c6cd8b9b124e23e44ee453190aa2c943dd85a910a62b9442d882b16122bbc4a18905117e28b44ef876d17c62e6c12e8bcd16362a0c686445b85862fd4106885508b6072c253c9ef13e224ac45388f88397215459281cb1b362e6c49389dd11f2277a0e5c55710aa2c943dd885315ca216c41587b90cbe1ba44a188bf145a277c4da8ba30ea22f343b68aab0f221e1c0d481cb057e0cda22dcb0915de31145f88ee713be27c418d83f112390b3e1428f0b1b59073e32f8669128622fc4ef89f107e2155c5308a710e921fa4020853083232c945778b09188a1bbc4ef89f1133a2aac1f882cf0a0d006636184ed08b604c400c89b114521b5c0c888591331064600c845b039e2e9c2bc800302622de405787eb1b0601ac0c884fb1029064631c81d10b66064425384f3157900660e780af000618e4276801913ea278c51885bd17c61b5c42a8b2515d2097457783f11296231c31f8583143e3284366cf0b19a1160e4fa89e3146216f45f1825d1296231c31f87eb17f601ac24b813b19a1006636b845b039e2e9c0018639041a215442d8853161220ac57280190b06205c0c084fb10a62b9442d882b10aa2c2464a85b302ba1b342bf8d7f0a9a15444f788ed1256229c4c8876d02e61e266d88ba28d9b21545848a1913d6) (q (ReplayFast.packedGroup 6 0x1bbc375841d156a097c4e586650b8a2d842e983ac89cb13cc4e0808f083a2d7c55a8b850c021a3c2be84e5152d0eb630086910d1e0eb454b815d09cb37e453944b19d52195c04c85f0804b36842d6812d00490146001871100a22732197c54d0dde21ac3f88a7c80a30cbc028446f908a26e2223c31511a1023e49f808f124d0eae007801110290e1e42a885d164a2c243ac88131e26272c4e789c7188a241c5db865f1546008c24983530292096c1a48ba3045a1f843258e0d0c9d087e10f89da80ab1b5c4298b6910aa2c2422383ab06863c1410f8055070d0bde30082f715ed0f562ba8a368757271c4e58b09188a27d444489e2843f288c5c289fc839f26cc4d58b85134d014602880030e121c3c27686d710aa2c244e781279dce39d42ba8055937e2cac4e240518d8613b400187110756087c31c805500061c2438786d710aa216c429885d161220ac5b489bd024e1c742bc85931382144402883871dee060473a88ff0dda19ac0e789be870f2e14518412780aa087c31c80030e1e1b5c42a8b2915de0eac38483870d9202bc34f83d5153a13e42a085b319fe049c0ba8f3f02b629043c680b708de27d44c889a911fe0b4a1eac69f18990eae001871100061a7c1d58a750cae090c38e85970b320f521d5c3ab0b66150222dc3a9075601f210fc0030e22087a226ca9713dd0cbe3888002843f000c384800300aa0cbc6ab88551612087c5d387b90d3e1c3c27d88630b66166432b871d045a0e344e7878d1dee060447f8336865f01546ab88551652087c0018f3f025a000c22d832f09f616642cb8c9b0d3e11341a98657048600446ae8823102a0ac4458445b8b660eac790444d80060cbc2cb85990e060d24121807c865f000c38e8e9f065d0f5600883d480ab13b402a43d5801a218a02ac6c300a90ece00680111c6a025c123cb85109501560018711089a000c384869f00aa116c32b83d50c72091c0e889bf0dae2154577846f016e0b941a983b309fe3c42237c5030a0a0d0c1f88e7514510f56001869f0cae015422d8065174e24841ea846f00260cc457a446f88de218a1eac45b00ca000c34f86571242015406a82470b6616646c3871d071a0f52123c0651216091a237c0d11191116e0018f3f043f000c34f8cff043e19520e7cd8b1cea3b742a68181126e073a1eac4b113910156001869f00aa019c0328bab0caa091410fc4fb0902218a02ac0031e7e015410f80af0c7a301403580030d3e33fc11e836f07aa29bc431421f80061c24226800308de18f422d8159043d12ce078803888df18e4226846f000512c64d28a6712e511be4a4869f08b6055c0ac865712420b9222dc9491e7d113638780028847222c179c2f30e590f5611e8ae6879b0a440db820a86ef14bc19080d503321e92164c2c90bbd0b062de824d8616158a0cdc487017505ee0fe8e4482a3219c1104131848a06e206ec15102a60b82001c19b0e3613b400180dd137628fc0988a3d13ee05ec510854d04990afe188896c839f16f439682bf05822c943dd855717461f840e78729120e1d5a167cec713ed093636b885516121bbc51089f7147a1b5c42a8b091afe28ac51985bd164a1eec465894f06b62e8c37588531222307c74983eb049a0afc6f3424d9c9a1ca20bdc72503350376001819b026228ac51985bd049a03740bd8ce681bb13ec06e84f906d2213c162c67516f505ee51f8a2b147a243c0bd8e88849b13b40cd836705860ccc0018a3f026228ac51985bd147a232c4a789f701ba243c51c8b93164a2c243dd85dd188a2edc12d85571c11073e1f5872d05820afc394419b800627420bdc639170e279206ec4fb09f2213c1228c77069e05ec09685ad0b6500660088db4800f004c06e400380321cf400380030c7204c40cd86d710b620ac2798e988337006433080190262000c31c80070336073c2768bcb17ea1b9c4a188bf13e22f8c36b885510ba2c944098b9b04ba1c6450d8cd50cde222441b854f0ea9073e5e589de833700640988003000e2fd42768639049a1c6436b885b1716066c34681cf12560fc469e419b90aa2c945a186e71286286c4f88be3173609740cd854f0a963342126c71909e6072a0d6c7930f7a06b45d4419b90aa2c9442d882b10a62b945a185d3033634bc4f8892b0d1a073a0f7c7490899066e49389df13b2274c44581ed151a15ec2bf858117720a1439c817317461f6421183eb1e15001e0f7819b0032000c0988bc30cc218e427686d710a62da457288550b7a093433986fb0d1613cc32a871b0dea3c543968479137a001c5c283f117c6264c132c2c90fdd09362a4871b1271066e0cd81ef8e7a00620cdc13100322f0c279819b0e323a0a0cdc5bd0e321b5c42a867303361bd439686bf11d6195c23c826517ee01ac1bb81ef0af626ac159899283df26bc1598996839727542bd89d8833714fc4754019826200640e5819b144e157c51d419b8262000c31c8019039613cc610819b0e8630ac74c419b97ea066c49f890111762774516865f0dae2f7c42a8853164a2c245728bc903de31145db81490f820b1457b419b97ea0b3c547824d083a319c36b885510b6214c5928b8b10562da45a1808f03362ce2126ca01115624bc12642cf9146249c4ef824d8d1a1bec2598ec083df19ac5ef825b0dd9072e27681ca811f0254047892f083a) (ReplayFast.packedGroup 6 0x2c245f8863c90b332b447b484b8e422692414c0990cad1d5e0068011001e212a381c41f189d1b7e15481dd10690dfe40b8725039e27cc4db8a2f1406023c16187030b7a17145138a35102e20a4373870b0cf2208c3ab88c10bd210140ee86df06fd20a650e8909128e230c51d854d06b217242e385bd0dde21ac432886f0fe21ff43db8813001233f469987290e620f0c3be87cd0ef220a424683d307ee144c26b8167071e2d5a381c1cf13e626dc40b8a1d0e061c6c51d475794761d5c513474f8d2a1d3a428c37b18a1213e6558d608e5f12f4397421186120842422cd9b11510f4e01a83d28e2f10845b6409381261c5a41fc1f5199120ee1598ef2906f0b0c752447d811211f21ecc3d9155d002e138800a8afb15f47054703856615343814835864e2462414cb9d0b5e16dc2be818c904719e42f54817839e2732404c6fb0bee2932348c69103f639f23f5c57b18f11f6e3388d748f8f028c78f47c1949a27323abc6790bd21d5c2f547bd8cf20d5c2f5479b83c217aa0e7c71509e6073a3c8c4b103be08ac11382a3041508ce1198ba88cc712742f444b183b234ea253c393194d0eae5df8952839f1c840e741f383be0c8c69d41cf8e3e273c4e484a70e1a07cc1d5808f0f3612c44d789ab137615ec3318abb039d12c604783ab03e6129c386879b137e12c415c87908f3719c42f485eb1d9a07840ec8c388f2328843318a1b19ae21da3afc1d915491d5e766873d9e06026432c41f3934a023c25381f30a661cf2258c54d138227446128b7e83e7023c1d5870d094e271425886710bd217ac1fe81f2896325644e089cb13a217142bd8bb4894f1c3425389af030226ac4dd8ef70af6342443244a78756023c4df89c50a9a129c33885e907c63cea253c54d0962129a3a4ce691ded1cf619286e487571c7c1d5471d86122562381cdcb181d0eae386888d0e4227242798721075519be65e89888c7b2a1417044a7931a0acc4e784619b963bda1c1c5bd07050eae4d289bf139e27441c989c1166a271c44f892309d10e0e1f88ec6811f023c38a8050865f0a5c1054247848e25aa167cf01145507ce0ec84d2826f00341d5408f89da014438f808f146213cc4f780510c6a277450c870d146618a451183f11d0600243f68ae51dfd023e27680510c5204dc386808f145616f44dd863513ca18dc4c489f7059e129c0f9832f134507ce4fb8a2b0b7a07cc4e842cf80a21c3404789f7147e28842a6863513ca18a451583f10b7a26ec15c82ce811f014438f808f00a218a451485bd0c6a13cc41a408f89da014438f808e83e70c7c1bc81f2865f0acc0e3824b95ee206455541f387e20b8416f80b703762d120e5c1b30075023e02886290e4213cc4e38635011e26ac4d489a7135e0604125408f8c6a023c451892713b2274c4ea81cb09d223da047c5bd0c6e07cc047832f08c221ac3d887fd0e0625e4186838288c318dc2de81f307661fec337432f8b7a11820f9c97d13f6107431e408f8c6a16f431b871d10d62194437881d0fb61ff45fc8ae510262d945e4808f0ba6323c381897913ce07cc6b18d4306ba0cba38ec63707661fec413866f90ee19bc78287038af62e12337cd7f032216f437586690cde008c0108c49114d19be647866f0d932dfc4bc466f8b7a174c0f98bbf083a106c4978a728cc7272c3468d6a849715ec53d41378cde014431b86290c6a13cc276813713fe27545028a0113ce27f438183f10e92241a09bc66317ea1c7412581370e7a3bc45af882710562c94481875707e21b243af4757872626a23a4c819155a2f4a38ec50b17ea092c09b871d0e7b25d44ef89a708c230ea38ec82916bd1b2615c89b0826f1b2409b868d083a18f44c14703940e1a3450046cd9706268a364c9df0d1a279235fc74314551a3e4f8868d13ed19be38680508cc72fd44d98a2d1462288c4f789dd0cbe0fc457c4661860e267a31ec2b91a622efa317c2b90b6715344a845ab819e01fa2d1c14f00d5162e2498c348b07021c758455f978e2712133c47f04cd156e2a689be8a7f1b5c29f89c88a8305d40bf811a8a7f21544e385bd1dde26921d9c5bd1ddd0eb618d862e84d30aa41e4424793ea2e744d04051800601440f1c71113990146028862d0c56000c1d687090a7e15e42cb85990b26162c27686d710a62da41d981e30d021a0c096824707520d2c1a9836904d10ece3158671004a2fb41d9453f80a20eb4001862b0c5a14fc36181e28a7f1a7c3388db709f2195c6ba824509e63b4c71a800d012e1b5c3e4802d109620243e2841d03ea0c3c42d8853112a20ac5328b69170a05bc5df86030da217246e38c93097a1d7222dc3a308b5091e71a800d012e003c0088246875b000c1d680510c56164c2bc87110dae214c5b489bd138213965c289c8875b000c3848003075a1c72258c5c5139511366ae835918390eb60018711139e000c02885e30c5a1b0c38787110d7e13b431584b10dae214c532838d075a09d4272818106da0ae417d8caf0a9a1132272c6d710aa2c244de885316d2216c4158b8b15de27144e486ef0dd6097c4e586650b8a174c27243ad871a13b400180510bc618b4361870f0e221afc31584b10dae21544de885314ca216c5c584f31382023c1d6818107aa0db415c82fb195e153466b89ee875b1b5c42d882b171621545848aef1392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87615483c9043a09ca229c19318610ee63de89c6876b28d4513865f14750e2e215845e86df16f45da42af8e1a0aba1a1c017001e10ec35d8bae827b0c9409e433f81ba067a191c3a918110abe3908178852b021414a426194ee003a0bcc00b0af20d0430f8715055e247c00b8a77001e16342ca8133030617ec1a88f2102f20d4c11681b5036e1a2c30884130876098463e84330646271c51c882d147d098619189f7140e288451f82610e8a1fec28743238df621dc58489cf11461bb432e8cea85c721144e242af899a1344305429591620d42146c28f051a183211cc291052a1832005c71f0015055e11e86770cad01ee551891a80170d0430f807b123e29dc00580870e420ed2005c2390682187c48f8a77002e1c5403d838d02b20e8409984f305c60e2c209843b0646055c1dc833f18fa0dbc00584e3055e0d0c21ac6090d9d0d0e1a9860d0d1606e416d8343027a27dc5038a21147e25b42a680e710c62e821dcc013069e06d41dc80671d92315a0abc4330cc607642bb815714950c8e009832303a218d21c5c61f0c16184434581b3036e0d3c1a98371154e27441a1c6fd10ee2c2445189ce85c7247c03d87150682187c0ac83a109e604cc11c8017071a0b8c1a781b5036e1844306843b0d160d0c13089c50dfa21dc58488c9139d0d0e00b861f08661af461b42e39082315c03388308473247c38a83410c3e01ec1c6869d048a2cfc11c8657025a056432e834f07420d4c27989d1139e3ce41354261934628e451585bf102d08e623f86b1154108d611c834e834713e427d891c82b3186402f87f90c1903d632484530df901ee279871509f60d0430f80f5010e022435384cf00f6182c21a8083039629d40ff81b70ec60d44096872106a6104c30f826109821974341884302b227dc51089e5147e28ac2a683f10e0105664e788a310d61fc43fe8919137e056405b82e3064a068c4fd8bad12c1068e2a68c8b0a020fc44ea41598c62140c28283f1068503d6390871509f60d0430f891f002e29dc0bc800f0d3a04cc11a834b06a206d40db8611087603d4033815918ad03d61c58635064a03d40d181848c6b18d457a491f89f60d0430f84f9123b00ec01e86109237342c4ef45679c82236a0bcc60d040606dc0bc8566923327f45158e770a1d186630886190c15131e26584c70c15133e30684cf0c21198e2a38c570936198a254c5c50c9511d623a84a888af21e43fe845686831c7c04f400b98fa0d04005849d0a8d09ae64286fe84c30abc130826b069124364818350920f005c661415382a60d2a481c4fb047e13e404048ff95ca2ae2293c2b10a4d1a3e34789ee91f322fc482894314e5234645b88fd127629ca31bc20b04510cb631b832c8ab72c242ad8ef6919321144df48bb9c0a2862455c65f1339228e37786ed07aa197c73a484593962cac4e3432d865a2dc23efc7df03d9027e279809e908709c41c547db95661bba251cd93173911661c68b3484230ac45f287fb1652084205ec54d0af61bfc53c8502813f1c8404f40a59c3631e204fc9c1137e1c343ed80bd013e1c5422c89c9139e2fd44e284a3064a271c2a688430b661bac4358865103a1fc43fe8ae5001232842818d8b07d60294451894f131225b4061884491471fac4e547db8e1a26fc04f871508b20c8c05e89c509472fd425187db139e1534375886b103a1fc428180b718260b8a3edc4a30f7b210c4e744a3942e28ac51486bf094518c650b8bd5145118a615e873088b31b54081809f08b20b1612286291cb61a840078133069e0b1463e445989f61b5422c81028c531a8c1218e5a88b313e4451808108b102f638680bc88671a0463640bd8daa040c04f80bd0c5217dc219801703b22a9c0338ec906e204b45d5834b047e0ed404384851d4110ce2fb843309a517de03281e1154d134e63e806b025a0a4a219c681086617a2251cbd70a9a218c43b40bd8daa040c04f8629115619c46d085eb03b210cc05e84f9094510ce1ff84d287e70c9418341f38c6207ca183cc7d1ada0b840f080d500d502be33c84330be202bc2f5409f938227244e286d502060fcc1838715137e273c4c6870d1246227c34585d113a215ec34c868d18ba272c33887db1156368432a86570e8a01f41f187fb02ba1ef4004850f013e1fb42fb8385056a2bda183c30710f227145eb870d13a122c611a8248860f0fcc3f887b10ffa2fe44e28923113e263438689d10af634645c2850f082622c44b98d4105620c1c07581f501d20bec1cc8384916326f407389590a661c546d183e31e211c1620f8704915b1d1c5d1804303860862455c62907cd22a60d9820a8d6b11fc35a8aa11d3d0fce38a83f2914711fc35084f91542020a1f9c98d139e27044df870d13a2271c4e483f313891c5e37f86fb071a1a2c53a43f38a9a227c472892309d22cd42bd8a7b0e2e16f4158884915ee0e64408881907e518d631a8c80902f27dc5108a3f121e153415889508f7b1204122807e86ff03ac78341cf8b7a2162081c37f039e27cc5018a2f133e287440b8a3d000639e445185bd0b8a289c51a87bd147615343a28c250ff6040c37d48a3839e205c51e89b71cf2216240bc711102d1d162a68aef16121d1400448898636333a433c633199d217e0ef84b1044d1ef633c835710be1ef2113c22b044e0a34105486395de) (ReplayFast.packedGroup 6 0x10ac27184628223043c0788627064e011c578811105ce14d449e80ef02fe01fc1e4842b043618422cbc42f09be118a01cc0f10c4e0c9c0238af100710a6e14d84050fe9164e36b8a3a8b0718cc3c840f182220c9c02382ad0c72245441a81b30a7a0de4023863909c603c40e8846300730fec05980388a8724c4509453d8c6e14d60448085054608a402f83c889cb0c9c02387a508ce11940cb849f06f2391c03540f1864e011c27280f1085a10a40798039172e24f2272c327008e0ab41148835036610fe1058089010a10fc00a80f689b703bc0c9878e89a70c5c15b8d648983186c2f444ad93a20c7c632447592262dcc77b445f89d60d0222dc57d140d09ce2e5872c84cf0c84433421f843e27ca0bac61d1b79054e33286670ea10486008800d001e2132012c70f0049040e58389be804b1c342798024811f185c305408d83fe0482012c4ed02a6116c04781030d5e099c0a9845b004a13b40478103011a05d44e6426788fe2a7c13388eb01361832047c15308b6023c38885830e65023e388808e82eb31fc357845e811f05d4276870908b626fc23a808f139e09cc4e2447582a6116c0ba808d0d5e185c331417588b605d4388853e874f0ae4423417589da1c2422d8153011a009463f86af00f20e341d384f9129a05d44df89c108ea337c306843b03d612b44e289cf138e26942a682b90c26379c4ac87af05f60c141b681ff0b561e3a256c78d148229a223ac6af0c42188c361843b0cae045c237c1b70409116e0a986b508b600940a984618d3e1c1a210c8a910690e1e30e84c086870c2c4c9419f8b7e09320b0c61d199d05663a88ba30e620d0c0748da482a71c444e684ed0e12054c0288161139626fc0cf89c9139e17144e289a50a9a056415c865d0f823b1c230836d07c6077c2f941618e12054c0288831070e0ccc4e489c5139e272c2e2854d02c2290471584c106d90586491889f0db61f0442a82b115de2c2437786eb1bf205821c3c9c5139e272c4e3873b1655054e2768709070e26fc4e786d710aa054c30b874513890e1e38489cb10621b5c42a8aef1626214c5328b09004a1a94383838d066627144e789230a9a2cac37785030dd6271c0a2866517b234e40f588371cdd0dfe01a80310a2623c21a1c1730e5203a445e416b816e05aa11fc5bf0ac5087e4f083f1144d0236279802509da02341a08c09052e13b41a086bb010a0224485860d0c4a0d0a0acc62f139d02363888d0503c602342768709043e023c11f81590e2227244e789c506fe1b5c42a8aef070e0024208c67117a10ea6023885e870f35ec4e5437f8e222692139c745172508fe046821f0e1208fc38889c9139e1b5c42a82730a9a271c4d2828b8572379a139c9af0766285a11fc4ed02b1087e01283a90d5a1c1a0b0c6651a71056638889be811b13b4384850b0112009460483230d760e9414b84f91bc602340a986d7143a27cc4db8a35144e28ec1da85bf0c5d02366048297011205640468272804b16642cb802502971c4403e40258e1a009207dc54d10aa214c42e8b1f15de2da44098c3d0a06143c2888d8b0b5e16c425680fa80ab2154429872d16d21724287837f0a210096388814b09da15e402a80250b26040c36b885d10263c4c4298b6904ea26940b089c1113e272428882b901d203ac1c285c915ed058627685790b26015401281030a6a1b5a0a5c9cd0dae164c4e0805510a62da435b85790a1e104c5d7890a80ab1c4438685931382150c2c984ed00aa040c2bc8709137e1b5c42a885310ba2c7c29a8b691026272428889cb08422bbc01a82750b8a2714237854d0b6230f428180fb82c203ec1e84055939a164c4e0870900aa150c02885790296087c36b83a917ea0e1a10fc5990b2e10cc2fb823f09a5052e77e84ed0af226fc02a844104ea2154429885d15de2da4409850f0a22362c78989c50296153400485af0b621c0c25684db02c229720a5c709139d01562c989c109da15e42c9854300aa040c36b885316d213944de4055939a20c402a83a9066613b438482c30b26150c02885990b2e15e410f84110db60c14258814b169e0d241a8808118fa14f4250868107fe11d20a5c3a905220a2c7578aeb0295104642a885310ba2c7c5778b0916d2204c589882d15523c4c2a68009187a1bbc37587031a71087e36b885510a62c245b48411105a2aa4595821e80ab273477e805509da1c242bc85930a8626fc028885510a62da441685930af21d145544055939a13b438485430af2164c02a453590a62da4417419f8dae054e42a88531612049c380846e8297012c29a8ac3033e052c0a94543939a272c2c989c10a8620c42bc86d710ba204c789885316d2215457782750b32165c589850f0a22362c20989a5057203ac074872d0b7e172c2e68619138e0f0c30d8a53083226f2418c4ed137d20be28789c08a870ea42a1890c905b28644ec8b8513f50566042808902b231fa414c6c70516195a40bc62100a11fe63198e248f7b0c2c18889548ec70c9c417423f98fa08fa381c493091a16ba380ca370b7e28a21dfc3bf078a2b0a331c671105217aa31ac1e119d918c64fd8b3b142d17ee2e387028b2b0aac0ed822a8aef012c08941d783ae17aa266c0d905cd08fe007823f1cd60d22260c321199d117e1d3807884e71abc47584810876045c14886c30cad)) (q (ReplayFast.packedGroup 6 0x1a2c46d42a3829638ea14dc72100f90a36276834084db186c3074269801e00440068bdb045316a4006800f002221a464a8d2e844f16a4006800f00221f243e2802d10d232545c786ff19220e6436b885510ba2c7c5848813187a2f1c3778d111cc5087629084310a35086e4fb854d147d07ce15c89b883cf1b745498aa283b724cc012894e839736ec6e0417b82f627420dbc0cd0343009405a417f89f213ec48e81ff197105ee01289c282f3005c65c400b827a13cc00582af027b1c844e1400b8e3e002c30f87210e2a27444e089c501ee15ec59a887910ee1ff4584850f0826337c093870110b226e2081cbad12bd03de60689a481df31cc7598300819b243c51f40b59416284c32f8a0e8167238c4fc40ad93c60fc4514400b8016076467580ad0d7a023a056c4130e3e002c0ec8ceb0d0219fc32e861f09620c941828aa714ee005c390870d0d7a2f640f581b7015a13ac19540ad815a036c25682e5149634041a9891310ee2c2437689ce815b17bc5528d99015a27140598179024a31ec0bd838d08ae1bfa059c9bf0396303463987af0f622c2443c8bc71d0a244a056c3e3147e28844fb854d0205002e05680b3086e02b405983d70fea187c2f486bd17b208140f5865d0e2a1c3420980cd0e3e1c8407b8d81060a0c9447789c3001603bc05a89ce81df1c7c44640b5937e2f1c05a886a8167187c04780ef016503de38f861f015a04f406685370dc61c3438a80150e421fd42f4804b0cba1a0c34086bd01aa0fcc5ec8205010a03dc089818709f2150c63d888d0b62203c4068b0915ca244c51f855f13ed04f61fe842b0fea02ca066c4ef015902d63d887fd0162255c5d689aa8163303463940ad82fe187c0f985f701621a0c03585e9080a127c05686a70d5210ec4a040b18c3e07cc05880b39bae023a058c71f0e2a187c48e84f109f6150c2b9817f0e1a31ec05a80b3016207cc39080cd027a06840ad837103b504f6192813d067e15da0edc9bf142a273c6128912819b187c48e84f109f605fc05a80b103e6021c042843b040a03320e5c9ab1352322c4dc40cd8e3e1c542a185730e1a31ec30f87210c1a1af467585e907c611440668d8105b6056c0c389bf14c616c20bfc61f09ee24720bdc371068d03be35e8dbc819b1c7c372831f138902b630686cf051a081204fc5cd0e59019626384848077011c193859900720ab4729883500ba064c01d806504de098c136821d0a8205fc29681130162037a01dc04700720ab41938e53106a07fc01d806b03ce027c0e5842b07fa118c36284c0813f0c9c06684da8077019c03484e303ce1014341843508c500e61938047007205ec04f86270b322bc4056806b055a394c41a80ef00ba064c08980cf007610ac0e540ef89c6165c35384a50d9d02b604f862703b5027e38d8327013e02dc170809f016e00e419383c50f1d027e04f85250a5a14bc2998327008e02b42098583055a24540f5871101de280c4ff811113f903be07789f31476287473c854d16d503be07789ed13de044636b8ad9167103be36b885510b6214c577882b16d2140c48c8b391e6d02b60bd8111015a0224077417b80720c9c06a81970f1d044604280ef813e14b4297853301de0ab4078c327008e108411440ad813e14b4297853301e213ec05640f1808e0c9c0bd809f0a6603c4028803a81e3027c296852f0a6602b201dc327008e16540358327008e0ab4271891508c60fec01d409f80720c9c02381190d7203c43b180b701b2033c0c9871b0222086c0bd822705360b74134809f00a20a8a16ec29b043600e43b18193008e0c9c08c80d90c4e0e1c2cc8011124909a613482a39b7e119424f859500d50a6e01c8047064e046406787630326086c0bd83df007909a631d80ac844f146c2148a6c8437044401c8e3104d2011c19380390232033c06c86b9044e027c028821a84d303c40238627085e119c26f806b03b7076c1548834844f022401c876303260c9c02382270c760efc1e38e190c6d089e38d8039008e0c9c08c80d9016e1ae4056421b864e011c15684e1045220d423381b3084e00ea088c047022218e4261411180721d8c0c98047064e046406786b9021e05ec3d68047064e00e43b1819302f61ae40878111043505ee0e8817b001d086e02383270072046406780d900762adc10d863b00a21f8a10dc7911249044627a810f8b4200942d340f1864e03540cb87a481df014405640398c7200e2056ca110dae215457789e90a86140a01cc0ef00720c9c02380ad010e03cc0c987910a3a03c400b892881e300e419380ad03261e94077804702fe089c16e8806815b03bc01c8327008e02b427280f1127a10b407b801304162c0a078c03909ca03bc1938047054620d411481d10a3210fa056c0ef00720c9c02380d9019e0354085810f015a03c4232842901ed043e00b81d109622e5400780f7085a2492078c0ad07f60de403582a90a7903be01c8327008e189c2cc80ef127a10bc2728467019e131459980f681df189c193804715e200e4077817f032601fc3d2842b01aa119c232849f06f209a40354039864e011c078862715e2043c043811106f200e410d410f808e0c9c07886270b32043c292852d127a16ac3138599127a10bc14d80f7002a103c27084628b5703c431380470072165a2ccc201054608a210dc0ef00fe) (ReplayFast.packedGroup 6 0x1d244df43cb9a5626621e3c62b08650f064c1865f12fd0efe1908712861b039c18687b517c90e1e00b875e868f0e4c3ef432583be05d434286f30e250346068807e863f1a1c3cd4301889e399217dc4cf0c2232e4738890685f31a84351800285bb0f0c1f48a7085b7195c26586588553195c32d849d0905066e27b819a85471674001429d86d20d2a14dc2b1185109fe122834e84d31a641ca86fc84c713c4277807f080e1fe2101c003040637b4359829c845309bc0f242279c8610e40018367074204bc1a542219b3622da0d1c3a1069106761d08002833713d403f416d90a62b945b4816d0dfd05be27d84f900fd05b61c98ebe829707fc0e880838c460ab4111408189de01fe03f80830102000a09bc6eb147d04863118d9d03fe068c50a41138d3a19d436784990ca9039635486a7000502860fa8886812f10bc54d407d857226aa03cc52f008e0c7a01ecc3b0f6600b2008c3c307961412007c031006603b2006c6fb05121bfa001c2a30536310c03e892d0dae215459280031602028403c81210a2e04dc00c8097001e0044006803d0c2e159a05dc5550147199437540798032025c34e8078814301f449680a10146006404b869d001a003c00883330536310c36b885516122c9400c809700062c0401e87c90f8a04846ec86170c4220543ab8bb7188a2a8c2df8bc90292071470440a38022003c006880107260044006800f0536310c36b885315ca006404b803d05b61bf203ec71b00f902860068011001e006404b803d11b500de3818500803301f4008800d001e006413f402d861e07d46a34019806e003c008800d014621a414d8c4300062c040a58e3b0dae214c5328ae510b620ac42a8aef0f921f1401680a100321bfc58d8699061e07d476c83010da20af415d88c505ee05bc1e583850e72140440580e48143052c71d829b1886000c58086d710a62b9405086fb0d32003c008800d0f921f14187832516ee0bd402a40a1806e003c008800d014621a414d8c4300062c040a58e3b0dae214c5328ae510b620ac3e487c5005a1be40b88d4101760c3c0fa8bcf00c6030436885c70e720bfc398880b01422afc072c54d0b0d02ee0a583991c7500de14d8c43029638ec36b885315ca216c415800f002200343e4802d006e052c71d800316020044007800d0f9200b40fa8399073603043ae403780321bfc58d86990eba161401b40a38536310c0018b01029638ec36b885314ca2b9442d882b0022003c00687c90f8a00b418781f50182028c36882b105720af415d8bcf1aba200434c8f1b18c602ec398875d0736039418040bb81460a6c6218003160207d436b885b10561b44300841f0175028e14d8c4300062c040a58e3b0dae214c572830f14ca2154008800f001a1f243e2802d0e5a3b641cc80a3017503065a586970972180a05dc4eb1c69028e29185e511321d72031c85314ca07d4187885b105617fc36882ff05f605b42e386031a822da458882f901ce03a41c287291b1216e2001c00300f9006614d8b891885000e008800f001a1c9400c814b1c76000c2bd80379c0e38d2001c011001e0034031800310022b8c40a836701461c9400c829b1886052c71d871b125a1b5c4298ae506361bfc113838d18ca067440340038536310c0a58e3b001a004400780630dae214c572831b006e017452b868b0fc601e40018b0281471c9400c829b1886052c71d800d0022003c031871b125a1b5c4298ae5063600dc01c87570176200452b80a30d1609a409081370fc601e43d385e30f2102ee03180390eae0034008800f0e3624b439280190536310c5718f1b04522052051ca570d161a3403c809680c70a6c6218d5d0616357414d8c430022003c00686db10aa2ca43f1806301460d4c2938e0e8147357403180a30022003400787250032052c71d829b18861b6c4298ae50fc61bec2bd80ba8147052c71d800f0022003401e805d0d16028c090868d012e188c30740a38e4a006414d8c43029638ec36d885314ca0ac46498011001a003c051880110aa2c243f18ac9165200f43e480370f8a00b402e80c1071a0ab416e871b012e000c4968697044a325c0b981bb05a20d7c0cd8ba281830a6c62186db10a6299453f80bb89e638d2051c29b18861b6c4298a6505622b2457288550f722ca4008800f001a1f240168a57197a0e4c0608c730d16324c58d8a5300f21ddc3c9809702ce222c0fc833d18d6094411b40639aba0a6c62186db05620034007801110aa2ca401b893d00ba318c031832706a60b4416981bb016e08841e0811280c7003c008800d04fe1c9400c829b1886052c71d86db10a6299457288551aba003c008800d0f9200b4031838d0dfa2cd437f8b1b0d16160403c82b105f61dbc04b85f90ad9018e0a58e3b0e4a006414d8c430db6214c5328ae510aa1ee45948d5d0022003c00687c9005a0ac429180bb100211341a38a5707262dfc16980a300c502ee63183270022003c006803700ba0d2405d82490552098c11043478022003c0068801089a31aa05dc00f002200346ae87e3029638ec39280bb090e11e400c829b18860044007800d09da0ac436d885315ca299429188551612325c42e88130f921f140168869192a30fc377865d06be19546a1868b0f9d0cfe688832b87a216c2192cc171c690c7e273863908cd0b7631188b885b7))) (q (q (ReplayFast.packedGroup 6 0x13062ea8c22893b2c240ed8ba500de01b402687b916520d64159831507260b4c3218b57017e048c396877b0f2e0272247c02511e9120e1f1885688a30c3c4c440518c2e0142214c2c70a05108e219813688372c241a244178c360142084c143028a04221e0c66508510eae41186790e7a17a41ec840507fa022404c82fa8647218c41342fb8cae1964265848285bb0b745d8410f81120214087832285bb101c04081b30bdd03860cd860b0c1a10e407041ef87e223ea0dbc69d0cad06be1af8d791b7105ee2bd817a8197032c00087c6835b10745d683aa834332fc17d418b90d621e4648874e82c7154c5cf41399d361b9c09c84ed016904e63738139076a018424741398dce06840db81ad097a062c0f7813902c61b9c39284df09861b5c4298ae510b620ac42a8b0915de018429980cd0d7e1db42c084e50aa6325c6bf86ef05ba14f40a28f1b186613120d6c1b7031607bc0308bf50272058c373872509be130c36b885b1056214c5728855161214cc2ff85fd0836146406681ad0eda160437e865f0cd613942908943192e06bc16e878517023c6c5f184c4836f146409c81630dce130c36b885b105601845fa80cd093a04e40b186e70e4a137c26186d7163e30f406681ad00c22fd442d882b0ba6214c572885516fa136c39284df0dae214c5728c908317058c373872509be130c36b885b1056214c5728b1f036e197c20b8519019a062c61e8526831704e40b186e70e4a137c26186d710b620ac4298ae5036e1464066885d1026197c20b806117ea174c3b9885516121b545be865d0b0202d426d80510aa6062c37785b7028a1354211868b0d9e0ab41e083b90e7d108e2fe84450622042220bc13900c22fd4373849d019a009450741b782c61b9c39284df098606dc0d6ca250cce24ec36b885315ca216c41588550eb22c2409c806117ea2df4299849d0e862a340f68c7911160a1420b8dad035e35fc0d641638dae146437380cd027201845fa885510b6214c42e8b1f10562b9440985d302c628942118a8c82c71c9426f86e70a32033409c8c15161211045be85330cbe19ac4a1845102c6115c2a981430ddd11463b68c1508a2160422b81730aa61f9c2864451987a15942da42a38b360a8a214c66718f2222c6d681ec82731474030c6e700c20ed43908e9a80c33a6c29b86e7036e1b9c05a80610a9a13b426240618dce02d42d4806102721b6c42a885316122b94377842906a60ec61d08133069504e6030808708a21b9c1dc831103de00ec09c40618dce02d4392802500c214f41d884c0885314f415c839309be17d436d885510a62c245328deb09f50eee0728d2687631b9c066842909bd0186012865d08a21c940728061073e000c25584f3098e13bc26184e107750186012872500c20b741d884c189e6131a1d8c6e70616033426f853309821e8c5ae86db10aa214c42e8b1f16122b945328b6911fe204c61e800d001e32ac272874f0976289462a866b1a850186012865d08a21c94072836714b20d242a084c70abe022425584ef09860ec427084f100c113be37380cd0982137c2778b8f0aa6149a2afc9030005150607283f301be291c13045278a66324429345378e4a137a27dcb1b0dfe14cc2c084e5009a35fc29b84fa88a31b9c28c8451019914f64da85378cbe26c227dc905150d114622884fb098d1146373862307721884261872508a114ce33486651449149e00684e487770eec36745218cbe19a44828943117e14c44da451d9446197c51645198dce068227dc4f30dce02d204fc2bb013d13e6524819a89ef039436744ef971e130426f86ff001a13bc6008cc51a6e13945c68c3c89e30ab436744ef98023442228c4c109be1b6c429885d163e2b944098c3d198a114468884ee89bf137c50b445189821b6c24b885d10263c4c4298ae50df62da442d8b8b0aa613bc3498b2f083222fc51285150cd61cdc401878101fe1142277c6db10a62b9400686ff073613962728a250cd623e2272c6670cbe2342260c50b0af613921dcc4c107720f02272ce7709bf197c50d44db8cbe19ac4a184571459133e2c28e12898f280432f89fc898b27c432f89ec8987277c32f89da8983261c1dcc3b9061e1c841da448f868202d216ec8ab133107be4b3865f12c5009e5a58697004d016602c8497091e0b7467481ee87f30d7c1fc86ec831f058c0c744b98c3a0142256c6d716160d1224fc30b0562148a24ec69715a5126631182ad0d9e1c9425f44858bae3782232c0b705c108762c780f30439030e2ab80c3157d118e36d88551612155443d8afe88af022c430445182c60632226c58102c616c221fc2b7017e0b5216ecd230bba176c0e082dc88772e943c18642886b110c280429599f21cba147c57b190d05fe00b8e48827313cc0bf4135851e20a2069c12f052901fe069807e825304a403f412f825e01fa067c0cf00fd037e09a807e802b005406f4013802604e20dcc1d90371020627880808867086c51044298dae3be442943d3991623341e985b2825704ac03f442789620344170438b87fa0e2a07dc85301f62b940064421861e216c4298063105629945b4883f177e03ac36885e5185e324c3ae407580e601d434d432b8af61fb457787f115ca2c5c4078c3d15720034195441f8fe633a21fdc0e50c1d0fce21b860a87d31c744c643df939e) (ReplayFast.packedGroup 6 0x1b6c4298b1715ca2ae442a8aef16262da4220850507c6124c18982b903020ec413a831f082e0f9a13ac2750732000c37e847f0d162a840b7431f8122003c15e82bb0eba294c16b801107d62462189c091001e1b6c4298b1715ca2ae442a8aef16262da45328deb149a346c0b9873914a61f343ec83f71a4616f4181c0e91b290ba636d885515de18f216ec00f01221b6c4298a6515ca21545848aef0a4637ac16e89fb143e22cc58b84630dde1bac4b78e6085bb024400786db10a62b945328deb0a46217440988551a2205cc3e682dd140a30fc57785011bce346c24a83f685bb024400786db10a62b945328deb0a4621744098d1102e61f3442a8aef149a233458985010af60f3c6fd825d07ed0b1657289e713d627d447f857b04290a3607c84410e3602444fb8a21119610cc51f86db15fe2154429885d15de2c245b488130dde04dc4b7845b04be12545388ca50fd201b209fc725005e31ec09f8a1501f21c6c63d85430db6214c42e8b1f15ca204c37f839b1426282410ac00f001a30f419f413f805e0c7429680d91e36371422a835306f2100c2848549159e04fc5cf8a3e827f23dc4d64051816e150c55f89e8806b005c61c403380fa148a018c337067a04fc0b3402f861e00e4017871b130d00be0198035005e2e4c01c897f12ee2c244bd80310dd604e4162828b12e100c60188976806700cc18e82e1019e02dc01c803512fe00cc0178977063a1b5416f81bb153208a4028898112f600945378989130616fc40b872510fe1c6c4be8979130e0ee42d982e9017901464bf85bd17be25ec38d8a6f077100d601c8033063a0b7c0ec816f12f500ce017803906fa261c1a989770dae215458486ef00631534392897c805f00e4692400f85ba014447288ed10b62e2c0078901042a23644298b6906fe0a34474802f11fa2994018402f805e00d469440318062123c48880330606238410a88d906762b8c189405180a20c7a19dc21511b2123c4888051121200cc01883030616238457188dc862f0f1c2fb8a94842b0144484830f00a2242436c802f0066216c588821510ba1dcc4298a65091e2444018830301da23740dd88e111ca0d9c017803105ca36a419d428d8c4e044621884f880a31c84472400f851a2424019803502220a3448488e5001e2374019802f06f6236402883ab11d20c5c0dd81e106ae111c1fe840500d6109c1828aca888f23943888911051a242401a83e7095e24121abc00f11ba0eac47488e5078e0de218bc3ab11d2239400788dd06ae0c5a028c28d00a223d218bc00f11ba0b7c182831687570a3448488e50e222444019802f006a1b5c42d8b8b1056112443a83e307ce24121bdc31b15be18b40ef837b154d0d5e1bc86810bd90c5e1468909006600c436c885b10a620ac18b433b816e041446a431f8dae2422007c28d12120c2c18f885314ca003a18fcd53051b0a3447885f508be23d218bca65196e174a146c28d11e90c4e00788dc851b0a344848031006a2252088c11111f90a362fa828c85bb13b447a42d7857618a212ec09116d214440748ae5162e1bfc00682f51b21093e122823d025e049423b806a8197155464f40458122007468b80448123024406541db833606cc2f540918122306c49b4091812213620dbc2ad064e245204ac12900d5024604a8090828f013457e40958af6076a048c091012a051a0b4cbc103a202020a3cc010b69032e06589468247186c16e86bd19b1032e3908922817331a436b40af83d6367204ec671036d01ce4118073063e19e42f4873d0756126c766856f17ed01ce057835680db14a42d8404f8bd6074c040404d893a013c02682c30e4a2302026c49d009a2742027c04f041a0272027c49d009a01b451e8b2916120d6416186ef1d0e0c4a026c0cb009e2c241ac804d0dde2ca41618c9b00e602e2065cb0906b201b402686ef1652083404e88370625013e03689cd009b032c0278021009a1ee45848359174a1bbc12e849702460e4c321809d038e33d43228ca8824701b42a9824e81972ca458483590dde01cc18580b986260276159804d009e008458483590dde2e9424b809c80e7013c5848ba504ba0d643778497004201345948447062a0c4c0658cf4809f2ca4159835905ae007c02687b916122e943778497028e013c2e880b90e6e33d43bd872d0c8a01ca065cb09174a1ee4159872d0726191432140b985662c2424e806d0f7235a405c8b2906b2130a05cc3931479013e59482b306b20b5c58486ef028e2e9424b801f189601b4026872d009e0c5c05c8909144e37543c4404f85662c245d281390c7e2ca41ac82d7189601b4161804f1dc6289a027cb0906b21bbc0a38ba5092e007c02687b9056636c46d787370eaa1dec3b587990196013c78f409d86761cb2027cb09068a2e943dc82b3017e1cb409181690c862d5c027809c897324244618a54893b00941efc71113850cee12e8e39098101ce19b833b02d233c2037c3931ad101b609e84ed0e422c2437382c306661c7c1ef404f80e6048a026c9331a7e2c24607854d126e01344a387231245013624e891705660d645848ba50cba1b544998b2915de1cb402680bf05ae06ec2ea893b097233742f9404d85661cb45848ba500de01b402687b9009e1de43ca8123013a20ea027c2b30e5a013c59483590f0e1304261c30b1895)) (q (ReplayFast.packedGroup 6 0x2bbc58486ef0dd60d4c32e8e57090617c2259c9c3027a13e44f48a110dae215457786e70a860ea428083f113ae00e425944f9827a0ea450883111386257c36b885315ca3c6c4d68a091d8627e45bf84f58e222852259c31112bd11d62de802708450ea609e8a1106162652165c5dd05961bb21cec9ad009a215426e434f864218cc1d442fd828a0f42082c13d1ab103060608104841f1b6c4298b17020b05cc23181ce80530ac436d885314ca2b946f5885516522c2439681af068a0bfc17e802912ba118c44e834f16ed00a636d885d0ee6215459482b1018a0a6c55f8105041e00a21c2c39d04ea1f0a18bc0e517b10b4e34e86ce842b2c7c1a082148433197433d874d01b6370a0d5c81110d621e461e85af0dd61bbc18b8491070900a62ab855516522bbc28282d505a612140d5835f005207ca00ec01d00420862226c31919e50fa61588d1a86832174409885315ca1132196c6c707910a560e181f50529028e2a880a2855f1c5c040400b827a002c4184015802a12ca005c71f001500960e3829a8017009400542958126085a005c4fd111a04f4157884b068234b42a6800b11821c8423a8ef71e320e4c09f886b10ca302c196875b0f6e0fa414a898c880b379c43b430d95be1fd4202837884230c3410844f1825e0d2a237c02b039d02a6596817301510a46148846e89df02fc0638446804b009409e44e985e22ce21abc69106ad133618e84cc89cb27643188a18862b0c54272446784160f343518656885f10bc270846689cb071c57d44df8a922bfa26ec13d198d0b5e2a982d689b70cac28044d998821bf217bcaad16d20bda08ac19516820452265c7d70551131e3f081ce82331ac432d40d981b20c8429680471a260462262c08102f307fc0bc44c39c2a020206bc0d702b513064ca8e011359070e0e1835f11cd12e651a830b133912be09c86ea8937068c37f448f8dd635fc23bc6670cca073a0f1c1e31cf1119664186611309117e0ec8da885ef0bdc28942159022085222bcc1113dd111e16e81ce85af05cc0e7400f801e0b5a12ec00f04b9024604884b8885b024467a44278122329202cc00f012201621e0c0910781062e00780910315108e048800f08ad0cae007832a8843003c0488420882f003c0488dce80ab024402a440381223c320acc00f012205620a9c09102a50846048821087fb024445643f78122003c29843d181223822049c00f01250f3e048800f0e690f0e048800f09b90ee6048800f150d0e3e048800f071d0ec60078dd48057003c048802a8757003c0488ce0874b02442744385812234e21bfc00f01221d921abc09107090d3e0488dac867f003c69142958122003c14a433b8122156219cc00f0122350a18fc00f07a10c5e007884e8627003c048876e8607003c1e142e9801e1cc216ec00f0e510b16007809114a50aa600780910eb905ce048800f02e50a3600780910e7109d600780910ea501de007809100ed0966048875480b7024402d41f381221d420eac09114e1073e0488ba28347003c3e9417b8122003c3a7414d8122296a09fc9c502f62702086c367034501860308c0682170244007841d06da108436e40cd857226da050ceff1465019e51e89b7145e073c513402f8cb613241544013971e295c4d640118e4a0044275802f0e3607cc00983530a862e7c509401383aa019c0f9871b002213ac285802f00720c7407c819b09ea0b7c17081d9036a053406681930216004c2098431085a0d3c001813f074a1c1c36c80a10d6e3c2442a40cd8e2206cc0da81a500ce09d4009834f019a10c471f40cd8a4a142c07c80cd027e104c28d810d124a096433a86aa84eb149428580f901e6068c28d8413086204fa0a6c19b036606d40d2850b01f209d4388814d0306068c1e486c70d82349c32b80cc829b0694009834f029909d60cd81a50a1603e40c98013069e1c440a6c5a5099213440a6865b01990756008831d03360b7c0ea8a9484b31b2c1e441f389e60042066c6d910a62994572885b105621545848dff014e0334211413f8122003c36c885510b6214c4158ae514ca23cc05082b914ae23dc1c980a70a4612f4000876e814326cc4d880a112e1029e048800f0f720ae452b88f7072632f46f58523097a1dbc03b80a70f321cb4635833d04a233ea085c5250a36042c17040118e22004208fc0cf05c1004609f84ed0122003c09f8725005e0c7407c8441051a1c6c36d885510a621745778ae514ca204c08f81f31e0a0f5455c80111bd609cc13a89eb13ea15ec3d185530aa21a4c01583d104b109d6048800f15ca29946f58ab916d2293458b8b130b9a171439c875d0fb20c0c398401187aa3c145b48ae5162e03244f58011143d03262bd8b3505ea1442008c091001e0af415d8ab901f20b0c589855704ea0e6417a817314a6144c3b380c90021018e048800f057a0aec36888550eb2018c002865084eb024400782bd0daa03e416186fd0d2a00ac40b8767062e032418f850483e71b6c42e881310a621545848b1f058a0b7415c82e906a60d9c37789b8823f1b6c42e881310aa2c2458f8853088209d41a9837906ce11e408f82c50dde07cc16e411f8db621543dc854903020ae41c98cb5067215e408f854684eb1b6c42e881310a62b9458f827513ce27ac162857b16fe060438b816e84eb0ba423286d51e0a) (q (ReplayFast.packedGroup 6 0x4c4fc863f05862824457805114161b5c42a8853164a2c245328b690e36284c1d484af176e2a8c05a807f0a86154c1a981bb099a0f4405982b904e60bfc0d3806280a3090409e8a110966004c4fc8a09115e0ea4082885510a62c245328b6900fe014457189ad057209cc04f806385720382028c13d142212cc50483a900fe04144298b6914ca2154584801313f222bc04f8051135a0ae413980e080a3004c09e8a1100a2275c00880b312be25ec259810510a62da45328855075227e4504857d02062f9445e8c7b074637f4116829100c609cc66b8da509961092031c41313ae04f4082885b1056284445782bd00c61a2c1368357141901464bd84b3020a214c5b48ae510b620ac42a863f002627e4504809f02121b4406482b9015628544d681d903c20e8c6fe8051049206b40878a0c821304f4259810510a62da45088013141227e42be83a900fe299442a8b09115e09cc07089ad00a2257c08180b317ca29fc20c8da518ea0e12028c36707521b9c259813d14220c7478d805105c103862be8d7f0096056205ac66704b61d32055c13d14220ae44d683671b520b944af80b30a1101fe2a88665180d012e333835b0e99004e38d8a1300960b0c3888a1500fe02ac30b813d1422023c34586a70d5218440098367033a2fca055c2c30e36284c03f810510b620ac506837b187625ea03fc4b3141204144298ae51922215458480a3164a18fc4578a0b095e2edc551855304b6073c1e8805d8056295a025c71b142604f45088711142a12cc504807f020a215458480a310b620ac592863f0096104c45781ed141a10c43548bd913ae282c05a84af00ba02e455185530636096c4bd81cf037e06f203fc413027a284403f8431002228344af831101561b8203fc07f141a104c09e8a110dae02ae42d882b03da13d203fc9d70096066c055897b063601fa055c1a50966282409e8a110096104c31f88af061e1b8442a885b171601fc18e895f007e35bc22583e3091a1c6c50981090156282c05a81e7038a06f40e740ab83b202aa03fc63f00fe1c6c02e407f83b206e416f8b591c51017609e8a1114260ea436d885511a6282a025c413027a28441048439086e1824218860713ae038402e804b12f60c6c0ff8ccf141616fc36b885500fe234c509407f827a28441be845505be01fc0dd8be313d1012e4eb81eb041a0814025813d14220c3c0ae84b314121b8442a885b10a61d645888b8b14ca046c4af844d007e082c14f844b04fa322413b84d50da221c4325411b827a284418784b314121b8442a8b09063a064c07984b10236282c28f89e91656090638d8a1281c30214070420b9c66113401f82550896135c049420983d6104c1618a0d079a2a24415885b04120a5c0828a1309821c2c1a38a14841328340f58413041608240d9831b151220ac42d82df06fa093a118c4f9141508660cd824505b506f659288af0b7e23ec1f2856d05b9053e507802b0df500664e18711003101a6118839e803304f450884b309d606f450983a90db6214c5b48ae510aa2c2458f80171bb6283c50488af142a34043d187eb099e270c61e85110a1e1a2c0bd8a0d0056104c4ca84770c2a1bb405981b306a6133200bc49d142a005c1c684b30a3a137200bc01908c204f450880171416146450681bd14260ea436c885315ca215458484b3141222bc50a808b182a376c6808b350e2e0fdc4d6401787be005c09e8a11043226b463b8f2106a6053c33d82fb00d211f45a68d4b1329086650a85cf027a28441d48afd075204f45088519141a01344ca86d910a629943388b63005a25ea0dacb09005f06442114019803212cc34f83d88033005c0178241036a29d42bc8519141a006426486550a420a8c4fc851b0cba26b409e8a1114260ea43a68df306a6265416f89c304320c74505836f12bd148625983d8803312cc00c83d989d6167a00cca75135a005c01782410a32283400c82b902ba06d42bc82a313f2148432a83d90a361464506813d1422284c1d486db10aa17c446b8a0a8a4326b415c8519141a06942598a09027a2844457865d0a36284c1d486db0e9a17ec42a885306ba0d6c5848a6516d21bac2a881588a371c2c4e1451987be12cc09e8a11142a14641c6851b14260ea436d851d90a62b945fe451b8a320e3409e8a110966282450a851b0db6214c5728b351bb5146e09e851d1421146650a813d1422146c50985190a3b0c44187830b1386257c4bd899506fa07442664519942a04f428c89ad14221b6c42984b314122b945bf8dda8a3717d431f84c7135a146634e8a74898f0ae41c983a9027a28442598a09196a1b6c2c0885309872b9453284b59bd60ee2046c13d1422282c53a8a0f016a16fc29c808d12f511f663e840909850f0e20e81730eea0f0a239c13d1632284217dcbef05f5093e0828a12829b32f456480e3029908f61588dea82e305c414283ce812b090c11e824f000611cc23e8094891304f424f8a10873f192c32685cb091212d4263846c820b0ea4082419d873e0672286c9f917ca257a284c0b7164513ee63b819a861b0c6c18644f986f625ea0b1c13d14220ea436d8b1f0dce22bc50485430355042636d885d0ee604240b143a9875212ce39289c2875304f450883a9061e25ea241c54d1c4d0ea61d486e709f227a42a184b31416077c4e184dd10aa) (ReplayFast.packedGroup 6 0x4a16dc58900250abe2b08012854f157400942a388fe004a150c59100250a7e2388012853b1204009429788f2004a0b7c16f00250496368812480b3124c02c42118af6084200ec01d07f908f6185823c852b1b9c451401f803e13ba144c321064900ee313803a8047008c20b40218042100a13ec4eb098909de310842e84b3186c1c540978d4e025a12ac6330dbd048624e8120849f0d0c0af4249877a058a120c43d16cd08c6771812e82cb05940a7422786aa02aa112ce871a69087e5ae8b6684332b5c5b3421387ae0c02105c5470025079636782a70305034603580d11d960eb40f2400b80163522104c00b097108160058ea483db002c23241e38016078a066c00b01990246005809080cf002c03341e7801635c20e6c00b043d071600583b4837f002c76d41bd801621ca0dcc00b066106d60058984835b002c50e41a7801627320d2c00b1469060e005872682fb002c51d4163801627820afc00b14050576005853a829f002c4f941458016267a0a1c00b12d104f60058a2e825f002c5134129844a0c9c02441258b82170c0ac411b8c72011c2978dbe822f002c71589cc821f164c005c721001504263fe81aa820b2704081c4f30025038e43c818b17ad002e38a800b1009037e00c89be8193127469a400f801e07ca05ac0df0025006627680188157212c4db40a797c21402047ce2118c1000658d82b9014e0004189408d8bae1fba028c2370061006600c8080802f0adc1744013938613d438d8a130026265409e8a1107521b6c4298a6515ca08f42598a09027a1c6c5098a1107521b6c42a8b090026265400b8c97115e283c05187ff03aa214c5728c91011a15fc162401789661c6c028801680eb160403a86fa802f02d40558a0d002e004c4ca871b142604f42598a1107521b6c42a804d135a023c5048b09192e285442e881310a6299457288af06821bac3778d1104be075411e82c4816b02ac506871b142604f42598a1107521b6c42a869d16122824243855114a21bac505865d0c2e19541ee860a811f0e8c63f401789ea15e438d8a130026265400b89ad009a328a00bc4b30dee167c38d808f02ba15e45098013132a28244578017141e0414046c85510a62c24572817b0df5005e04680ab141a185c047818302fa004c3388f21002e1a746ef86551d9a12641a685f2811b023c0c180870af204f4259871b14260ea40558a0d002626545048a11115e282c082885510b6214c5928b09009a2c4457289ad0192145c0e38a0f011a28542cf8a5104f636c464b86fb04b21a2c3cf82a10426239c0f583531c7a02d2046ca0b0e36284c0828855164a004c4ca80c90a2e283c106804d135a214c5b4808f010a15e40558a0d0b3a1abc4fc815f011903264bd84f50026265438d8a130966041442a804d135a214c5728b091416023c0c1815d010e15e40558a0d141222bc37b8a510b3e36c464b86fb039e1a2c0a782ad0c46044c1f983690169023e2bc84b30e2228542d284ab011e282c09e84b30e36284c1d48a110026265450488af020a11cc593885510a60a245848ae51b62294464b81d519220b12047c4b30e22169426880c90156283421c808e819312cc388859e811b02ac506897b07461c6c5098013132a282c0468517040a045c50740b598ee0d2c1a4812f04863162055c241002626541ce84b30026265450488af0e222854082885510b6214c584882b15ca325c60a80ab141636c46488422815712cc5048711142a03242c0813d015627a4082885315ca02d44eb8c150026265442a8b09192e2174409885b10562c441d48a11115e2c5416280e30dfa0e34081897b0c5a005c50780a30ffe075200bc0170ce20f9c200840905f604a414e4103858a07d40e182950c060754222803f0aa20c7c2db40e380262654158813d142212cc34586f90d1a3b64507897b0ce20ab431680e18caa12fc36740c9815627a42598711020a214c57280b513ae28545048c150026265442a8b09192e21744098a6516520ea4457800d198a122415882c507f2075205aca15096618ac20383e709d6283c63d8c788167069c0e640ab816a04f450884b31412004c4ca83a90db62154577854d161202ac45786ef06be02ca05ac13d14220ea42598a090db621545848aef0a9a356c37540b395de1cb428185c90b8e13ba055c4290ddd025607183aa80c7097c3df87e710660d8c02b8145028602cc336401380c6283438d8a13027a28441d486db10a62b940098a0f096628243888a151922305405580b5135a0d9c04a86a1033a13ea04ac711142a1c6c509813d14220ea436d885315ca12cc5048c9100c6283460a80b5135a02ac0098a0f012a13ac10c89e90cba30fa04ac3670026283c0ce8c771bfa2964121809518b2049459040b580c6283438d8a13027a28441d486db10a62994572885b1056215458484b3141222bc6bf802d036a08c2059c50707e201b2055ca150e36284c09e8a1107521b6c4298b6915ca0b0c2598a0913f231ec5bf8163135a3c6c28640638e22004c50785f50e36284c09e8a1107521b6c4298ae5058612cc50a84c7135a018c63d82af02c5018e0098a0f0e36284c50a85f5098e26b409e8a1107521b6c42a8b090966018c32e86eb00a301442a140639bbe1a7444886570caa091424c8205044e1852028c0170101004e09e8a110966))))) (q (q (q (ReplayFast.packedGroup 6 0x268205ec205017a0c2c07a80bd0616081438d89a10cba1b5c42a8b09178e00640b240218bb617842e1825b004102f624e8185035a02f4102871b02fa197406b81b102c9035e10281ed02521c6c0c2822502fa051418282ad0cba035c33a85ad032e08e4680826b06a60d6408e80aa81af0814094871b030a08940d680bd02fa035c0a28b670462197407c820911f620644108a81103a2b94409886d031636c45288c970dfa08ae1cc839b067106c62a68b3d178d06163928204817b0814392849d01ae0c140f68129040a0ab40c981cd09d60894182820503da04a406b8145055a064c0d6816304620fbc38d817d16ce057c0f180bd1022203c40687fd16122b9447f8db1192e2cd400681d505de0b1420c8514817b057c11282050252035c0a282b1035a1c6c0be8b67017a065c2d6820903ce038e42480e2817b081409480d7046207b438d8145060a0ab40c9816302fa06b4158822503c608ac0c2815f07ca0fbc5b3865d01f20cb41c6826b166a0a3c1af836110f202f407580e903e6073c2d6842705d208246a281b102e506160af865d060a110c2da8187065a0e3459a80bd10ee16b40f381848457078c0af8225060a08140f6812901ae05141568193035a058c11883ef0e3605f45b3865d01f20d4c1e286ed04d608e4435886510de0bbc1cc839b0cea20743fe8ae5102614541048c5f0cfa154c19c4193808e18e470b826f045506165928b090595047609680f384fe05ba06bc67101e607b40c2830b093a268c3de80d7040a2e0c08e803b02ab18b40bf411d807609c2079c1ed01e6059408e826304910476338820901e605940c28311061607b410280f5093a268c33f89a10d0604ec31684410cba09f414c40f381e60614185849d13460c1410287bd071a0e4c4c58683032e0dac19640f3830a0c2c1508204802b1494023819301e60474001801502aa14d2150c49d1346197433f89a116ea153407a418581ae07b41028305028a0ac41848143093a0894156867f0d061a04338817d032e08e40c2820884e318b413e4185828619740c2819d015601345d2843b10ee21ac3d086fc830b065c156865d07921c941a9836b0d7a1bb413580ab10ca15e40f1843b15ca061411686fd000637d400540f381e6064e2928762830b064c22980f304e2168c0c2417f82fe05ba06bc65d040a19fc34186810ce2127406b82a1054b1c940d642a1840a0c2c07ac725132d035e1128209027607b43168205055a03d43de830b0622268406b8a470531035e1028197044a0224043830513260a8443b8b090dd61bb45e3854906a6059406b83c9025a0eda150cb3516fe0e344c5836907910a6644b899b17061b5c42a885b10a62174584875910562b9440980a30dda12a43488c9104a20ce207ac305028a05f41848143032e08e405e82a1148e04f4005888b0b8a2dd443b80f50a920134235820b025a02aa11cc38d07260f241b480aa817b16a40f1815f0dfe09ac43b8353059a0d6458480bd01561bac0a7812d0a92035a0bcc17902dd00563b4801483b706dc31c82ad053203c4353803a838b18e4156808909c213dc07841298f7a05141848142823f0a9c157806a81a712c40b740c98c2e0fea041c39902e5001e0d38725000d01c617082e503be06e2003c0c9038a04bc32e830700e2051400381d919d5001e0e28007034a00640a7830700e20514097865d0c2e17a41f18083035a19742a4854d02fa1bd41be81a6810714043f6819b03c6020a038c1c5034a001c00c807101a602aa084c00304c208e408f40d38206053c0d68b6702be078c08480830fda2034069850102a6068c2d78d370df6003405484430c82313a069c65d0a9215340be877f034d020e5728af70c821bea038c08300e102ce180806a810707140978307034e197400c814f000e0694059808302be078c097865d02ea051430e81ad16ce17a41f1871b02fa15340d18ec70c822f5a041c38d040218745238003072602ac041861d03b5020e30e8ab70c2210dc04181d301a5020e1568129010502ce32e812f040205d40a2814f035a084c2a680b302a706b45b3815f03c6126a059c1ad0a9a0ab4097865d02ea051430e8a47000602cc34586cf19b61282059c667041a2d9c37e8c0b10f20d4c1ac83610eb602ac0a983a10f0e114c0a18309053602cc5d942138e3605f2100c61d0d520804152860f0d9e084c2f44307800e069409e8103060d08ce14680910fca08ca18bc04d16dd0c1e0f18cba823f02d41a841098922125c24a8a631199001e0d380cd000e0714097865d056205141b3831d060e042417d86f482130ac40a281c5025e001c18e836715c6197422f811f060e0ffc2f481b5062e053c0d681a502fa15343888d350646042218bc007019a3c6c117c2b10289001e00c80068213185c117400785620514066865d000e2d440a781ad02fa15340848142800f050c0e2812f019a0ac40a28367062e0c040b7800718590c5e2a4817d021312740818d35056206b45b3815f03c604245f2422f987604f20fbcb1b058906c62df822f038207dc0d841c58ba2071438d81a6860703a4181405f80be0c5a02cc199055e16ea029c05300b10bde36882f681f715ec07d43138da21212095c41d0841004e0958012860315ac009412d825a004a099c13300250bfe2a2801285f715a400942df8b1a) (ReplayFast.packedGroup 6 0x14e44bb8df3081a26a2002c1030009030e3118029984e066a002c005004b1c940d340058faa01cc2458041000a22dc51480291455001624585f5000a0104061896d0242262401286e08187122c02080c3032e1b6c42a885316122ca45328b69068a36c40cf80c505620a6c0468a4c833f257423180eb024a0932061c073188d00965488024800b01cc0208005018627b44f8818b13ea197c5ee89771be626a407e818681870104061819f145608fc51c419f827201043a681970db60d7c42a8b09095e067c014c96313fa039c014419f8382067c4b341c18db621545948aef018a141418981c0818701cc3808562800b01cc02089a1112e26641e5899d132225544c9813901ce118c061874d0db6293444e885505720af415d8b250eb20f445cd8251000a193a0e0ca4d01860ad415b8022807b25f450d89af144200f450c40738e3601ca022c0c505621d8436984a30e821dcc3d5854b0a9e141414d81c906fe01145de40579a2216bc2d880a900ae0c7a0b6c09f04e6007a0b5ce77196903865728c9104b9037e0b686da814b3c8c75f4073893a01ca045c5c503a501ce00c80a50382022c03986730e322694460862d18b605ba059c09d04020262053c69d17b101ce33980730c5623ac14b8ecd17ee18d4059408b814a19cc04580a50ce602d41ba80f281170a5c04540378a9600da052c1a71396040c4e880a50b8a037c0e0867f139230641f180a702d61b6c7578205051203820b5c0f70da219fc38c885510a62bbc3dc8ae50a02384448985490c8e3c8c37a8353066d029e33f816b040a1b6c42a8aef1652263433f8d73183206ec1f180a71b7105ae1b98b511486152418082fb157e05ac03540a593a21c640ed8103014904fe36d8f4110b5029609f89c1139207a4052887910ee1cb41758b1c83b7037c0e081db049a26320edc67f18320f8c0ba81030e32038436d885315ca04fc48984df16a107060e081a683a72154396885b1056214c17b856d013e0d5a0e0c1030e3227444e386d710a6227c09f89c111fe09720cbc21f112d062e4f885bf13d9061e4e589c7033e2632019c03301d716140758b7682b309cc0ac416b83c205aa00bc2b5002d06160e08bea816b02d409982f882af1a2c23d412989d6038e36d885315ca274409f891281c30db40d340919a82024205ec2970cb102d609681c5167e02d2020c041020606140f181ad093a08940f68205055a051405e8129060a0384023803b0c72076c0db80f10d9e07f438d84d509c605f407184670015038e37d831710fa02ac40983690b6a061c29a40e182ae0104081818503c61274112815f02c6038434580e30d3a065c09e40e381c21a2c0208103030a078c24e822503da081415681450252001c071813d01ca1bec43b8b090e3605f418b86ed01560d4c0c540e3893a089402080e10d16058c0ab8103030a078c0cb815e81c301040ab8103030a1274112820501c2038c1044197883a31bc3fe8bf903a61452071c1450e3605f40af82b1035a2d9c07140e1808202f40f6820503fe061424e8041040a1c6c0be816302ae040c0f181ad044a057c0a28b67017a04a407c81ed083a03843168231032e084c408886b10f230f46d8822b1669084e3fe8bf909d214520abc041020606140f1849d044a051415880bd025207b410281570076076c0db813d079a32ec32b81a482af07b411182130c5a055a109c185093a081402081630206078c0d6822502be05145b3868b0df621e443b87fd16122e142888415027a03a434e8209042617343ff80a3192e111a0abc041040a02f40f68185055a1b3c25f8223060a195410485c502ae04f2111c041017a07b4102823103ce16f40de81ff827a07ee24c865483a70bc430241c5853a19520d8c3990d3207ec26c419794a2293c5e440e1855a03820c5c3a108a505961a480aa802b18e412a826300d6065c00a4151879a05420abc16f03a607fc111413183a607fc09840d78546022e6f7816e810f040c0af404f9122233c32a82a3053a0a5c0ce800306d213c2020c01902ca0c2c02789a103da010405e8129040a1c944cb854d007609240438d2f0461021e0208205061607b424e89a3009e268400c81650e4a02f4043862318b6066a043c997132603ec36b403b8076021c0e2404f8e360812020c30b093a268c4cd804104121b3436b885b10a620ac57280d71cf901060f6830b093a268c0278129040a1c944cb80f9041a18fc04582310c5a1c6c4d086d710aa216c429885d15de2c245c58ae5102630546488b1502e61d1c020811d02ca098c1f3824907c6112420e84eb049d0476146883902e615345e3825f00c619b46bf831f1c41022e31f830b093a268c02782050e4a265c44b801902ca1b5c38d885510b6214c42e89a115de2c24045882b15ca204c2a68bc70eda3054648866b02e6073c1ae806281af0bb437e40b98caa055c14b806a809f0c2c44b849d1346081408e804f046206144cb80b913361a6434b871b0dae268442a88531612022c57286ed0dde324433582d68173013c118830b03da081409480bd01ae04740c5868b0e3612644d080b90caa08220c5c0470a5a062a027c1ed0c5a035c0f680bd009d062e13b803a823b061418586d710a62b9424e89a3132e035c5eb8dda81eb2b9458b8ab90589035e0b2830b040a1c944cb871b0906)) (q (ReplayFast.packedGroup 6 0x560028671002a0acc0a388250db6215442987b915ca299460a8c8f04d209d43bd8189197a295c3298030802b0014338862d1352060436d83e70bd6316c42a83e303ba2bbc2838c39018a3b34151829712ae0c9c00a41ed90aa214c5848ae50107325c04141e79876060a0f2cc97145a020e3ff80a30105078641281bd18f2060a022c99b02a2262c3c68ed50726351c65e863f1ad201120edc1f9046d074e025807f03a9020e04181ce82f700ac3e78172810732440bd86fb0dfa15fc041407380e607920e5c073086504de0398136839301cc10d41c780e6091a0e0c07307a906f60398e84836f01cc74e419b80e6237a087c073021d064e0398f04830301cc0c0418980e63bc200dc0730035061603988c6830701cc51b417d80e6060a0b2c07302f9054603989a0826b01cc4b5411180e62812078c0730d1101d60398a2880db01cc4c3405b80e626e2028c6690aa2301a022c1f900a1010e33586ed04b6177201dc855009a2692011c69d0cae188427386cf026a2c3a00fc4f10005001600c8004803b0e4c29184b4802f05242ee858b04b60cea002c041000a005c0d34005893a01cc0028017035a053c00e816302fa15340a2812f003e04f41588382803f01cc00280171a6a06b40a7801d039a05f42a681450562007c0118623025e3b1c0de8028804701cc0be81ad0a9a057c02d84da803f01cc0a7817d0562058c0e6812f038206d200ec017000a053c24e8073003a04f4220817d035a15340a2812f16ce34d400f81b50c720ab40118143008e06dc19380f1106a05440fe832f0376343c4508164804704bc2de80450359007e2de854d1102071c449801f03fe1cb40f981d50f16203c41388770e961e743f488b51a2209e403682c50312010a00fc2b5056e072c0118c48803b12740a2801d036a0ac401d814300b6377c00f405b80e605f40d6854d03c62f9c0af403b830a00ea00fc07302fa06b42a6800703ce254200ec07302fa06b42a6812f038e0ac40ff8b4706be040c03982b11a6a05f40d6854d16ce078c0af82110656379c650880f10ee08ac37f4017803e2644185801f132227b400289eb003a274c0cd863f093a27dc4df807313ea264436b8855161236c464b88a714a2075441e879d03e601344d4885d1026214c572885b16222ca459280fd12ee117413c827b110600fc19c801700ea0d0416886e91805007e0208073000a007400f88b7145239d450b899913b61b6c42a885310ba2bbc584841b15ca299440984af0dde1bac31f849d06be10b451583ed1c420d046888507018a08f418f401f893a001400e805b02221b6c42a8aef16522c2400f4111800a1b6c070c8530197040c0398a1f147e2b9464888c71d0a0974502405b80e626844cb898f0a9a34ba00ec041003a00144f589ed088226fc03989f513221b6c42a8b09192e29444538db103aa1e740f9874b039e01344d4885b16222ca459280fd12ee117413c804309a60ec42ef83e900b5007603980050326007445b8a291cea1b6c42a8b0908361bbc25786eb06be18fc231842c818f01cc4e7401d800a064c00e86db10aa2bbc5848b2903c2007e6d880c7003e07b2063c6db10aa1b440ed401d893a00140c986db10aa2bbc5848b29039200746d880c6803f170c00f401d8392007400286db10aa2ca45628621022201cc50f8a3f0db6214c74280e11409007600281930882007436d8855161236c45948aef018f36bc0e9801f8b82032c00f808d05a9007603986db10aa2ca4562885b16222bbc50f89870bce36bc18a82d10e5a2ffc21f80c70b8232841d8801d04ae007a0e4c0050562064e03989a1132e30fc36d80731342153424e89a310ba204c4298ae51a22215458486ef10b620ac57789990cd6197c09c8341112e03ec4c98ddf13361db421181731afe018a002c49d008200120c2c2ad064e064a002c185000a07240a741cb868a155c06381cb1679072669a813d025e08bc039814502fa0724039817d028a07fc03985bd02fa2d9c3968af70f5e209c43b8819004e1db43dd81d50a460b120e5c3610aae07c428141c98cd60d7c0e481ca83ff0d842ab80c70f5107c63fb87f10f5621ac16c85d90de1076e5928aef161236bc3968db1068a0adc01182c90a0906160ed8991000a115c126405b80b6073c3e882dd07ea06120edc1db15c102d609685ad0169078603982c11461076e245830b000a07840ed41ed8dba21546d781d283c31b6442a8daf15ba16f40e941db89160c2c0398005146216f42b1848a83a71b5c42a8b091b6212b452f82b7004609945f541c18382071c40f824b0b86170400f8669083e032a0e0c1c70cd60d7c5764005804a12743ea81030009030e34e80c2830f1b6c4298b6915ca133c1074005800a122c5708041032e1b6c42a88530e4a2c246d8834513a202b64e0805396d229945728463162e133c0ea823d05890016039848b0082001407c8a0514520ac40c389e3015a1b6c57f885510b62c945778b291b5e1cb45c585050b82031c05f8053003e07246dc825f0bc1061e03981870916010451f869d000a03e422086210a5e139c0e0804700f211a4215838918e2103a0e0c073056228a446389870bce1b7442a885316521cb421f83b1067e1d1c0218acb03e203d20c3c725030d067e10e83ba800b1274002419b80e627d409c89ed0316) (ReplayFast.packedGroup 6 0x214c3dc8ae514ca1bf458d888b191e351c65e807704ea00040a687990ef6346c01881a917d5015e6f5832880ab0504635405385860012014c68b005101064b78186804b16141cb86fe800b0104002401b961235fc6478474800b12740024015939227044de810b12e5002651688bf1402277c4c1812b0db9001601280050036002400a810300a6015402b8133000a1c9409186db10aa2bbc584805f0a92047c0e386ef06a608d40b7405f82660b7c30b820b02de0f841e380650ce204c401140558206015402bc61702de006453b805680ab185c04b805e80a7040c30b801900a6021402a805782fe068202ac19505be185c273852f00b216ec341811f03ae05ba029c0190c2e014c02a805700bf09840b740578206185c04481a080ab185c0bf405389ce14bc12c80970c2e017c08440458dc2214c5328f248037006c012c025034d006e004801b0e4a274200dc01b004a263200dc0251392006c01286db10aa369c4e5401b8012001400d80250206006406389bf008a05540294045937e0114029c6d910aa2c241a28aef1626214c4e089730386014a022c62b0ce2035c01d86db10aa2bbc4ac841114c100ee273811a804b1c94004401f92ee04fc4f8401b8012009400ac0090e4a1b644c6803b018d002600d81a7003605940d68019029e153469a8145000a005400f88c101560114081800702be078c5e38c8b10d6219443787f10ffa2b944098009173a133c0068c5f00ad007e0b281ad029e15340a28b67000a17440488007178e21ac43787f11026040c0af82b107a5006e00f801b1389013607d89c0803f006c06389d1000a005400f805500361b6c42a885316122b940cb898d0106272a00fc01b13a2006c00c80c70206263436d88550ab61b6c42a8b09192e214c20681970a9a1cac056401b803628844598ce5132e001400a801913d61b6c42a8853161201345728a6516d20d144d780450206286c4fd87ff099e08f4107401b803e05445668185000a005400c86db10aa214c5728b690126230402d80450206060c08881bd00362c5c00684cf05520ac404f80e904e60ba2049c6db10a62da45328ae510aa2b340c28091030608f415881030222006c13980f5013e0c0a00fc005002a007c02280190db621545848103012627dc0e489a314722afc37786eb0cca0b1c12f816c81271b6c04981dd1321024e36d804f032e07b2027c9f101f62802022c69d0ce2013a00fc005002a011402a88c10db63adc598889b003d015604e888519dd011600a80550db621544298aef161229945b4804513ee07244d181210dde1bac20d835f085228e433281031196281c22d809f02b1011600286db0122011407e819701f6040c50081ed1325011636d88551612024c4c58d7f0089024e42a8b29158e007a048c69d0ce2013c0598cee80ab001400a8617024609f2022c6db10a62b9442a8b09032e007c4c5899d191e295c02580a308dd007e42a804d03da26d200ac005003200544608045028a34d40d3814f035a05942a681b5027a007c0d2800700162f1c5ba886b10da21943f88bf90fba2b9469984a9182a31e4140858101220ac4681401f835a05942a68b670ba2007c43c88770fe22c2420d8bc70dde0d7c02a401f815619c40d681650a9a1744158810302be054c00f8bd6808b006400285d10172005400c8093008a28644cb8ce5116625f436c885510b6214c584882b15ca29941a28caf162a127c0e180c0808b005436d885b105601140db8151104a01b40f380b505623b641c68f2102dd011600c801501261b6c0028c3f01f6353c42a8b090a9a1bbc12f8aef161a174464b80550ba20112049c9910ee2229c4f589ef12ee1b6442a885b10a621745848b1115ca29944098c97182a2a5c58a849f038603b40b981cf01261df42a88217180e388407f818c802b006400a8d35034e053c0d68165028a001405f8105000e002c5e3886515ca2f5c0434105835a05942a68b670ba219c4158810302be078c0a981a30df6007e1c6868b003d02fe0d681650a9a04f40a280050c5a02ac0df82b306b20134450886b10da1f6c43b81bb0fba02fc6478c1516b6069400585c51116340c1ca8232802b006400285d1002a02e651989f7159a288446581c913461b6c42a8aef1612106c09b86ef04be10a402a8cd71471015631f8d5b0859005600a89c5003200544df80c70db603ec08240158032005407e81030db621545778b1300aa28644cb8ce513f61b6c4298b6915ca133c42a8b09068a2ca458a824d035e083a02ac01902061b6c4298ae5002a03f400285d100aa078407d80451325015636d885515de2c4c4298b6915ca2c2405c8825022206f400d8b35001a0bd402a40b9816a1534377835301e5007e05a8f210cae195405c81c504860a8c1b5801e818b0bcc546404590aa2c245e3854d0dde097c4298ae510ba204c688834115de2c3420d81e503da2c342a6842d092a388458a8507018a0c7a00ac019008a005436d819b028e26440a881dd81f6264a0a3c6db10a62da457282b3028e209408881bd1012143a0cdc9a900b603ec4d54045932e33940a389ae802b0054022899b131633344ce4045808a051c0cd8380808b016c44d89b503da1b6a00ac019002a26440a8899b13161b6c2a6885510a60d0458487b915ca299460a826900ee09d43cc877b0089))) (q (q (ReplayFast.packedGroup 6 0x96002849d0026000401280350db221545848019007e040c019865d0b5a1bb41578353008a27440dc815d01be03742bc8be8808b0014157819901aa056c17282ff15322a7a019c103000200d40098032807f12740be40358002004c311810302f100ae3118178804b127431f8103003200ac01a865d0b5a009409d80130dba21545778b3710ba1dcc4298b6914ca2c2459286ed008a26ec51589f713ca26244b68a0706b6363c5cd803f17ca041c09240458dba1c944298b6914ca2b9400085f5003a029201ac1030026000401580338d3a195432b8bbb05221852015c0050026000418d8623055a044c1bc802b0b5a19dc01980491ca62bc404d8a9f053a0342019c005077e07440b7402b8d3a07ea012c8510009007615c801c804700440024013893a00d4011865d0db6215458486eb0026012c4e54013806a000400986db10a6299407b86211bbe02bc0774013800a00ac2738035003200cc0008023033e14bc022865d004a1a0c12c819901aa0abc3a6835302b630b40094045800a16b406a86710cba0ebc000805905be0b6c363820304520d92011c005006a000400c8045006606e401580230c42040c069802480ab17dc0024045800a00ac000819f006a00cc0118019004a01060208cea804b04e436d885513962c2401286ea806700d4022865d00661b6c42a89cb1612012c3754051800a139c29782670642011c2ca8469094a03c2019c005008a00d407b802b000217d431f8ddf024216b41bb8acf0db638444298a6501de0a1c01983b8808b001401a800102ea011409c86db10aa272c5848ee7009700d400c8103004b00944e84003800a139c310852f0642011c03c8af104ee10ac00180cf0229011601584e70002188416982ab0d3a195c04d8d9c800703942958002804b1d340a486db10aa2bbc59b885315ca1d644d2835b138226fc012820f001a1a5403440358e4a00ae24e802b01c600d401580010c4210c46ef804519b6184434581eb0db6214c5728a651c2202c44dd40459562049a01ac1290057001400086210096004436d885510a621745848ae514ca2da43b98ad5020600d40288055061a015c015804514421d144fb402b8572281c4fd8f0f1402295c564802b091d015e310869d013a33bc33883e705220264136844f00e5015636d885500aa01145108a2b13ee0724145404b800a00043108123002213ac36d885510a62174584875915ca29945b4877315aa00d4028805501ce0ae40228a7f1b4a288451583911afe015c25781391472154437685bf00960cd40ea864b0c9e12dc16240578db6214c53287cb03d61a7430784131139015636d885314ca2b9442a8b09140e27ec4fe807d0322323c5288d7f072637ac0ea81f680a325b44b08b7f12b900d605289ba80031274000402d9c9e001200dc0531362002602183d08003000400480c6800300244e880091392000400c82410035000600c80090002055c013c0050ce219540b781d91c2a392c2f5401b8db2214c572885b105621543ac8b0915de006c2d480190012009c4e581e911321a342e28a8d111616144df8705050a0a3405d896f0fca0f042368648804f002436c885b10a620ac57281e913961714546888b004e05c200dc17d001300140048acd00b62094000837b1a2a01b2004c005001226ec51980010ba20dec4c480190e4a27dc0fa82b9119628840e58ed9173e301c1ae835b00362c14216401b8db2216c41581d31512017c73e40098e4a001408186d910a62b94000837b0036295c34580650d1a00b400486710caa195c14b816f0032385411d8034805b001408186d910a62b94032885d0ee600041bd801b0c56004456a802d0ce217ac020c1d902dd00f61ad81cf00ba10b201acecd006a102a016c6d910a62b941348a6510aa2c2401e8d7f191e305416287770f26074c016885314ca21543dc8b090cde059c15c83931a8e0cf46b481da8037040c36c801903361c944d740018002031c00089d10002006c4e340018002209402d804100e900060008051145626c4392816a80a3006c51989bb008316f4129401b8002006c4d989ff01d60ae41c986db149a214c2df84c28037006400085bd0db2215442d8853164a2bbc58487b910562b945aa80430eda009c00d85a900aa26ac02089a880371b644298ae510b620ac3b68855164a16f4584804316aa2bbc00080630036014202ac057004a108c1ae80550ddd019674180a080a327ec02089ea8003000402889c7000201444e8800100a227240008051134a142c36c885510b6214c5928b0910562b945aa81910036015a000c50b00b62b3400085a90db2214c02bc39305722b9453288f71bd62c6c03240518e4a014c27586db10aa214c42e8aef16122b94532881300a2288c5158a17136222dc16789ed1cea09a46488c15057232f434686ef012a0472028c6db10aa014451983b31375014636d885d1026214c5328ae510aa2c242758077136628644f781910a9a35fc64880511a220ae402b40778db6214c5328ae510b620ac42a8b09164a13ac28585bd04321db4021802700c6006c0bb82b900c9018e02986d910ba204c4298ae510b620ac42a8b0915de26cc4d489af030226c43b68bc7182a2e7c6228063068205ca032c523079d017e25d838e80030614412805b159a01d467281890b7a0ae40d886d910aa) (ReplayFast.packedGroup 6 0x21b41c687dd069208b425440098002040c0f18066800b00045b3400382ca000624e80010006004c36e885316d2031c001813502061c9400f81108003001400480010006045a000c0010006008c6294005803a274400e80090206005c36c885d0ee6214c42a8b0915de006400885a900062b5457289bf139625644e08b1712de03ac0bd84770efa1bb40c78353000a229200ec01d00121b6442a8025005227dc30b87450e4a2882014c01d006a0022012c725003a002430b805500320004081803f002a005c00186d910ba1dcc56a885316d22b9442d8b1110aa2c24577802513f6286c4b0897d13d62ae40738b1708c625bc289817b08ee073c209877d0dda063c49a88a503d602dc30780c9007215c4017402580061b644298b69009e009407d857b1035009603f80030db221743b9800915aa215458480010666279c0c98bc70cba199c60c83e30089005e004801d002e000c0008019004a06e4014816e802300444df4025826205ba00bc017003b007401989d1004a1b62002c0b7000900964298ae510b620ac42a89c913963ad42e280c4803b1b64004800100460074019800310ba1dcc56a81030e4a216c415802510a62da40158a331472281c22d808a805713f442d882b009e03ec6e48bd2803b002400080230066006400e402591762882004c49d0012031c3928024802f005c0004025801200aa00fc1bd17c9005e00a816f048a09fc63b82ff02320672004c033027237c400b80031d5e21545848b25006604e400489c6802f1c9400c8025027237c400b86d6803b000c00e89f7003e27ba002c071000900ee02981aa807330b4002402f821a0012016c039000900a64a2800480472b8c002402194b2001200dc2e7000900561b38004801f0c740024003893a00140008003001e010400286710d060dc409680d5185a0402007c00f0006006c011810300321b5c42a8aef166e005200dc005064200b2007c003000200c4002862b078e17dc63e806b025a035461682928007003c001802306da1b6c42a8b09164a000401881390e9a04e401189c70046002600489ca802f21545928b090dd639d42ba800980a616fc375814900020ccc6cd858b0011004602689c48007000c007c023018d000e00d8003000a0004018813902d216a410680231be21b5c42a8b25161208842578011138e014c2aa8df10292008403d83eb09fe023412d800f14bd004611089ed0316005a001c0010036008c00889d10272000c5fa8639008e14bc273846907c601e420986d710aa2c942ed8a230e862b6a008c0050c720c84023859506ee01ac0018103016a004401d401b805e006c019800106661b5c42a8b25161200a2018c16f000a02d4018402f804600bc36b885516120b8c019c005000202d40b78031848a09fc63e8675017900be002802301b226fa011c0050046000422f816e805701d4070810e804700c4019802f000a000478d8023005500ce3928711006601d407086d68067001400080391e3600ae39286d700562152018c711006201d436d88530e4a032a018c00500023c6c01186dd10aa1c94015cb09164a000419980250053014c09c84af052a088473a8207029215d42df804317920f42012c00500020d9c05a80f280031274000401d92ee0c644ad4011854e0b6c14f820a8003000400e801113a20094014836d022e000c0154029800a00041b681170006188c06383050186006c0b0803310ee00a47084003800a188c1bb80030b5a0142012c17d003b1c940128001044e040c36b801d08a2214c572830f0d9100960088001060a00940b7402f861e01b2012c14b00090046002800100220db408b80250a7e18b41a781df07b62912012c005022e05a41b6401b82d20012009c31102690046002801100b62094000830f00da0dec1d3807480231c940818013002217440008c530dae2154584801d10ba204c22880f9044e214c5728c8f1afe01941348c15063e023c52b868b0032009c00d401180021144629830f0021004e0028103041a0dec0098011146626ec1d38a2a8023001400886d710a62b9442d882b171603e40128a19142e05dc4fd89d909ca1db455c84bd0785004e00080130622255a012c00510a62b940328c1510ba204c42a87b916122c9407c801116aa00946bf8269191e0c7c0478339057201ba012c0011e4626ac4d38b9105de319a00dc85515de2cdc4298ae5161235fc64780250af63c3c00d402590a62b9410a86fb0a9a1a3a00ec30f12f9006e375803d0ddd004e36b82bf10aa216c429882b15ca004c188896080270c446478b091afe25944478963182a00ba000c49d0026000400d802503062b3402d818905721b6442a88530f722b945328b1b14ae37ac2918cbd04ea1dec018864715ed006e0098acd002601d436c885314ca2b9402d80010bea0ae4535801c8027001400d80130032000430b838702dd011602986d910aa2bbc5cf82fd0a0d00fe0028617111100d6002828306f2185c02a806b01b630b404040258c2e015404e809b014d006e24e80250026006c00c8afd006704e459289cb137a271c0f789be8037006400980250db221545928b0900360004030872502721b6442a8b090dda0d6c1ae8b250442214c57281cb1cea081c0e085bf1736005c2c58c8f00ba073a00dc139044212bc3768149136a26c42df858b0035)) (q (ReplayFast.packedGroup 3 0x2400a801b0c2206cc6ec40098002000c2a680ab019a10145bf4007893a00040d380010032002469a813d0016004c0d280070002171400a80110549004e0188008801700040048d350062002a004c001034e000409e8009034a34d405580cd094d002600080130d16006400481031a6a04f43928005000600040af814f035a078c2a68bd7007630943fe862b170a058a009c019004e0022008c0010006053c2a68bc716ea21b41c687dd15e5002600081a70e4a00140008003025e34d409e81ad001200640a7854d00220e9404340118002005400880b50206008422c815e80230004001813d034a001c00584af1116) (q (ReplayFast.packedGroup 2 0x2600081a70e4a00040018005093a34d400c814f035a153400481cd0206078c28087f1007500260008003000a00640a781ad0a9a127469a812f0012050c081815f03c62f943fe803a801300040028003000e188400c814f035a153424e8d3501f2003c016810302be078c01d832b0ffa140c28780b70826) (ReplayFast.packedGroup 1 0x81a70e4a12740008005000600640a781ad0a9a001c00486171a6a040c0af81e30e8a00ec61287fb101e1fc400684cf0a1e233401b84350151)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h105 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z4127,Z931,Z931⟩,Z1727,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z309 71),Z3896,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1124 7),Z1895,(R u120 Z2791 120)⟩,⟨⟨Z538,Z3967,Z538,Z538⟩,(R (R u27 Z1347 27) u59 59),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4042,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1523,Z2392,Z3472⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3782,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z998,Z4146,Z998,Z998⟩,Z1763,(R u120 Z2679 120)⟩,⟨⟨(R u1 Z370 1),(R Z3914 u32 32),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1187 u32 32) u56 56),(R u70 Z1947 70),(R u120 Z2835 120)⟩,⟨⟨(R Z601 u5 5),Z3988,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1415,Z2254,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z790,Z4061,Z790,Z790⟩,Z1563,Z2430,Z3563⟩⟩,⟨⟨⟨Z162,Z3824,Z162,Z162⟩,Z1043,Z1799,Z2701⟩,⟨⟨Z433,Z3930,Z433,Z433⟩,(R u57 Z1235 57),(R u71 Z1991 71),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u6 Z642 6),Z4004,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1457,(R u105 Z2309 105),Z3337⟩,⟨⟨Z854,(R Z4092 u32 32),Z854,Z854⟩,Z1627,(R u57 Z2496 57),Z3602⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3866,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1086 70),Z1847,Z2759⟩,⟨⟨Z474,Z3951,Z474,Z474⟩,(R (R Z1318 u89 89) u122 122),(R u120 Z2043 120),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4024,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1500,Z2359,Z3388⟩,⟨⟨Z889,Z4110,Z889,Z889⟩,(R u105 (R u65 Z1684 65) 105),(R (R Z2567 u52 52) u58 58),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z949 u91 91),(R Z4132 u45 45),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1736,Z2639⟩,⟨⟨(R u71 Z313 71),Z3900,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),(R u6 Z1914 6),Z2804⟩,⟨⟨(R Z553 u44 44),Z3973,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u27 Z1378 27),(R Z2169 u122 122),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z746,Z4047,Z746,Z746⟩,Z1530,Z2410,Z3495⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3787,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1002,Z4151,Z1002,Z1002⟩,Z1774,(R u120 Z2684 120)⟩,⟨⟨(R u1 Z382 1),Z3918,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1200,Z1952,(R u120 Z2839 120)⟩,⟨⟨Z612,Z3992,Z612,Z612⟩,Z1419,Z2262,Z3317⟩,⟨⟨(R u1 Z798 1),Z4079,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1575,Z2435,Z3569⟩⟩,⟨⟨⟨Z189,Z3837,Z189,Z189⟩,(R Z1053 u69 69),(R (R Z1823 u44 44) u52 52),(R Z2721 u61 61)⟩,⟨⟨Z442,Z3936,Z442,Z442⟩,Z1277,(R u71 Z1999 71),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u6 Z653 6),Z4010,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1476 u89 89) u125 125),Z2329,Z3352⟩,⟨⟨Z863,(R Z4096 u32 32),Z863,Z863⟩,Z1634,(R u57 Z2503 57),Z3623⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3875,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),Z1851,Z2770⟩,⟨⟨(R u27 Z490 27),Z3955,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1323 27),Z2059,Z3178⟩,⟨⟨(R u7 Z700 7),Z4029,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1509,Z2363,Z3413⟩,⟨⟨Z897,(R Z4114 u45 45),Z897,Z897⟩,Z1699,(R (R Z2588 u113 113) u122 122),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,(R Z4137 u45 45),Z972,Z972⟩,Z1745,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3904,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1148 71),(R u6 Z1921 6),Z2819⟩,⟨⟨Z560,Z3977,Z560,Z560⟩,(R u27 Z1385 27),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z769,Z4052,Z769,Z769⟩,(R u27 Z1546 27),Z2419,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,Z4156,Z1019,Z1019⟩,Z1780,Z2688⟩,⟨⟨(R u105 (R u65 Z403 65) 105),(R Z3922 u45 45),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1968 7),Z2844⟩,⟨⟨Z619,Z3996,Z619,Z619⟩,(R Z1426 u91 91),Z2268,Z3321⟩,⟨⟨Z814,Z4083,Z814,Z814⟩,(R Z1583 u91 91),(R (R Z2458 u44 44) u64 64),Z3575⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3854,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1065 6),Z1827,(R Z2726 u61 61)⟩,⟨⟨Z453,Z3941,Z453,Z453⟩,(R Z1291 u58 58),(R u71 Z2004 71),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z670 70),Z4014,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),Z2343,Z3375⟩,⟨⟨Z873,(R Z4101 u32 32),Z873,Z873⟩,(R u1 Z1653 1),Z2541,Z3641⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3879,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1103 70),Z1880,(R u120 Z2780 120)⟩,⟨⟨Z504,Z3959,Z504,Z504⟩,(R u27 Z1330 27),(R u121 (R u105 Z2100 105) 121),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z706 7),Z4034,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,Z2374,Z3434⟩,⟨⟨(R u27 Z903 27),Z4118,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1707,(R (R Z2592 u113 113) u122 122),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3775,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z977 u52 52),Z4141,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1751,Z2675⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3908,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1155 71),(R u70 Z1935 70),Z2824⟩,⟨⟨Z577,Z3982,Z577,Z577⟩,Z1395,(R u105 Z2211 105),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z778,Z4056,Z778,Z778⟩,(R u27 Z1552 27),Z2424,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3817,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1035,Z4161,Z1035,Z1035⟩,Z1789,(R u120 Z2692 120)⟩,⟨⟨Z424,Z3926,Z424,Z424⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1976 7),Z2849⟩,⟨⟨(R Z628 u69 69),Z4000,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),Z2272,Z3328⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4088,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u128 Z1617 128),(R u128 Z2480 128),Z3591⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3861,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1073 6),Z1837,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z463,Z3945,Z463,Z463⟩,(R Z1295 u58 58),Z2022,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),(R Z4019 u32 32),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1488,(R Z2351 u45 45),Z3382⟩,⟨⟨Z880,Z4105,Z880,Z880⟩,(R u65 Z1673 65),Z2560,Z3651⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3883,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1116 7),Z1886,Z2784⟩,⟨⟨Z527,Z3963,Z527,Z527⟩,(R u27 Z1339 27),(R u121 (R u105 Z2107 105) 121),Z3231⟩,⟨⟨(R u71 Z723 71),Z4038,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1518,Z2382,Z3445⟩,⟨⟨(R u27 Z913 27),(R Z4123 u45 45),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1718,Z2607,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3746,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z937,Z4129,Z937,Z937⟩,Z1730,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z310 71),Z3897,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1126 7),(R Z1900 u69 69),(R u120 Z2792 120)⟩,⟨⟨(R Z550 u44 44),Z3968,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u27 Z1348 27) u59 59),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u128 Z3247 128)⟩,⟨⟨(R u71 Z732 71),Z4043,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1525,Z2399,Z3481⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3783,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z999,Z4147,Z999,Z999⟩,Z1768,(R u120 Z2680 120)⟩,⟨⟨(R u1 Z373 1),Z3915,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1194,(R u70 Z1949 70),(R u120 Z2836 120)⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R Z3989 u32 32),(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1416,Z2256,(R u128 Z3309 128)⟩,⟨⟨Z791,Z4062,Z791,Z791⟩,Z1564,Z2431,Z3564⟩⟩,⟨⟨⟨Z163,Z3830,Z163,Z163⟩,Z1045,Z1800,Z2704⟩,⟨⟨Z434,Z3933,Z434,Z434⟩,Z1269,(R u71 Z1993 71),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u6 Z647 6),Z4005,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1462,(R u105 Z2315 105),Z3339⟩,⟨⟨Z856,(R (R Z4093 u32 32) u45 45),Z856,Z856⟩,(R u128 Z1628 128),(R u57 Z2497 57),Z3610⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3868,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1089 70),Z1848,Z2760⟩,⟨⟨(R u27 Z477 27),Z3952,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1319 u89 89) u122 122),(R u120 Z2049 120),(R u128 Z3097 128)⟩,⟨⟨(R u7 Z694 7),Z4025,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1502 u32 32),Z2360,Z3390⟩,⟨⟨Z892,Z4111,Z892,Z892⟩,Z1693,Z2579,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z950 u91 91),(R Z4133 u45 45),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1741,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3901,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),(R u6 Z1915 6),Z2806⟩,⟨⟨Z554,Z3974,Z554,Z554⟩,(R u27 Z1379 27),Z2170,(R u128 Z3294 128)⟩,⟨⟨Z752,Z4049,Z752,Z752⟩,Z1533,Z2411,Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3789,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1003,Z4152,Z1003,Z1003⟩,Z1775,(R u120 Z2685 120)⟩,⟨⟨(R Z391 u41 41),Z3919,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u120 Z1202 120),Z1958,(R u120 Z2840 120)⟩,⟨⟨Z613,Z3993,Z613,Z613⟩,Z1420,Z2263,Z3318⟩,⟨⟨(R u1 Z802 1),Z4080,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1576,Z2439,Z3570⟩⟩,⟨⟨⟨Z190,Z3839,Z190,Z190⟩,(R Z1054 u69 69),(R (R Z1824 u44 44) u52 52),(R Z2722 u61 61)⟩,⟨⟨Z443,Z3937,Z443,Z443⟩,Z1280,(R u71 Z2000 71),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u70 Z661 70),Z4011,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1477 u89 89) u125 125),Z2340,Z3353⟩,⟨⟨Z866,(R Z4097 u32 32),Z866,Z866⟩,(R u1 Z1644 1),(R u57 Z2505 57),Z3629⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3876,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1097 70),Z1852,Z2771⟩,⟨⟨(R u27 Z493 27),Z3956,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1325 27),(R u121 (R u105 Z2093 105) 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4030,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1510,Z2365,Z3417⟩,⟨⟨Z898,Z4115,Z898,Z898⟩,Z1701,(R (R Z2589 u113 113) u122 122),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z973 u52 52),(R Z4138 u45 45),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1746,(R Z2645 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3905,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1150 71),(R u6 Z1923 6),Z2820⟩,⟨⟨Z574,Z3978,Z574,Z574⟩,Z1389,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u128 Z3300 128)⟩,⟨⟨Z771,Z4053,Z771,Z771⟩,(R u27 Z1547 27),Z2420,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3810,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1022,Z4157,Z1022,Z1022⟩,Z1783,Z2689⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3923,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u57 Z1223 57),(R u7 Z1971 7),Z2845⟩,⟨⟨Z622,(R Z3997 u45 45),Z622,Z622⟩,Z1428,Z2269,Z3323⟩,⟨⟨(R u65 Z821 65),Z4084,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1584,(R Z2459 u64 64),Z3577⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3858,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u6 Z1067 6),Z1828,Z2736⟩,⟨⟨Z457,Z3942,Z457,Z457⟩,(R Z1292 u58 58),Z2005,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z673 70),Z4015,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2345,Z3376⟩,⟨⟨Z875,Z4102,Z875,Z875⟩,(R u1 Z1656 1),Z2547,Z3642⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3880,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,Z1881,(R u120 Z2781 120)⟩,⟨⟨Z507,Z3960,Z507,Z507⟩,(R u27 Z1333 27),(R u121 (R u105 Z2102 105) 121),(R u128 Z3199 128)⟩,⟨⟨(R u71 Z714 71),(R Z4035 u32 32),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1514,Z2376,Z3437⟩,⟨⟨Z905,Z4120,Z905,Z905⟩,Z1710,(R Z2593 u122 122),Z3712⟩⟩⟩,⟨⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨Z978,Z4142,Z978,Z978⟩,Z1752,Z2676⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3911,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1156 71),(R u70 Z1938 70),(R Z2829 u56 56)⟩,⟨⟨Z578,Z3983,Z578,Z578⟩,Z1412,(R Z2221 u123 123),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z784,Z4057,Z784,Z784⟩,(R u27 Z1553 27),Z2425,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,Z4165,Z1037,Z1037⟩,Z1794,Z2693⟩,⟨⟨Z425,Z3927,Z425,Z425⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1977 7),Z2850⟩,⟨⟨Z633,Z4001,Z633,Z633⟩,(R Z1453 u61 61),Z2273,Z3331⟩,⟨⟨Z845,Z4089,Z845,Z845⟩,(R u128 Z1622 128),Z2483,Z3593⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3862,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1074 6),Z1839,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z466,Z3946,Z466,Z466⟩,Z1306,(R Z2034 u56 56),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z682,Z4021,Z682,Z682⟩,Z1490,Z2356,Z3384⟩,⟨⟨Z882,Z4106,Z882,Z882⟩,(R u105 (R u65 Z1675 65) 105),(R (R Z2562 u52 52) u58 58),Z3654⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3884,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1118 7),Z1889,Z2785⟩,⟨⟨Z528,Z3964,Z528,Z528⟩,(R (R u27 Z1344 27) u59 59),(R u121 (R u105 Z2109 105) 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),(R Z4039 u45 45),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1519,Z2388,Z3446⟩,⟨⟨(R u27 Z916 27),Z4124,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1720,Z2613,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3749,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z945 u91 91),Z4130,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1731,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z311 71),Z3898,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),(R Z1901 u69 69),Z2796⟩,⟨⟨(R Z551 u44 44),Z3969,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1375,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3257⟩,⟨⟨Z735,Z4045,Z735,Z735⟩,Z1526,Z2401,Z3489⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3784,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1000,Z4148,Z1000,Z1000⟩,Z1769,Z2681⟩,⟨⟨(R u1 Z376 1),Z3916,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u120 Z1196 120),(R u70 Z1950 70),(R u120 Z2837 120)⟩,⟨⟨Z609,(R Z3990 u32 32),Z609,Z609⟩,Z1417,Z2258,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z792,(R Z4077 u32 32),Z792,Z792⟩,Z1569,Z2432,Z3566⟩⟩,⟨⟨⟨Z164,Z3833,Z164,Z164⟩,Z1048,Z1806,Z2707⟩,⟨⟨Z437,Z3934,Z437,Z437⟩,Z1274,(R u71 Z1994 71),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u6 Z650 6),Z4006,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1468,(R u105 Z2320 105),Z3341⟩,⟨⟨Z858,(R Z4094 u32 32),Z858,Z858⟩,(R u128 Z1629 128),(R u57 Z2499 57),Z3613⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3873,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),Z1849,Z2761⟩,⟨⟨(R u27 Z480 27),(R Z3953 u32 32),(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1320 u89 89) u122 122),(R u120 Z2051 120),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z695 7),Z4026,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1505 u32 32),Z2361,Z3410⟩,⟨⟨Z894,Z4112,Z894,Z894⟩,Z1696,Z2580,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,(R Z4134 u45 45),Z951,Z951⟩,Z1743,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z315,Z3902,Z315,Z315⟩,(R u71 Z1142 71),(R u6 Z1918 6),Z2817⟩,⟨⟨Z555,Z3975,Z555,Z555⟩,(R u27 Z1383 27),Z2188,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R Z760 u32 32),(R Z4050 u32 32),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1534,Z2412,Z3512⟩⟩,⟨⟨⟨Z88,Z3801,Z88,Z88⟩,⟨Z1004,Z4153,Z1004,Z1004⟩,Z1777,(R u120 Z2686 120)⟩,⟨⟨(R u65 Z396 65),Z3920,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1207 120),(R u7 Z1965 7),(R u120 Z2841 120)⟩,⟨⟨Z616,Z3994,Z616,Z616⟩,Z1421,Z2264,Z3319⟩,⟨⟨(R u1 Z804 1),(R Z4081 u45 45),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1581 u91 91),Z2450,Z3572⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3840,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,(R (R Z1825 u44 44) u52 52),(R Z2724 u61 61)⟩,⟨⟨Z448,Z3938,Z448,Z448⟩,Z1281,(R u71 Z2002 71),(R u120 Z2904 120)⟩,⟨⟨(R u70 Z664 70),Z4012,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1478 u125 125),Z2341,Z3372⟩,⟨⟨Z868,(R Z4099 u32 32),Z868,Z868⟩,(R u1 Z1647 1),(R u57 Z2506 57),Z3632⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3877,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1100 70),(R (R Z1874 u5 5) u45 45),(R Z2776 u56 56)⟩,⟨⟨Z496,Z3957,Z496,Z496⟩,(R u27 Z1327 27),(R u121 (R u105 Z2096 105) 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4031,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1511,Z2367,Z3424⟩,⟨⟨(R u27 Z900 27),Z4116,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1704,(R Z2590 u113 113),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z975 u52 52),(R Z4139 u45 45),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1748,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3906,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1152 71),(R u6 Z1924 6),Z2821⟩,⟨⟨Z575,Z3980,Z575,Z575⟩,Z1390,(R (R Z2195 u44 44) u59 59),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z772,(R Z4054 u45 45),Z772,Z772⟩,Z1549,Z2421,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3811,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1025 u5 5),Z4159,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,(R u120 Z2690 120)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3924,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u57 Z1225 57),(R u7 Z1973 7),Z2846⟩,⟨⟨Z625,(R Z3998 u45 45),Z625,Z625⟩,Z1430,Z2270,Z3324⟩,⟨⟨(R u65 Z824 65),Z4085,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1585 u91 91),(R (R Z2460 u44 44) u64 64),Z3578⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3859,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1069 6),Z1835,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z459,Z3943,Z459,Z459⟩,(R Z1293 u58 58),Z2011,Z3052⟩,⟨⟨(R u70 Z676 70),Z4016,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1486,Z2346,Z3378⟩,⟨⟨Z876,Z4103,Z876,Z876⟩,(R Z1661 u41 41),Z2548,Z3644⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3881,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,Z1883,(R u120 Z2782 120)⟩,⟨⟨(R Z524 u91 91),(R Z3961 u45 45),(R Z524 u91 91),(R Z524 u91 91)⟩,(R u27 Z1334 27),(R u121 (R u105 Z2104 105) 121),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4036,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1516,Z2378,Z3441⟩,⟨⟨(R u27 Z907 27),Z4121,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1715,Z2594,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3778,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z979,Z4144,Z979,Z979⟩,Z1754,Z2677⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3912,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1158,(R u70 Z1941 70),(R u120 Z2833 120)⟩,⟨⟨Z579,Z3984,Z579,Z579⟩,Z1413,Z2250,(R u128 Z3306 128)⟩,⟨⟨Z787,Z4058,Z787,Z787⟩,(R Z1558 u32 32),Z2427,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3820,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1039,Z4166,Z1039,Z1039⟩,Z1796,Z2697⟩,⟨⟨Z428,Z3928,Z428,Z428⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1978 7),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u6 Z638 6),Z4002,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1454 u61 61),Z2306,Z3333⟩,⟨⟨Z847,(R Z4090 u32 32),Z847,Z847⟩,(R u128 Z1623 128),(R u57 Z2490 57),Z3596⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3863,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1076 6),Z1841,Z2753⟩,⟨⟨Z469,Z3947,Z469,Z469⟩,Z1312,(R Z2035 u56 56),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z686,Z4022,Z686,Z686⟩,Z1491,Z2357,Z3385⟩,⟨⟨Z884,Z4107,Z884,Z884⟩,(R u65 Z1679 65),(R (R Z2563 u52 52) u58 58),Z3656⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3885,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1120 7),Z1890,Z2786⟩,⟨⟨Z529,Z3965,Z529,Z529⟩,(R (R u27 Z1345 27) u59 59),Z2117,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4040,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1520,Z2389,Z3469⟩,⟨⟨Z925,Z4125,Z925,Z925⟩,Z1722,(R (R Z2615 u52 52) u59 59),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z948 u91 91),Z4131,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1733,Z2630⟩,⟨⟨(R u71 Z312 71),Z3899,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),Z1905,Z2797⟩,⟨⟨(R Z552 u44 44),Z3970,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1377 27),(R (R Z2143 u44 44) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z739,Z4046,Z739,Z739⟩,Z1529,(R Z2404 u45 45),Z3491⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3786,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1001,Z4150,Z1001,Z1001⟩,Z1773,Z2683⟩,⟨⟨(R u1 Z379 1),Z3917,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u120 Z1198 120),(R u70 Z1951 70),(R u120 Z2838 120)⟩,⟨⟨Z610,Z3991,Z610,Z610⟩,Z1418,Z2259,(R u128 Z3313 128)⟩,⟨⟨(R u1 Z795 1),Z4078,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1570,Z2433,Z3568⟩⟩,⟨⟨⟨Z187,Z3835,Z187,Z187⟩,(R Z1051 u69 69),(R (R Z1820 u44 44) u52 52),Z2713⟩,⟨⟨Z440,Z3935,Z440,Z440⟩,Z1275,(R u71 Z1997 71),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u6 Z651 6),Z4009,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1475 u89 89),(R Z2326 u125 125),Z3351⟩,⟨⟨Z860,(R Z4095 u32 32),Z860,Z860⟩,(R u128 Z1633 128),(R u57 Z2502 57),Z3620⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3874,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),Z1850,Z2762⟩,⟨⟨(R u27 Z484 27),(R Z3954 u32 32),(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1321 u122 122),(R u120 Z2054 120),Z3158⟩,⟨⟨(R u7 Z697 7),Z4027,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1508,Z2362,Z3412⟩,⟨⟨Z896,Z4113,Z896,Z896⟩,Z1698,Z2583,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,(R Z4135 u45 45),Z954,Z954⟩,Z1744,(R Z2643 u113 113)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3903,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1146 71),(R u6 Z1920 6),Z2818⟩,⟨⟨Z557,Z3976,Z557,Z557⟩,(R u27 Z1384 27),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R Z763 u32 32),Z4051,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u27 Z1545 27),Z2415,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1017,Z4155,Z1017,Z1017⟩,Z1778,Z2687⟩,⟨⟨(R u65 Z399 65),(R Z3921 u45 45),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1210,(R u7 Z1967 7),Z2843⟩,⟨⟨Z618,Z3995,Z618,Z618⟩,(R Z1423 u91 91),Z2267,Z3320⟩,⟨⟨(R u1 Z811 1),Z4082,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1582 u91 91),(R (R Z2456 u44 44) u64 64),Z3574⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3841,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1063 6),Z1826,(R Z2725 u61 61)⟩,⟨⟨Z450,Z3940,Z450,Z450⟩,Z1286,(R u71 Z2003 71),(R u120 Z2908 120)⟩,⟨⟨(R u70 Z667 70),Z4013,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1479 u89 89) u125 125),Z2342,Z3373⟩,⟨⟨Z872,(R Z4100 u32 32),Z872,Z872⟩,(R u1 Z1650 1),Z2511,Z3633⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3878,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1102 70),(R (R Z1876 u5 5) u45 45),(R Z2777 u56 56)⟩,⟨⟨Z501,Z3958,Z501,Z501⟩,(R u27 Z1328 27),(R u121 (R u105 Z2098 105) 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4032,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,Z2372,Z3425⟩,⟨⟨Z902,Z4117,Z902,Z902⟩,Z1705,(R (R Z2591 u113 113) u122 122),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3773,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z976 u52 52),Z4140,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1749,(R u120 Z2674 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3907,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1153 71),(R u6 Z1925 6),Z2823⟩,⟨⟨Z576,Z3981,Z576,Z576⟩,Z1391,(R (R Z2196 u41 41) u59 59),(R u128 Z3303 128)⟩,⟨⟨Z777,Z4055,Z777,Z777⟩,Z1550,Z2422,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3816,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1027 u5 5),Z4160,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1786,(R u120 Z2691 120)⟩,⟨⟨Z421,Z3925,Z421,Z421⟩,(R u57 Z1226 57),(R u7 Z1974 7),Z2847⟩,⟨⟨(R Z627 u69 69),Z3999,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),Z2271,Z3327⟩,⟨⟨(R u65 Z830 65),Z4087,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1586 u91 91),(R (R Z2461 u44 44) u64 64),Z3589⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3860,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1071 6),Z1836,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z460,Z3944,Z460,Z460⟩,(R Z1294 u58 58),Z2016,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4018,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1487,Z2348,Z3380⟩,⟨⟨Z878,(R Z4104 u45 45),Z878,Z878⟩,(R u65 Z1670 65),Z2551,Z3645⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3882,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1113 7),Z1884,(R u120 Z2783 120)⟩,⟨⟨(R Z526 u91 91),(R Z3962 u45 45),(R Z526 u91 91),(R Z526 u91 91)⟩,(R u27 Z1336 27),(R u121 (R u105 Z2106 105) 121),Z3211⟩,⟨⟨(R u71 Z721 71),Z4037,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1517,Z2381,Z3443⟩,⟨⟨(R u27 Z909 27),Z4122,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1716,Z2606,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3780,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z992,Z4145,Z992,Z992⟩,Z1760,(R u120 Z2678 120)⟩,⟨⟨Z368,(R Z3913 u32 32),Z368,Z368⟩,Z1163,(R u70 Z1944 70),(R u120 Z2834 120)⟩,⟨⟨Z580,Z3987,Z580,Z580⟩,Z1414,Z2253,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z789,Z4060,Z789,Z789⟩,Z1562,Z2429,Z3550⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,⟨Z1041,Z4167,Z1041,Z1041⟩,Z1798,Z2700⟩,⟨⟨Z431,Z3929,Z431,Z431⟩,(R u57 Z1234 57),(R u71 Z1988 71),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u6 Z641 6),Z4003,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1456,(R u105 Z2307 105),Z3335⟩,⟨⟨Z849,(R Z4091 u32 32),Z849,Z849⟩,(R u128 Z1626 128),(R u57 Z2493 57),Z3598⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3864,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1077 6),Z1846,Z2758⟩,⟨⟨Z472,Z3948,Z472,Z472⟩,(R (R Z1317 u89 89) u122 122),Z2038,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u7 Z688 7),(R Z4023 u45 45),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1499,Z2358,Z3386⟩,⟨⟨Z886,Z4108,Z886,Z886⟩,(R u105 (R u65 Z1681 65) 105),(R (R Z2565 u52 52) u58 58),Z3658⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3895,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1122 7),Z1892,(R u120 Z2790 120)⟩,⟨⟨Z532,Z3966,Z532,Z532⟩,(R (R u27 Z1346 27) u59 59),Z2135,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4041,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1522,Z2390,Z3470⟩,⟨⟨Z928,Z4126,Z928,Z928⟩,Z1725,(R (R Z2616 u52 52) u59 59),Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
