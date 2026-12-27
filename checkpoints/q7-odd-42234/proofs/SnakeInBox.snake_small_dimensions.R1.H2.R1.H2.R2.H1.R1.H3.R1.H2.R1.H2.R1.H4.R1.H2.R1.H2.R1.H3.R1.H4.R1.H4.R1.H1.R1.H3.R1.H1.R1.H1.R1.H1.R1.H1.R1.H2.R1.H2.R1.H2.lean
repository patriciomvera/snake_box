import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 548883) (lf 8120639529) (lf 8389369933) (lf 3424537)) (node (lf 12483526811) (lf 106115557138589) (lf 61029942616103) (lf 3473749)) (node (lf 55528357437477) (lf 6778593349) (lf 130307900350669) (lf 98966247473176)) (node (lf 15906250925) (lf 7449731147) (lf 140754468831420) (lf 128658162139236))) (node (node (lf 1695903) (lf 136901614280857) (lf 15101321423) (lf 3522857)) (node (lf 10805813397) (lf 69823350956079) (lf 66527500755045) (lf 3424613)) (node (lf 6912548903) (lf 44535120453701) (lf 69826438324303) (lf 125355600674856)) (node (lf 12819226795) (lf 53331750395977) (lf 140203706269886) (lf 139654889193596))) (node (node (lf 99516339658901) (lf 103366643761306) (lf 123710025212113) (lf 3408183)) (node (lf 12819112095) (lf 1144019871287689390) (lf 136904835899593) (lf 3342703)) (node (lf 128104447402149) (lf 7181279307) (lf 1076488969238724782) (lf 139650057355316)) (node (lf 434227) (lf 14967054535) (lf 3162371) (lf 434227))) (node (node (lf 84122774184073) (lf 68723839311901) (lf 1876069) (lf 3522881)) (node (lf 10625756950164884652056) (lf 141300197630113) (lf 131407546245291) (lf 3187075)) (node (lf 12550791339) (lf 13758980293) (lf 140754200232120) (lf 138551351017536)) (node (lf 103366241058964) (lf 190221820592202) (lf 3178765) (lf 103366241058964)))) (node (node (node (lf 145140366901257) (lf 66524816023605) (lf 138553499295948) (lf 3244315)) (node (lf 4093878299) (lf 139100905971885) (lf 13208337187768711561254) (lf 3391835)) (node (lf 11611218085) (lf 13691846853) (lf 139104127590605) (lf 123155503644696)) (node (lf 1433647) (lf 14027448519) (lf 210015244632158) (lf 139653278580836))) (node (node (lf 1812111379) (lf 136901614182553) (lf 140202833862815) (lf 3309867)) (node (lf 14832345237) (lf 69823216705583) (lf 66527500754985) (lf 3359079)) (node (lf 15503532199) (lf 12101532530700077023240) (lf 13503516619794991923246) (lf 136350717116456)) (node (lf 16040583343) (lf 123709085573321) (lf 141304358969569) (lf 16040583343))) (node (node (lf 1677910035) (lf 35738222026797) (lf 8302034753247350751392) (lf 3522871)) (node (lf 14966579355) (lf 1581121) (lf 1117020816129425576) (lf 3424627)) (node (lf 8560081976655523119240) (lf 13826097355) (lf 24831082546) (lf 126456320278586)) (node (lf 417811) (lf 122060287819926) (lf 3227907) (lf 417811))) (node (node (lf 88520954912905) (lf 95509714830349899919622172) (lf 55531981545509) (lf 3408201)) (node (lf 106113677893785) (lf 9445602264933595480224) (lf 130857655943338) (lf 3416479)) (node (lf 4094009387) (lf 14832771277) (lf 2072701) (lf 126457259802696)) (node (lf 1396146674166186006) (lf 1810525) (lf 3293453) (lf 1396146674166186006)))) (node (node (node (lf 13423149193) (lf 66524816023593) (lf 1826911) (lf 3277089)) (node (lf 6241394717) (lf 9298023808193998979228) (lf 131407277777063) (lf 3375457)) (node (lf 15369412773) (lf 56629748359235) (lf 1067481769849749676) (lf 1245208)) (node (lf 7449468971) (lf 14966972619) (lf 1720444884026638398) (lf 139653412798566))) (node (node (lf 29138736029715) (lf 34638710399003) (lf 1843297) (lf 3309873)) (node (lf 4228128799) (lf 106115691405487) (lf 57731139051561) (lf 3506535)) (node (lf 1384489) (lf 114912455598217) (lf 131407411994831) (lf 105565196386356)) (node (lf 35737416622121) (lf 123159329751240) (lf 141304224751809) (lf 35737416622121))) (node (node (lf 10604445847) (lf 33539064504349) (lf 9445746396616225063072) (lf 3178813)) (node (lf 1318945) (lf 11806208975238779568160) (lf 61030211084387) (lf 3252619)) (node (lf 1400875) (lf 5436448843) (lf 25233924152) (lf 139650460008506)) (node (lf 11363464596172608782372) (lf 16711885001) (lf 3416479) (lf 11363464596172608782372))) (node (node (lf 7969822190145161560200) (lf 106115557187741) (lf 13134550210374361710628) (lf 3195211)) (node (lf 864779649745649816) (lf 6644392003) (lf 59930565189677) (lf 3539325)) (node (lf 7315267629) (lf 15906611405) (lf 208915598639164) (lf 139651399532616)) (node (lf 4362543157) (lf 761933) (lf 3244303) (lf 4362543157)))) (node (node (node (lf 1679533) (lf 106115288703129) (lf 69825498701903) (lf 3375401)) (node (lf 10805813403) (lf 69823350956091) (lf 1071984270166769830) (lf 3514795)) (node (lf 1026919682631073957) (lf 15503794375) (lf 1957999) (lf 98967321215016)) (node (lf 11879702699) (lf 16040845519) (lf 140754603065566) (lf 139653681234026))) (node (node (lf 1946361877) (lf 11584834533905444192282) (lf 1585320401457348640) (lf 3473717)) (node (lf 4228112407) (lf 140200686117023) (lf 128108608659625) (lf 3309933)) (node (lf 89464347826474012186542088) (lf 8560262142083443769480) (lf 140203773452495) (lf 126455917625396)) (node (lf 106114751783081) (lf 186923151294484) (lf 1157564759124410560) (lf 106114751783081))) (node (node (lf 10330428896601853558792) (lf 35738221977645) (lf 7181492323) (lf 3350935)) (node (lf 53328528777241) (lf 141300197744825) (lf 59930565173291) (lf 3449251)) (node (lf 11745468587) (lf 6241755205) (lf 141303956185273) (lf 126456722931776)) (node (lf 11363464596172608667668) (lf 123709622395033) (lf 3547567) (lf 11363464596172608667668))) (node (node (lf 3959644179) (lf 139100906021045) (lf 129757943210148) (lf 3342673)) (node (lf 1400999) (lf 55530505150531) (lf 68726792429613) (lf 3441023)) (node (lf 11879686315) (lf 5436465223) (lf 141304224653533) (lf 1835104)) (node (lf 4362543145) (lf 8389402717) (lf 3277077) (lf 4362543145))))) (node (node (node (node (lf 17314627602) (lf 8120639513) (lf 8389369885) (lf 3490073)) (node (lf 1286173) (lf 139101174472885) (lf 61029808365607) (lf 3490133)) (node (lf 55528894308389) (lf 6778626117) (lf 130307900350637) (lf 102264782405656)) (node (lf 12684992677) (lf 6375989319) (lf 140754468700348) (lf 1867876))) (node (node (lf 1695919) (lf 106115288604825) (lf 17114603743) (lf 3162411)) (node (lf 12684894365) (lf 69823350956063) (lf 57731273498697) (lf 3457381)) (node (lf 6912598055) (lf 57729796874309) (lf 69826438324271) (lf 126455112319016)) (node (lf 16040452267) (lf 1513254010252525640) (lf 141304359002361) (lf 16040452267))) (node (node (lf 10470228117) (lf 104466155389082) (lf 141302345490641) (lf 3424567)) (node (lf 14966595743) (lf 1144019871287689374) (lf 136904835899561) (lf 3482023)) (node (lf 101716168319113) (lf 7181295691) (lf 1144045712696787118) (lf 105565599039546)) (node (lf 3959857203) (lf 1827015) (lf 3187075) (lf 3959857203))) (node (node (lf 101715094462613) (lf 68723570810925) (lf 57731139264549) (lf 3547567)) (node (lf 106113677910169) (lf 7121298999747529801888) (lf 130857723322570) (lf 3219847)) (node (lf 15772016811) (lf 14832738507) (lf 136904768684216) (lf 139650862661696)) (node (lf 846777897163456660) (lf 190221820592154) (lf 3195149) (lf 846777897163456660)))) (node (node (node (lf 110512261243017) (lf 31339638497305) (lf 123160135041180) (lf 3277083)) (node (lf 6241361947) (lf 139100905971869) (lf 13208364209916567142438) (lf 3440987)) (node (lf 12148088997) (lf 15302459589) (lf 139104127590573) (lf 125354526933016)) (node (lf 3288719399) (lf 14966989007) (lf 210015244632126) (lf 128658296356966))) (node (node (lf 3422724115) (lf 864792845361676440) (lf 17114587343) (lf 3522861)) (node (lf 14832607389) (lf 69823216705567) (lf 57731273269289) (lf 3408231)) (node (lf 127005338443943) (lf 12101532530700077006856) (lf 13503584176538449985582) (lf 138549740404776)) (node (lf 8781505959783715651750) (lf 123709085556937) (lf 141304358969537) (lf 8781505959783715651750))) (node (node (lf 2080579607) (lf 35738222026781) (lf 9445746397716005191840) (lf 3359035)) (node (lf 12819095703) (lf 35738356260913) (lf 1049465172316979368) (lf 3473779)) (node (lf 8560118005452542083208) (lf 15705145547) (lf 2039929) (lf 128655343566906)) (node (lf 1482805) (lf 15101272265) (lf 3260675) (lf 1482805))) (node (node (lf 7969714099905612644488) (lf 95509714816837451367415836) (lf 57731139018789) (lf 3457353)) (node (lf 123705863938201) (lf 9445602263833815416992) (lf 1941613) (lf 3441021)) (node (lf 7315234859) (lf 15906513101) (lf 68726792364093) (lf 128656283091016)) (node (lf 1396149973103722518) (lf 794717) (lf 3326221) (lf 1396149973103722518)))) (node (node (node (lf 147339658756124) (lf 66524816023577) (lf 6510338127) (lf 3178789)) (node (lf 4093878293) (lf 1564735) (lf 128108608413863) (lf 3408225)) (node (lf 125905692598437) (lf 56630151028807) (lf 1135037413930401964) (lf 136349643374616)) (node (lf 4228243495) (lf 16040714443) (lf 141304358887647) (lf 1917034))) (node (node (lf 1677893651) (lf 33539064487963) (lf 53332689952801) (lf 3375413)) (node (lf 6375612447) (lf 106115691405471) (lf 66527500509225) (lf 3391851)) (node (lf 26940786663461) (lf 8560262142083443769540) (lf 131407411994799) (lf 109963242962996)) (node (lf 35737416605737) (lf 22817767492) (lf 141304224555201) (lf 35737416605737))) (node (node (lf 1253401) (lf 68723570860085) (lf 6913040483) (lf 3195197)) (node (lf 53328528793625) (lf 11806208975238511067168) (lf 61030211084363) (lf 3375481)) (node (lf 58827831877675) (lf 7315497035) (lf 206716307046456) (lf 109964048269376)) (node (lf 11363464596172608782356) (lf 14564270233) (lf 3449251) (lf 11363464596172608782356))) (node (node (lf 1269787) (lf 139101174472891) (lf 130307766132901) (lf 3342667)) (node (lf 1008911880453079196) (lf 1613893) (lf 68726792478797) (lf 3359103)) (node (lf 4094009381) (lf 8707854109071898132676) (lf 1711436585126035516) (lf 125359358771296)) (node (lf 3825639465) (lf 1024093) (lf 3260687) (lf 3825639465)))) (node (node (node (lf 13691617436) (lf 136902151184565) (lf 69825498701855) (lf 3408169)) (node (lf 10537361557) (lf 4362592303) (lf 127558852591782) (lf 3342691)) (node (lf 1368103) (lf 15503843527) (lf 69826438324327) (lf 102265856147496)) (node (lf 12819243183) (lf 8781650092566125297862) (lf 140754603065534) (lf 2031736))) (node (node (lf 3556974613) (lf 104466222637226) (lf 12986944728738600452128) (lf 3506485)) (node (lf 6375596055) (lf 140200551866543) (lf 136904835915977) (lf 3342701)) (node (lf 89464347826477860678582280) (lf 8560262142083443753096) (lf 140203773452463) (lf 128654940913716)) (node (lf 106114751766697) (lf 186923151294484) (lf 1157564759124213952) (lf 106114751766697))) (node (node (lf 10330428900450345598984) (lf 35738221977629) (lf 6913024067) (lf 3375425)) (node (lf 53330676293661) (lf 141300197744801) (lf 61030076801067) (lf 3473785)) (node (lf 12550774955) (lf 7315497029) (lf 141303956054201) (lf 128655746220096)) (node (lf 103366442524836) (lf 136904298930329) (lf 3383707) (lf 103366442524836))) (node (node (lf 10404224882845128286226) (lf 139100906021037) (lf 127558718357668) (lf 3375445)) (node (lf 11409866916) (lf 6778560579) (lf 13429720636300764741676) (lf 3506559)) (node (lf 12684992683) (lf 6376005711) (lf 141304224653501) (lf 138553498501216)) (node (lf 4362543129) (lf 6510321693) (lf 3211543) (lf 4362543129))))) (node (node (node (node (lf 1122313) (lf 35737953542185) (lf 139103322218701) (lf 3522841)) (node (lf 2214830107) (lf 139101174472877) (lf 13208364209916567371846) (lf 3539285)) (node (lf 55528894341157) (lf 11953940561512800755778) (lf 139104127639757) (lf 105563317338136)) (node (lf 15906218149) (lf 7449731143) (lf 139104060407996) (lf 136354743648356))) (node (node (lf 13825851550) (lf 136902151184553) (lf 15101321375) (lf 3195179)) (node (lf 14832378013) (lf 4228341791) (lf 57731273498665) (lf 3506533)) (node (lf 1324114368627277863) (lf 12101532530700077023300) (lf 69826438291535) (lf 128654135607336)) (node (lf 12819226791) (lf 1513262256791076940) (lf 141304359002337) (lf 12819226791))) (node (node (lf 12080873621) (lf 1548349) (lf 141302345490593) (lf 3473719)) (node (lf 10671579287) (lf 1144019871287591070) (lf 128108474212521) (lf 3359091)) (node (lf 128105521160357) (lf 7181262915) (lf 1144045712428351662) (lf 123157785346106)) (node (lf 3557187603) (lf 1826967) (lf 3195139) (lf 3557187603))) (node (node (lf 101715631349911) (lf 68723570810909) (lf 59930162520133) (lf 3342661)) (node (lf 123705863954585) (lf 9445602264933595545776) (lf 130857723322538) (lf 3375485)) (node (lf 129205167055019) (lf 15906480331) (lf 1153058409375531192) (lf 123158724870216)) (node (lf 1396149973103820838) (lf 190221686226970) (lf 3244301) (lf 1396149973103820838)))) (node (node (node (lf 11275534473) (lf 66524279119913) (lf 138553499295900) (lf 3178785)) (node (lf 2214830101) (lf 7084401006900703232156) (lf 13208364209366475784230) (lf 3490139)) (node (lf 15369314469) (lf 15302492357) (lf 1135037413930598604) (lf 126454038577176)) (node (lf 4228259887) (lf 16040730831) (lf 210015244501054) (lf 1884262))) (node (node (lf 1812127763) (lf 1116998273120665752) (lf 17114587295) (lf 3178801)) (node (lf 2214846491) (lf 8523341871) (lf 66527500738633) (lf 3424615)) (node (lf 15503581351) (lf 110514274869385) (lf 13503584176538181550126) (lf 139649252048936)) (node (lf 1450033) (lf 114912791199944) (lf 141304358772929) (lf 1450033))) (node (node (lf 1252017190694215698) (lf 68723839311931) (lf 9445746397716005126304) (lf 3391803)) (node (lf 14966841503) (lf 96716463925156082222497824) (lf 1117020815994978472) (lf 3506547)) (node (lf 8560118009301034123400) (lf 15705161931) (lf 25233924200) (lf 1523770)) (node (lf 33538661834773) (lf 16711950553) (lf 3326211) (lf 33538661834773))) (node (node (lf 7969822186296669536392) (lf 106115557187765) (lf 13134568226422340206660) (lf 3490121)) (node (lf 123708011454621) (lf 4765294659) (lf 68726792478821) (lf 3473789)) (node (lf 3288703013) (lf 14832738501) (lf 208915598770268) (lf 1638472)) (node (lf 1396149972701069334) (lf 6510321741) (lf 3162383) (lf 1396149972701069334)))) (node (node (node (lf 1417373) (lf 66524279021593) (lf 8523620447) (lf 3227941)) (node (lf 6241361941) (lf 4362592315) (lf 130857454854342) (lf 3440993)) (node (lf 125906229469349) (lf 1468216364308684866) (lf 9298226494919463764140) (lf 138548666662936)) (node (lf 7449468967) (lf 14966972615) (lf 141304358887615) (lf 136355146301546))) (node (node (lf 3556941843) (lf 11584834534455804051498) (lf 53332555735073) (lf 3391797)) (node (lf 4228112411) (lf 140200686117051) (lf 136904835916005) (lf 3457387)) (node (lf 57727649128485) (lf 7969930299079227113608) (lf 140203773485263) (lf 123157382692916)) (node (lf 1369121227842879528) (lf 22817767444) (lf 141303956119745) (lf 1369121227842879528))) (node (node (lf 18143619768341) (lf 68723570860077) (lf 7181475939) (lf 3277117)) (node (lf 53330676293663) (lf 11806208974138999439392) (lf 61030211084331) (lf 3408249)) (node (lf 1342104577880981547) (lf 5436448837) (lf 206716307046456) (lf 123158187999296)) (node (lf 11363446580124630417428) (lf 16711884953) (lf 3482023) (lf 11363446580124630417428))) (node (node (lf 3959660571) (lf 103916399665325) (lf 128108474179749) (lf 3178833)) (node (lf 1368229) (lf 4899512387) (lf 68726792478765) (lf 3383707)) (node (lf 7315365933) (lf 1695823) (lf 1711436585126035516) (lf 126458870415456)) (node (lf 3825639449) (lf 761885) (lf 3293455) (lf 3825639449)))) (node (node (node (lf 148439304618014) (lf 101716973658265) (lf 8523604047) (lf 3424553)) (node (lf 12684861595) (lf 4362592287) (lf 130857387475110) (lf 3375461)) (node (lf 3154452519) (lf 126457663258823) (lf 61030076833871) (lf 105564391079976)) (node (lf 16040468655) (lf 1712209) (lf 140754602934462) (lf 2064508))) (node (node (lf 3557007381) (lf 104466222637210) (lf 1585320401457250336) (lf 3522869)) (node (lf 10805829787) (lf 140200551866527) (lf 136904835915945) (lf 3285391)) (node (lf 89464347826477860678565896) (lf 1663051) (lf 1144045712696983758) (lf 1474612)) (node (lf 97318457409704) (lf 1827033) (lf 1157564758855778496) (lf 97318457409704))) (node (node (lf 10330428900450345582600) (lf 68723839311925) (lf 7181459523) (lf 3408193)) (node (lf 53330676293657) (lf 106115557171361) (lf 13355938164705535475754) (lf 3506553)) (node (lf 15772000427) (lf 7315628109) (lf 140754200363224) (lf 1572928)) (node (lf 103366442524820) (lf 136903761928345) (lf 3211529) (lf 103366442524820))) (node (node (lf 102815008792731) (lf 139100906021021) (lf 129757741613220) (lf 3391829)) (node (lf 1351717) (lf 5167980613) (lf 13429788191944845393964) (lf 3539327)) (node (lf 15906218155) (lf 7449747535) (lf 139104127525053) (lf 139653010145376)) (node (lf 8120705081) (lf 68725987057741) (lf 3227927) (lf 8120705081))))) (node (node (node (node (lf 40134926082057) (lf 35737953542169) (lf 139103322218653) (lf 3195163)) (node (lf 1946378261) (lf 139101174472861) (lf 13208364209916567371814) (lf 3359067)) (node (lf 1315106069726691365) (lf 125907840344261) (lf 139104127639725) (lf 109961363914776)) (node (lf 15906349229) (lf 7449862223) (lf 2089087) (lf 138553766936676))) (node (node (lf 1543675923) (lf 136902151184537) (lf 140202833862863) (lf 3244331)) (node (lf 12684861589) (lf 8523341883) (lf 66527500755017) (lf 3539301)) (node (lf 11745435815) (lf 12101532526851584983048) (lf 69826438291503) (lf 1376296)) (node (lf 16040452263) (lf 114912858317001) (lf 141304359002305) (lf 16040452263))) (node (node (lf 1237015) (lf 35738222026805) (lf 9445746397716005191888) (lf 3506487)) (node (lf 12819095707) (lf 1144019321196232862) (lf 136904835670185) (lf 3391859)) (node (lf 6789194545579406164104) (lf 12175328513094859710530) (lf 811059) (lf 125356808634426)) (node (lf 483379) (lf 1630359) (lf 3219847) (lf 483379))) (node (node (lf 101715094462601) (lf 95507501207548606221221916) (lf 59930162520101) (lf 3342663)) (node (lf 123708011454623) (lf 9445602264933595545760) (lf 129758144315562) (lf 3391869)) (node (lf 15772115115) (lf 14027432133) (lf 1153058409375531192) (lf 125357748158536)) (node (lf 1396149973103820822) (lf 190221820444698) (lf 3260685) (lf 1396149973103820822)))) (node (node (node (lf 13423018121) (lf 35737953443865) (lf 138553297830044) (lf 3211553)) (node (lf 4093911069) (lf 9298023808194401632412) (lf 131407277777095) (lf 3318163)) (node (lf 12148121765) (lf 1630279) (lf 1135037413930598572) (lf 128653061865496)) (node (lf 7449485359) (lf 13893198023) (lf 1720444884026638398) (lf 138553901154406))) (node (node (lf 1220629) (lf 1531963) (lf 1144037465621381278) (lf 3211569)) (node (lf 2214846487) (lf 8523341855) (lf 66527500738601) (lf 3457383)) (node (lf 126455515512999) (lf 128107132035271) (lf 140203773485287) (lf 102266661453876)) (node (lf 26941189365801) (lf 123159329751244) (lf 141304224751841) (lf 26941189365801))) (node (node (lf 10671562903) (lf 33539064504365) (lf 9445746397715736690848) (lf 3440955)) (node (lf 8191210140627843104918) (lf 11806208975238779568176) (lf 1925227) (lf 3539315)) (node (lf 8560118009301034107016) (lf 1679437) (lf 206716307046456) (lf 138550948364346)) (node (lf 29140480991253) (lf 15101272217) (lf 3350935) (lf 29140480991253))) (node (node (lf 7969822190145161576584) (lf 106115557187757) (lf 13134568226422340206628) (lf 3162443)) (node (lf 123708011454617) (lf 5033730115) (lf 59930565189709) (lf 3506557)) (node (lf 4094042157) (lf 15906480325) (lf 208915598770236) (lf 138551887888456)) (node (lf 1515577) (lf 8389402717) (lf 3211535) (lf 1515577)))) (node (node (node (lf 1679517) (lf 106115288703145) (lf 6510338079) (lf 3211559)) (node (lf 6241624093) (lf 35738356244527) (lf 130857454854310) (lf 3490145)) (node (lf 125906229502117) (lf 13893181639) (lf 1135037413527748780) (lf 139648178307096)) (node (lf 7449600047) (lf 16040714439) (lf 141304358756543) (lf 138554169589866))) (node (node (lf 29139004497941) (lf 11584834534455804051482) (lf 1585320401457348688) (lf 3424565)) (node (lf 6375596059) (lf 140200686117039) (lf 128108608659657) (lf 3195245)) (node (lf 89464347826477860678582308) (lf 8560262138234951729288) (lf 140203773485231) (lf 125356405981236)) (node (lf 1369129474381430828) (lf 22817570836) (lf 1157564759124410592) (lf 1369129474381430828))) (node (node (lf 10330428900450345598996) (lf 68723570860061) (lf 6778806339) (lf 3309885)) (node (lf 35736342732825) (lf 106115691389089) (lf 59930565173323) (lf 3424633)) (node (lf 1342130966160048171) (lf 7315529805) (lf 141303956185305) (lf 125357211287616)) (node (lf 11363464594523139899412) (lf 136904298930377) (lf 3514795) (lf 11363464594523139899412))) (node (node (lf 3959676955) (lf 103916399665309) (lf 129757943210180) (lf 3244369)) (node (lf 1400997) (lf 5167947843) (lf 68726792429645) (lf 3408255)) (node (lf 90673421238059478307651620) (lf 5436465227) (lf 1711436585126035516) (lf 128657893703776)) (node (lf 8120639541) (lf 6510321741) (lf 3326223) (lf 8120639541)))) (node (node (node (lf 1433759) (lf 136901614280873) (lf 8523603999) (lf 3457321)) (node (lf 14832345243) (lf 8523358271) (lf 1908841) (lf 3391845)) (node (lf 56628003282983) (lf 1646665) (lf 61030076833839) (lf 123156577386536)) (node (lf 11745452199) (lf 53331750412361) (lf 1153061708313116862) (lf 2080894))) (node (node (lf 10182836931263069331474) (lf 855787295844155546) (lf 1585320401323032608) (lf 3359031)) (node (lf 10805829783) (lf 864796144299262110) (lf 128108608430249) (lf 3309935)) (node (lf 101716168335525) (lf 5302231115) (lf 1144045712696983726) (lf 138550545711156)) (node (lf 105564995961004) (lf 1777863) (lf 1157563659344150720) (lf 105564995961004))) (node (node (lf 88520954929301) (lf 68723839311917) (lf 13060772241828668530754) (lf 3440961)) (node (lf 10625612834976808796184) (lf 141300197728417) (lf 13355929156955920744490) (lf 3539321)) (node (lf 129205167038635) (lf 14027432139) (lf 140754200363192) (lf 136352327729216)) (node (lf 101167217803412) (lf 6376103963) (lf 3227913) (lf 101167217803412))) (node (node (lf 10604478619) (lf 106115557138605) (lf 1892455) (lf 3424597)) (node (lf 29140078370853) (lf 55530505183301) (lf 139104127639781) (lf 92369177608216)) (node (lf 11879686309) (lf 6375989323) (lf 140754468831452) (lf 126459138850916)) (node (lf 3825541145) (lf 68725987057693) (lf 3408153) (lf 3825541145))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114c45e494983f2251e0e3829503c92516363854886430c8421b47e988b21fa24a1c03b076a1a0e34185490d321b32483c3010a9211b43f086ca9063040c41889068f17114c22a878a90f721ec09c45ed8dc217b2418c83103a125060e181d08d470ecc3518470927f1f9c0f2493d8b46166249dc4ed0ad924e6275856c8cff1b6433f46a18db21a82300c6d90c0124de2d58560926b023c21c493388b2146c47246498cc61922498c0dd087d20b641685888de71bcc2c6492f914a1622496c8f90b1124ae42a854e925314642714927896a125a492c54d113e0eca491c115097211ea490c2f30765247e14c858a923b1f0c33d481588aa11ba2f8c5f100391bce40a86f28d231a4421c46978d321a5a48dc2530ae11f2600187c90c19235622988d492331aa437249178ae2040c48ac6f10c7a0742489c8930ae124462b6890f91261622486c4390ae21b9c349490b83820742484c2930a32166a483c103100524161ea889892070c6425d83d1067124061e8856291ff037421c48fd80760752424c1210a92121c42486c691f71be4321c6d90c8523e637c88f78db21ab247ac6fb0bae0eca479c2130aa1234646881e50d8e1ba432046c58382176e2ed86c50a9123c6122857091df14642cc48a9895a22a440248ed843e157a475c6d50aa523a6454846e8fdb1fb423747b18a921ec42a946618532211a2ecc5d90cc1121628d84848faf15241db87d70d89239e0e381e691cb048424347b38f661a82471c1fd0aa5238628d848691bf12bc100855291bb079409982ce91b70a540f348d987f215b246bc4ed0add2356090848891a71154277830308d923460e38548919f079432d86428fb715ec11d45c58dc617122e3c5c705f61f6a2f7c5ef003923360e081e6806f00dc0e947b58412070c12381d08bc3178400946d78f6a1b5a465c03b07692326256830108d9231e149823a8f9b20ec23645c38b861f32462c6dd0bae0ed2461c6eb0ba7174c36b8550918309742b848bf8076074a45ec30108da1a8c1d94529803a14a42fa868f0d7d054e0a983e307c201d403c834506821f2a337c6e10cdd22ee1b0830c90830a1c42048b9825a126a459c8b3116f1014284857e9167217445948b581da101c22548b38afe160420388408a2b0dc400d84070a2922c61b68308915f0f441e68764915722ac3c148ad8416001c02e48ab8eda12c439348918506077231ac8910c6922a63f6854c914f049c0a548a58df221ac2a6466b8d8619aa451c4eb08ed228608d849c913f20d436a489d8306006a44dc11b092d22661108560912f15ec23c48958ada224e41586e491231ba430d488f853e1632329c6e30ca5223614485808ca30dec32845f784da076a2e7c01d0b9e17da33ec67d0dd21a4a445c5250b11222613c8584910f0a0c2c146218bb2188230ec6d90c3922164408570910720ec40248818f6618da43fc7b30cfd21f6229848890f71a7c30d4879885621de29c859890eb0c6424a469190561a42439c1a5004921c63eb86f290df206c32e443d883210f4328c37d0b1109a6328826890db086c2b0481b8dd218d234fc6e90d3d180e34c86028cb7206c2c5463f8c7e1bd432d486b8ba61b5a419c4c7106521a606682c490cf16341c3858a90cb108c2ce46078dc6181a431c2790479218612685708c3f18e409c85d58baa187a42fc5490c661bd4362485d8a16006a42dc4bd10b308942af48578ae2215636a86e78dd21b9a2e8c3ef0ba21b9c2b84853879a16d42ae4851905618ca427c21b0abd21361e8855c90971f0c31948498ba21aaa423c4150b19211613c85808c7b176431e48438c6a174436a855090830a1400d483f876e175e2eb8682907b16c42b0483b876e1a8e35186c30d0120e60ea88378d061a6431d48358dd219f2419c21f0ac520c63f08638905f162c416c6d310571bd437948298d521b4a413c3ef0ae120962c586f30bb61b4c2a84823846a192e2ed864a9043169c2bf481f896a1572336c5d70cd9207627f858090371b6437c48198632126a40bc4590a9120562ed86d30aa5204e2d683cb0846113a408c5530fd71fac31a480f85061602406c3190976126a405c1c304a60742404c1c103e604840ea84890c661aa637a86a8900f0db400d4805860211c2401c45308dd20062d483db0ac109fe140827f00351fc61b187f080ab070437986f90bb6174c319865b0c86074c168805503cd1ffe23d847906de0c223fec3970fe91fee29d839700491fe60b384e88fef04a425e849a8feb06a401247f3823603ea3f8c3650afd1fbe15e82bb00491fb634f87eb8dd21b523f4c1e5090e1f9e32286af8d861aba3dcc7b900051f9601783b48fc70af421685a08fc3175435147df86020eca3eec12103c91f6e2e280028fb3174433e83b48faf176c33d47d584fa1f023e9c4e509d2061c1b2801a8bdf17bc3e8c0130bc7171c2f147cf8b8600d43e6c5c100051f2e00180130b821b842f047c98dc217023e3c1e50f8b1b4c3e1c6f50c7d19d62f686e10ce91f06283850500351efe153858a8f7b09742b747bb86021d923dcc01d0b8a1b8c2f747b78bde00723dac56d0f67174c37547b18d8a1bd436947af83fa1d723d6c12909351eae3ae87a983fa15423d3c7a50f4e08040fe81150e391e9e0f781db0f4b07dc0fe87308f471e6c3c184a10f19) (ReplayFast.packedGroup 6 0x163414c82a90556210c3f589a70dba1a5c06f47eb841a15443f5894090870834421416b84aa15bc0b5823493bb0aac15487b68d3713e434d49af838e26ba03ac0750e79276e2c682a9055615c42b684370ca209541ab85ee8f8f12a409087c70a9d276612680dd05a101d63cf877900ea275e15383f912361b944eac82b108d26fe0fa86fe9047070c41143fd87fa26fa4e9c6730f95210e4218784904719cc0b588230c6526f626d8156915b00d41da45eb8d5e17aa328c4190ca121be01c805c8b8f1e542e384708f2b115c2e244358c76180c2eb86390cd600ec00383010fbe22b421a832a85ef17b43db85f10b9217843ca82f68c1b091c437443d87ba26f206fc60d01be10f2307c18f032a04da17bc2f7076517f60f389690bfa0132306c60d0c1e17b43ca86518ca210da4e8c98d02ad273e1e889a4931f263c2c649bd898215724c7c2990eb90fb611383ec931b11742f9486f807625cc43781d29283070c12888dd807a074a462c0070655212e3e0858080eb01d439e4839918a15423e4c2a90a46162a2f1c3f1131901d63bc879f0e4e01d420a85e28f2b0fec1fb87d08f0b0834339c1c31379178e4d5872680eb01d43ce43ed87aa158203ac07506a3105436c42ff90961b22178c3eb0386082c01d88cb0cf61a14331863d07c608c40e9424f807620e4465417788e20bfc2f140758df61a5c37b86870df219fc0e183ed07d610542f988cb07c60f8403a807900ee0cf41a8878502ee1e5427f85810afe139c055840b06da06be07b847c82ef0bc437b86870dfa054c1a0834309ae17142e185e10f6e093c07f81af02ed0d46178885108aa1714001860f0ce6037c21d835106ee0d1a1f6c41507d9189e1fb89be87db1be433f898f0f920fb41f588cb0c4e0f5438846278aba158431382270e1612d44d8870c8c4f26c44e643ed8dfa176437b86870c9a1be431b81c30532091c1028237128208d4167807500f203fc0d881570c52189c2f483ed07c217cc17885c88f93237437c867f0dee070c4e286fb0d2e1a1c1f583e3119610e403a807900ee1f2406f49cd8eae12d43ac48dd8dfa176437c86430c6e070c46e498f8df219fc4c781ef041615841ea83d10e0e0fac3ef498f8206263c37b45e38c6e18744a08251049e178a379c29904221bca4e5c4fd00261aea4e4c2cf128204cc4c04995932a153a4e3c4150f3d271622e86889387047c3dc482d905a153a4e0c4a90e4d26fe1d08436826b1ed409a82ce937b093c4ddc0ff03a126e620a8778936f0a9c4c049b58156102a4d9c03b07d60ed24d8c6d9054e07cc09088fb130126be15381e6935b12d424a49ab841a26a62a88995932a1b4a46ec299040a091c46e8940934f08342a845e3827204f40c585e3036d269625d855c9347070434449a1860a000c332499f838e1a224cec1c30d11266e4c3807a933302bc016808500f5265e2bf8583050e1f024cac82b0db117f62fe85f093271b644c8c6890ded263e0e1883510361a240ea894108ae00f401a824f0b8617841fb898d86060eca4c5c6d51313114c344485185321b24428858c930f181c3db443d887210f41fb85ee930b261410882090e31261638e820d0e61260e10081f70e311b2612386c89303071c0f2497f885625d62168024928b0e2c1ca833891c3059c4a848d58406080437f48b38346069c07d4831825a127237ac45911c11ba63cc84ed0f111b8e22a846c8dc31e4c27687828db30a9c2c646d18f121cb446a87908d9f07e40fd86fe8d9b040c40546cb8976158a364c1c3040a040c0e846bd8982158a35bc1c7052a07e409081e50c7e0b3a34dc10110051a6625288308d1f16cc45946138b52184a32cc19912e9004e32c801280071964001401d8d1e00722f3c6bd0bcd173635e85cc8b971af42e545c98da2172230ac6d10c2917f636885fc8bbf1b442ef468d8dc61ada338c6e30ce1189637186248c471b8431145f38db217ca344c6e912891a1e37486888c9b1ba432646638dea1a1a0bbc66302ed181633186048c571a6434645498d9e15222fac6cd0a9117ce36485488bd71b2c2a4445f8d36117a0bbc62b02ed00762fa801c8bcf17cc00e40138bd6004a2f2c5e5002517362f380128007173400145cb8b96000a2e4c5c9000525f622a890680ab07d402a48bd894622f2414c453105121662618858916b16cc45a497b898224024b0c5b112c125e610d85f692af085c4ab49778986158a309c3cd0ac11706229845b0006041c2e086e10c2525d60bc81be92e7037410382d092e300641484817801601ba363c31b09391b0e37486c7102d1ad636186b492df0ab42c5496d801601c24b5c1d10c6f1b6431b46b38dd21aca064c0c9047917b62f6801c92d3065c0ca81e492cf0abc4b2c41b0b1917a6009868f0bd117162e280028bc7004c2f1862e92c7059411d496184e616024afc0f90475159626383d10ac9257628d85888ceb0e8c33a801c925f1054497495b82ce08ea4acc4c70ac5255e08a85f692ab130c2af4953860e11da4a8c243047602743e9450f89d61392286c50d0032143a49ac1c7054e08da288c017002a1442161c7f100350b06161801f05811ab6375869507fe24d42b8465b8cb61ab24a7c405080e006a0a1c14502860cea4a6c01700320a32414c4a10a9e20a4244494b83be076c0538042917b)) (q (ReplayFast.packedGroup 6 0x15a51ec5b10abd02ce05880b30b1928ee373865c9473039c22443a383921a221bcc37907490dee21f837b074528de01387ca946b0bd43e54a3386020eda518c27903c128be1f98570945b0fcc1da406b808e01aa4ddc259137528ae12c81d1145305b41674a2783520b12099c6370c8617640e881e50266289612e82ce91bb03fc3e540d184b62372035c0d100d5288e25e856294430bec2e44a1f88b217d250cc25d00760fe450c4a1d8ac21574261822a943709740e081f1007628660e98637142f1bac4604435807610d20c5c1030315285629085ec855f0abc0f380bb0b19284e014807a88d717d42a486890bae18f436a83b703aa11ac2a94a11882a16341f1829300e608f232ac5cd0caa099a507c03b10b928362ed86d2941711644244a09833a06f2503c4110b410aae1558964940b0b4c04782ce940716cc2c14a01820a09640e842ad855a25a42c549ff853e07924fec6e708ca15b23f6c4af0fd9119641a868908ca0eca408c81103a11fb6106810308aa1fb42a749fb879a27e62da886c93ef115c2e14435820610d40ea418b8602062c0ea49f587aa27ce11485608cfb19f421c49f186060bec3e549ef8bb61b924f6c0c301e52056082881493a7140c280801a93a30a24145801a900f16042bf82890516201a44ec5810afe11e4055889c93930a544e481e69363060c4d849c98d1219024d8c09d052126ae3b182950ea1269e08a8478932b097410281030d4218dc237898d8a8e074245fc5030a02076c0ef80a7003522d613184f90add217612983f310a3074c41b83b4904708642fb47cf885614e42d047c98b560fb23c2c5ad10c91b3606280508327079c0c981e8806300c40e281d28d6f12bc2a74673883a222a306c41d0b11136628c849f105905ae393808d811a05ac15381f304a6070c26c86eb0dca18dc325882b03a619cc11a82370b16219c01a80b7032217c400e85c90c52274226cc2530386246c2b784010806208c2f487d10d72136427d86cd0c66192c4158235046e162c43380b703221eda26cc1c309b218dc4c681d3006a274a26cc64f0df218320b5c25303860a9c2c686f90dee1b9c326891b0ade05ac11a823703e6022c1ae85e90d7218dc0e186cd09f61364344460d846a13542c541778dca198c1f0408d811a1c9a09ec207117d0236046807502ee04f43ce83cd0eba081412382990386107420f86b70c66206c325882b0cba08d42c582cf032206cc2ed87b709b6183235bc5af040a091c0e186c903a61e0c40f878d006a1adc09081b113021edc32085c50de7116c34443ff830e0a3209ec79d079a16d40ab879303e604f43c1810308aa16d40e18561044e1c4442f81c311f905de0bb83fe8bbb101c2c145c7889611441c583ac87ff21443ae4177811a05dc03a418b906e0eda0bbc5b505921e740c5876d02ae1e4c42983ed093e1c4410580070db21be44d886a10f1a12d43c1810308aa05da0c5c5b507ae26944d8878c811b02343934157932e101c0c54135884a1084012408d811a055c04683ff026a01d2142c50910b904d63cd879d0eda0834259854f0daa1a7c41a881b026a0a143c1820d020612cc3ef880507e2115c3e74285841a1db4259854f0daa206c3c286d3105620d44e48793083a107c09e83cf0e2200dc3e489ec827b10444f741358f3608343b684b31329023603a813d011a1e6c4d3875d05321bcc2c686f90dfa18dc09a413d80ea04f44d5418b932e212c142894e827b10443cd879d041a0f2c45a813d0daa153c257868f0f0504f610682c9063e070c34f881b0f0a27c43c18103095e07542a7803b006a1b6c2e385d50bba18bc004813d0272062c0db49f1879627be45a868e9283004c33c47cf838619cc4a081d50f9e17824e4c81d050e1a3a4d5c9ab0f35055e0ab89c893db1edc3e882fd07e20eca0abc9a703861e6c3ae876d0532091c259854f0daa1b4c40d864d105619cc0e98237046a219c2c580b70052064400e87b70b8a18a44e2815693931e6c3ae876d09661bca1ffc07513da0ffc04649a7841a08143af408d838610c43cd875d041a0a6412389c9134e153c36a86d30dbe206c326882b0bb2074c11b823510ce162c168808d016e064407049a78f361d7414c89a693931e6c106875d048e070c4f7854f0daa206c4e449ef8f36269e4d3879b041a1b5436f881b026b176409a49ed93da163437c86fd0c6e21ac2ec879d0b661e6c106854f041a04d63cd81350eb927b614c875d07ff16cc3ce425787fe095c2b849eb841e0374169407580ea1cf2308c7d101aa06c43db407580ea1e7a070c61101c101d603a877893d318dc0e949d787ba1af203ac9d700e9279e23c847d09820c22440c8811235272610588be855322040e94153896a158a06fc207055101d639380df00ea054c3ce4851840a0a64123858d0df21bf431b86430bb22722330c3d50ac5054e2d881c30eba198420a83eb0532091c37b88510c9a1a1c3c1823502a60f840a88793067a13fc27346cb87ba1b2a4f2c4530be51986330875c93c70a642c649e188fa277e07b84e6826b091c09a40df81be1e6c39386f910d6269a308c5e70c21210e3e0858481bf037c3bc42f1896e21d206fc4150e4e037c178858c8fd713fc2c2462586ba1f42306c62502ad094627f847c806f070c12880368553070c30640df8f36) (q (ReplayFast.packedGroup 6 0x1532022c06d00de02840224b2788b2121a592c74d0eba1cf43bc80df0e211aa6354871e9647008c01082c48f031e0428d877e8aab26142aa4b2187f20eca58fc21f03b502e60e080b8925b1e7c3c6892d0f251e2e3c5878108b21dfa3f6c7930e4e1e0c3cd87ed0e792c76452858c96370fe43bc4b19843a010a1abc35715d9031606580c504851a3e0818205027117762d985dd0d1d2c5e06984390176016a58ac01b04fe1bf2038c00b07b201c2589c52f0b412c4625c89d9821a1ffa410c4b9092d0a1e4108583050e0a120dcc1b9028d217601d874310ba1d82437c25d05a11fd61cc80cd0fe9174606b886e86f314cc2988024865709344ec85d10cb905fe19383790655052e0a6814b02fe06fa587c5350b410eb605180ab075a1122586c17f0379215642a8860961714e429d802496130c5c1e44a4b86e216c452582e9014a006c52ac17d0475292e1b881810036292c0cc81bc944b089417282e70376029400d4a158a46285237ec04103b918961f983e489070fac41c4171853e120c22d86fc8123097432f86eb0df2289416887bd118205c452a80910c492c1e2d28864946f080c0fe87048dfb09740f881c10b161be437b86fd0c6e190c37385d903ce23043de8a2b03a602541ae8a36960b043423d492d8a3624b437a4b038216076a580c16300492bfe2cc859b019a109c15b802495fb14ec2cd4afb8482031c03f4af984762bde12082bd00fd09c6138826f00352bd613e827b00352bce2c1857f15e309f41424341868217ba537c58b10ce14a2514c17514dd05ce0b98a288e471c8c39084a90efd1c8e25084af0e452bbe3c384af0e552bb60ba8654948b090411d80c714892bae22984a108d92ba608581de813b027403f4031840e00c2573c115134e11ec1b78a5e95cb1e7c14f875c8d5304843ba46a78896113c1b483ac865f108c432859903520afc56780c107920cbc227469d884621942cc82bd0ffa188602883c88c1f010410c81dc89130fe449d42cb85261682134c7c109c905be15d823b03461682064c0cd019102e60f98121094a114c08184710d3a1a9c35487c30c4218f446b848903ca07a4307813703a207541c280b902de0b2c04985ed04d126364c6857e95c70484255848895c30e3c1a44819897a125a25fc4bf10312b7e29d85a0889b112c22683cb07590f9e25083eb07cd0c96256830106492b7625b84969317262c2a64a1381de113a05bc3e507c202dc5094adb88aa1ec20f6c2a7038e07b256cc3ad088d2b5e1538ad58d121bdc2c848939126278a569c82b0cc616342c483e1032e0e042944ad1838e1cba46dc1f111b527be4f7856c959f032c15f4acd8e621c043978a9783f62a5a565c4a30ed92b262528726958f037433e88ca80af00ec1038056958b10ac561c5350b312b0629b859a957f06a42a0430d866e0ce41b3830c94a7002c0a748a1834e009240ac1c711410236098808c886b082c21a416b8b0e05aa29fc4b5157d14f62788814881b14f4011853e8813102400b840c8963151c529408d8b0e023221ac4b1086921760e1885c82d7072c0b54a0f8386283a55fc2f10ffd28661038a18937708144dd448588b2121234dc4a50d352af6297849c95770e3c18e4ab990ae155255bc6050d092ad6442890a956709cc2c14ab1844a25ea557c21b12f52ab624f8476929704444a54aab84ba242e0f8890a955310541f78436954f0efc2ae4aa581ea126a30fc0070c3e23f2551c03b03ea074a550c2210cc12a7e0fa88fc88331064445491584ba245254ec115042e076a54dc29f149d2a660b384e491cf0a544734a97852a2762503ca0708712a5616882d5031a06d2549c2b50b35221e2d38886952307040f44a8f84be15ba546c0fd11d12a2e1f680509513244c2c548d788a6121a276c4ed08aa235c237824501fa076a35bc2110d6d2a1e14f8453094a048432d8486950b10544474a83880615c2540c40105fa0eca53fc1fd03d527f64fe830494fb04440f04a7b8df21bdc33f86e71147228c1d94a7990fe28b253bc0fd027129d6126856e94e7010c0f04a7181a610e2537c171059d24ae495856c94db0fcc2b64a3b94760b42348c0dd0d2129ae3f086ed0ad91a660f9869894d300bc41c48a385e6228c2b64a6784f208ea3a5c75112661d2a532c16709cd297e0ef81db014e297a531c1db04eb09d413b801a94c3077c0ed847908f6029c1b78a5f830e006a52ec165047606a4272499b843e0884006467586e202ac00d4651813201fa1f3c4150a9a1b5436986dd125e2494343882b0d2e0c0c18083e30b1a194421b80b5032e19d2045c3e707c202d4045899a931b1f04145858287fb1a8431b898d08e104ae0958496811f0ff421b8439073e023c2f74a5b8572167252cc5a714af14ec15b859a94ab162c43380b3031e1eda529c3a30b91294600986bb09f5228615387bf03ca14644504a4f838207c40f24a4d81b60fec21c4a4b8156027c11f4a4986c20d22523c6f903fa174a522c09f00fd20460fb81c1102126962d2857e8aef09742bb460f823e183c24341578b66055a44fc3d71349220644f83b6831700ec0c5480b9102202a41dc52f0b3506ce062807e831712c4180883b0315041612c810503b104060d98101026d290e20f858c948316dc173418b8206062c2a38804947f146c2c5405781ba) (ReplayFast.packedGroup 6 0x301a60ec22912ed306e15a859c92b30f444ac457d8b6215f45594a8395061e3a5f8c74f17e21d825dbcbb7048110d63a987050e3a1d5c39881c10869306638a873f0f0e1cac0c5876e9077070441d4c178382286219bc339066e0d9c1d74c158df2304e3218bd0977305cc4e548f991f212125c3c7590e621c745dc875a96ff07c40fc8718919b07c4466458f8b1e2dfc2c7895d170d3046255878c981f048430f4c0d94961e4a605c1830231244e1e88291898e15720cec913172105360ce814c830f061c1484c0997e61de2603c2a90ae1301607b823a8947114c251874497572eac37c4b1f822a2c7a601c29302a2299a600c67f0be628861d981c91441163e5a6858e8a27005c00a851297ff04445dd4bfd84420fea5fdc4c3043e2b9a1fdc27514c6077408b8041003505c60e081f102e22b8206cc3fb01b210e25efc3dd098e2f7a5fcc30f06652f8e2c68589052614644704ae183820a7c0f88be295830bac0cd82e694a70f5c35e4993838e264a4f4c64103d123c606e80db007d159610f85648fcb20d437388f10fc922de11284c70acd05c60b889fe8c2b0adc56041bb871a1662089c1bb0226294a0ebc3d901ca112a083c5e10bca170c30a803503a6075c1028106908300f41fd83b4907709744f4457d8afa2582307c2810c1d0686297883b10f216642168025034213a4595836510e62b8424e45dd8b66177445b8840865f0f2c1974ba58b0e2e4230fc20b0c3d292e1028ba485cb0ac4172457d8afa292a08fc4a5023d236e0e088da94b710a452d4bed8b5a2bfa5ccc22f173119461648bec817b02f43284675830e19d2529c22314a52fde27f847881ab035421c4be989fe11dc5f4847897eb08a43304bf38f061cf4388876d086a1c9a3f3c7e7126512ae3b684ab0e4d2fc64a4872a94c304445304bef8df2190c5e74bed97ce07ec3804beb82221ffa5f4c36113bd275e11089d68317082c0c54be783e207d43824be58b56157a5f1c5f3012127a6103803b13d202425f0c09b00852f7e11485628fcb1f940ee4bdd88a60c045eb42ff8e4e1d343c687830e7a1d7417f8bce97b706142c04bd995ca2c925ebc68307652f562d7877896a70c043b6488380422d4a28bc3710a2d1ece10d89368ed70c043b84745860207740ed802f01fa220a244c4890e871ecc371451b8ed6146c3b840df852a037a02bc7450e5e1d0c02b870297a71b4c3e18bd18e9a1e345e7c75d12921c9a146c2850b0a11f40c1828c86bb0d641ae4bcd8eba091c39e4bcb8042007c2a04a5b8b5a296a5e4c4eb11b21de248cc91911ad2f1e22985da978b0304065806e9787114c3c14bc1856e2ebe15c802494eb1d3453a875c96831bac5a04b5f8046008415f4ae392921f9c5714a8396be2eba34cc0c1057d094e0e382530d311c865418720977f1f542c147f382a21fca0dcc12703712ef610187109777059c07d40a18142028c0ee4bb98382114c2f58932976f068411e4bb58386176a5d9c64103c90df61c2837d06492ec60e783b68a7b14f43d988b4975f1d244308758975707042f944f98d3613e45d54bad89ee22fc5d5c7b311b12a3e34d87b309f22a3a08fc11f0a4e235a1aec35d08d92a0e4a4875684cb09945414a55861e011c1e448bf860613dc23646b78df221ac35b44ed8d3e1b9c27646f58f1a1bd43c942138422084c37f467988e622fa0f1c04103c50e9610087268653173c33c832706520d541d2426f84de29525d4c76f07f21d925d3c0f709c92e96090893303821f9c4ff4895912a162a5d1c54f0da620ac5bd4ba1888e0b7c2244b1584322c525cfc5ed0c5a06da5cec18305212e6e01080bf817e1a9a5ccc2a713552e5e460873c925b1c9c3c681211259202e393879d0f061d3439e87110206082c40542e985d215641714b8f83462e3a5cac3990a850b9611d819905c92e4e4158b9195ca16325c7c19f09392e364478756971707f4100871c97132d342c44b87853e1d6a5c2c395073212725c1c15b01f52e0612e875c96ff0a7c3ac4b7d82ce090a599cb33024e00925bdcae50b152cce599802496b7138c5ad854496f3239438c4b1b96361e725afcb5f0f1d2dde0f081db0442010a449c89310c125260908948968b15c45a2872f11821d0a5bac74d10c21d725b9c7bf169e162a5b8c1f70e792dbe3df874c96db0a643a6481190221cf25b5c53700492da63a68b67852a1d7204ac881012a24925b2ca0d0a992d8e3c5899e96c320c40124b5f87f21dd25aec21703bd2d6e27181a309cd2d6636c874c96af049c07d4b55821203ea5a9c01f0a891e963d2873c96a30a9c3a64b4f853e1d0a568c1c115a12b365668734969b1e3428d8792969723043ae4b49863a0f2242bc8570a991f1e10087c68ec71df43a08763158e1c5a5a3c45903861a0a16cc0a901560782163c021058d0b5e16b82d9089d246e39e891b0e99284e2d68a12968b094c1268730858f008c1634b438b620fb25a0c56d0f3928fe13a81e091f323e451f44d589aa08d259fcb3b0f3d1d2e3a4874b0e350d861b08308811b1d3c3d0872b011a1cfa59ec1c3048e08da4c8c459132228fa59dc73d02d61d323d2c7a503e21d7a59cc6e10add2cde00b8019051d2cd60d28b3382c203ea598c6e10f392cbe3c68a3f0f252cb606583c8965706a40d084e4965301d43a648819102)))) (q (q (ReplayFast.packedGroup 6 0x10543b94cb7897a2fd265ac2b30475050624a8141093932ce22a879299632ef42a84b038506085c5814caf96de1e7a427c5b1109d3186630854c995b15b43d04cab844e0f542b3476b88a611841f5876b17ad20a60908828995316b452b417982f206f2653c11b119d0d1620a8967011f065c047408b839217241a2808a839b073422349e9808e27a2147c041051d32962628c4a832f16240cb858c9947296c2d48615158700942138ac298e709ec583842318e617745af86998d321a9a13dc27b050a101c13e8582978f16a42ae48af89fe15fc23b889d86da2272148c29102ae16bc64f824503822a8c31d85d70c6600ec0e5843114662f1c4578c4099430f346204bc780a628cc4578561045612f45e38768852316bc1eb81570522014c0e5822b0ac1327e2c18407109531be5af859b0732167257dc21b107929161808706901b31bc4068a451112168c2d88c9d04f22bec0f08b7717c21444612c16704812bee13c80f714ce09045cc8afb018e005c28882c509d2008c1a4480d993e291444484ff04f213ac63785a3193a2f84120823d02a20a4c4a5811101f215643ff880d0f3e2d342c58c250ded2f563c88775169a0fac5ea4c9f822228c2522c279148931be13c8583148b291407b8c6e993b09e411081dd03b6010407b8afa993701fc5db82c504792bee13c8afa9933168c3cf4afb95f6299a64bc945066d325607b81da992709e42c08583050a044416c4c918b56323e30a8ac5004a0ae4216859c9117108c639448b86aa0eca194c00706510e0e44585250706122a646c5a5134a31dc2c049e189fe2782645c181037d141e283827a991305e40a44b5d87d6093a506c11516b923d62a984591419141e3ea850684d3294c26082690ab90ce647a8a8484d31564221833882bf00540af8268990b16ec2b04ba987960c641e449fd86320c324afc3f90f4121fe64283b28e671d4c39984310e0e1dc42d1876f175226cc43f88c08ee31dc439987530e0e22de1f586bb882a2b1a26bc5111905117658682e286ff111c22781cd814a03c201fc5b507ae22da000c6e7106a28bc2b683b302ea024c1ad85e10b9a004c2fc86650d76135c000803f039a0dfc22e86888003000401589fc89af20d41d9835b0d0e0c0417a84fb06fe00fc01580290d12135c312437f906a22b42e14277800200a431283e306fe0d1a125c0f9058a257c121827700fd092612582488f771eec1d94b99848208ec0638a26969f0a4c11d89ab93562e645a746e98dd21e82643ca2d076e32163b783010f0d07b65b986f90c8607ac0f68b4e956f29ec2c5405d956e01725eac58b0df219fc1dd4b098752111a3dcc08915d9141e2c18507129d0c4e18883130f7127de07a81da8e6f1cdc3b983eb158d27ae2108b0892db16bc13dc5810afe09ec4a7495387d20fac5ea857e88bb27dc22e84fa91d312f42af481780360a144a941b987a606e21cac45311d106e60dc82230016205c071896d072a06e458443958372002c111806d005e32144a283950716127c263833505e627aa642c1b9102e038c005822312d9320e1b8840a914f0fcc3ce41b9809e0f4c111800b114e06e2574c6e7074f28bc3ce41b9821606e40128317066a0e9c13f81da914f088c453805f15d125b6012810b0371229e45382f3098e127c1e9822312da00bc4f5c8810f35229e02783d30446002c0858a61114e009418b830c852f0f4c4b641b183620a5c4f54c81896e11da63fc38d0732113a63ec02b01261f2a63dc2830b62160263cc5af0b0215fc63bc40513a104ce12e829f1182024409986f091c7190c048482f8a6a14bc18e44df93a6313a058c29f105e238a057c0b1015e079a0aac15509bd1dae3b587888e2707ec3894bb3822e11e24d3c4b9134d03863618bb2810b02b404280e098eb13cc27a85e4842b1c7410a87049137226c0f24c7390ca06a42cc4c71838e1d32476c4bd11d931be16c8b7698db045410e81da98d714e40124c698f061db422a8301095a22a444080fd18cf00bc5184c6586022202629c79b18a61e0a631c79b18c31e0c256876c8f771eec3b94c5f8b7e167262ec3e90769092612487d098b712d4616412b897a04aa62cc76d11921e0a1ffc58307fe15fa62bc4a70f193156005814898a712bc3934b05898a2c12628c1f704061c0240bc223102d313e088847c86b305e4171435586b20d5421b47978f2e11543c34c4d856e14dc2cf4bd397a61532253c4a70ed9312e10e8ae6902303f440843ff8a220ffa624ca370aa10aa639a81c104ba0aa2564cac90f19311e10286fe988b070c3a64c438e7a15de12e8c0680d700bc03542a9855215da0a6c0251142053231fc74d17a218fc54b4acd92362b4437586f10c6e1764566825d03a104ae299812a988316bc2ae498193021d32079c2210d95028605080f2987f0e541cc8494833f067c0d18496987b1e0c388872703161db24b8c01712e130ee11386ca96a72d4c1d94c3982b6090261bc1a90a8530d62d8885a986716c45594c3183821cda617c49b092a069c2a14435886a1d52616c49b11421252611c497072e126a578cc2315e211da615c30715e930a611088008a37146c3b44c2795461c42612c6b30f1a1e4c26ec45909b9061e28981869847301423d4bc397861e32551c1c1154530862f98c1f83821cf2603c1c103e2) (ReplayFast.packedGroup 6 0x1c94387873b041626cc1cdc91d0fb90b0634485db0d5619ec4728b7913661bfa146c5ab14b61e141e6842317da2a2c3fe41a9835214242858285058204fc25a828d093e03243bc878d0af60b6620a892c858316bc4a785830146171a0d4c28d035216bc4bc8581080a1fc44a7428d929604442ac82d8835312d424f80c9051a15fc2b088b103de11f407e81a912c22b443ba87090eca1cd438f86a90c3d0a362d881a98ef21c443ae879f0e7a254c35d413f89fe2fa425a813f0a0a168c2d882c106c2094407b888f09ca0d242a2801706c6007c0d4807f16fa0a32160c4ff13c2299418488b1129a1faa09fcbe909be15644a540c999aa032409f878c8193032426180f517ed04fe0648cc309860e6c2c387411226256409f840d0582069407c8897058910360648959027e244c26180f9081a1f6c23c4741898627621cdcbfb073603242618bf5066215ec2d1855f027e1ffa2bdc7170f321d041f58b548193130c65080c90ef110365fd8cc309862fd4650810d081a1ffa064c4c317ea33545fd80c90af62fa439e87778e2232fc4d946518ca22f9c39847758e222d7439e457b97f6330c2618bf51942103648985a317b10e6e2618ca10ef10d2e20a895c8663326448940c9901a335466184c317ea328408680fb17062fdc23d87ff08f2054432c816112260f4440b830709d615ec0a485a30f3e0d2c1968331081a2d340648025073610445c486f90dee19fc359873909ba1ddc38789b30e751ce6386877513661ce2064c07d01922cb411e44bf825212fa66bc5a3191133563fb831916211cbe38189b30e5d0d061a1834099a7070c2fa4cd18e161bfc38286c90e0126d62c0894d1369333e14a88d086730fac19c4ccd87d62f5a665c59b019a1662664c09f0479227644e857e998f0f444e784bb063216ec2c9856307922c2c027822a952716ac5494c9f8b52108c2cc848f07912b663538017014a2b6263cca5710f22ebe5d7897488a32ebc2ce423f8dce1a1c2b883e3048a01cc11f426f86e219d4137421d81de0f6422841e3843a078a512c583190616023c4c28b0f11265e2d88283132e28944254c73931a327c33a8c78938f168c65083cd098231ca282c505138d325e1e68bc69207158c2af83cd0b750cde64b833707920084028480787a21304481831905e20e3419b42d985b20a2c142880708f92ece2d78c79160e278e14582848d231d7434889e2936b15fc4da858085b316042c1828508e60b62144cbb305120a2c14289a4800b001419a4bb38b4a2c1a4d2c94f1349137e27f898d103a201c05584de960f16042c1850b129d10a62858bb2884f109c2144699913e2c1c1e684231116322443c8698998b2fac1e882f1063214e419b47fd8ffa0f22661c5b110b1330611086fc98ef0b9c175819b03792896054821b03b9271e27f881d0afe02ac00d87f18306279a282c5050afe1fc41b689e08923130440b44298852009212dca49072613920ecc0f5092211e2082c10503aa07640e2825b13e125e62d7857e82ef05dc2b6412588a604924aac3f315110be62e282f90fa123460e388d0911f13941c984e68d8f14c4363438f871e008c0b2823b03520d9627284e906ca0d221c7c38f111e076a43fc0f710fd0e3e4aa8167018f08ec12082c5018e1b34012842b0a6a2b142ad83c9071e13a24aac97904da086c447c0f703ba21fe5f082408f732eac4474771843e25623b5c5af07ae1572251c98d18ee327a0a0c301076619fc375893b043e28bc3c9824503b6128c3c68a230a5e0efc0a0467d8cfa08944ac876b12ae1cf23b5c76318660b24117876d0c4f10543b586270f3a216c33f86eb0d5a15b45768a2e8ed71a54349867f0dce1a1c43f8a810ada28bc3dc83e28cfb1d7420a85870e7a203410f85bb12b227d44aa871110b6037433e47638812203439e877908121d8c2d1876b07d2271c3cf84150ee1271e20487630b461dac1f4822917be0f544bb89c70f3e2e4437c88e98cfe216e3b687df0f051dc63ae8ac70e210b16120823b018e0b1239bc69115090eee39b83bb0ee11cde38587370ead0eee39e83010e221d7401d80dd0cfa0eea3b1c9f50ec6102440683e912261c4439e88cb0d0a175c31e8aa3048a1604275876d0f1a289445e881d0f051e2628885808ec7102447482290f121dac40683e919121d8c572858d0df219fc42d4c8990f21fbc4bac8790b3a2bf44ba47898822102440683e90f1216642ce81a9057a009429c8535191132fe2eb8a24991327d442d85d7144a1cf250fc70d143e1c3a3adc7590eb62d5622c8cc0944b1e343c98a1f8382287a42dc73d11961c423c4c9b90f3d1dae3bc8409101a16c442d896106e209cc51282b5044a1e343c484150e8225640e0876b12aa1dca3c4cc8907d2102440685b110b625841b88273144a0a4c15a82250f1a32fc37c8b550e8207044ac876b12aa1e225aacb5508a61cf4660c1c1128532fe33f8cbd93661cf2644c711168610225aac5910f0620745a64911882a2442137c23d04de027c00d4a9f83822a7a0d9c01712e206cc11e4a7994f229b251aca2d07662a0401c8033146905361f7817711b1052e0a5801f029904260848c8916a928e62128a38997704b44598496987f30fc6164cb989722b9a1a8c02f114e0ed433d867f10561bac656856d0e9e0d443bd47738f12)) (q (ReplayFast.packedGroup 6 0x1c9c105800700b201d40cb8987133102f620a83eb044a1d0405e867b1056198c1f0833d024e1e0c08c876c824f1fdc1df8a22823310541f5878d117a16245c484eb1251039e073873c82130fac20a83ba81cf015c073879f01db1d7445b871081cf01543bc40df87e615da063c1c1049d02f646583b3148a1c2a02ac055079a16d42b0822510a602f42ee84cb018a031c21081cc818f031c012812d01f62e3c0ac83c3129e1a9c16e8a02818b04646058bda817b0f3402a85b5018e158411281ef10a602f425a80df0842031206fc1cd018b009404680c51831031e01080e7084a1a9a05ec4cb03de127c02880c707920c741c482d7089e111c16e80ed017a22c4207823d06e2037c23e40c78842009404680c681bf03f4568878d018a1c5439f876f181e1caa063c79d018b1c4439e809d941e1d32046c1610562090c04e823a80ab0f3402a83c3084a02346508c3f0ac608ac4ec80c6811b01542108425004a0f3404684bd0986049c06385af0ac2051407d8b33160205644a783fe811b01542108425079a015c06284cb03520232062c0550842109401283c308fe316c5b085330315023602b802508220234062834d0fea2df404e895a818b02340b0808d0f3e1e742c786f70dce1a1c1d38245048201cc1f983e280ab0f3402b80550212037c11585610b5e132c04680c507922aec18e83890042008c1cb8b23025e1fe409580fb05820b12095c0f7025608f405e807f19921122095c9710255031602886cd0196031411e8b7d036603dc095c18713cd037e0848055079a130c06385af01be0f245cd8050818f015c3cf8651018d042602b8055079a32842b181ef045627643cf80c78e7a1c44084875d053e031c597858b02ce14641b28b2312a10426388873d0076053c3ce8b8107e6301a063c03b0df219fc6434055879a015c0e684091942158c0f7822b025220643cf8519018e30dc2a1819f19760eb411d8054818f0f342048563045604a440c851900ae1e7c007810903de32840e6812b037e052407b83ad018e01565a7814f0a1a1c5439f874f0f7e091c02a43ad92e20eb45ce450d87e62d143728435905632ba204c3cd039a11fc25a84bd045615842d78435091e062c1b281670811062e1e6822b0ac216bc0c54435897a015c25a81cd08fe0f2402886cd003e032c21a849d01f20d940c544358a862df4204c79d07e6202a0e6c0210c29062e59887270e7a1e7424f81cd0e0a1d4c0c589cc839b097459c86eb132a1e0a078c0f118fe0e340e640c181e2030435341a38ba20fd43ec85fe811b02340d183f3168a1bac33f88cb0e7910162028705188e1c02202c4050416081c38e44058e62083c38c42c19362090a0d1c7010e2e05ac38140f18d4e2b6407840df863a0e24010837e80af068c16080570812037c1e6888b08461a745678b5f16910ef662287110e9a2f344d988370279037e0d182c101be1e3402b84090e7a0ef406484050fde1d8c562857f09d61e2c3b6878303822b2c48344058f1a2b444da84eb0eda1e0c5658453120d0ef60d180df0e7a0b043c6805708120a4c11585610abe0ef42658599027e14643bc81c108090ec6206877881bf068c160805708121e3445382930762037c3758ac50f3a1fbc5a244098b46165445384090dd61e745a280df02ce24e427244098f1a168c14983b18ca21cf432186370cfe229c0a581c1119a1f741d8825d1216074c46080270be61bc42e085d902e50ec646587148297232c38240578582068c02b842b0b3a2c3c2d1840881bf229c375873d0f3a23043ad870480af0b040d1831d076216742d085a30b52229c0a583c9008e01443668bcb16fa037c5a286eb0c02190c39e865100ae236c0a740df8ec21c5439f877b01be1d3a0a7c70510ba1cc20a5c5a90b46003c2ad85570a1a150421a814b01ea03e40a78c8b037e139c00c8348886b229c097857b0e0a1cc438e8435041607043ff80fd049d15ee453879d0e7a15ec07e80fb0ffe059c2e3457b84ba2ad2286c5a30a6e10263ce88a70e7a1c4401d8c430eb50ec60d183bd085a00941d8859b0aba1584459814504550ec621181a3058210b420885a30b26229c1a6879d0e7a0ec43aa8a1b0e110ec63888ac70eb50d365808364861714d45b542c1858225d43e783730616168c0d1822b069a12d40a987ff077e2a921b9c3c3085a164c5b0434d9832229c5898b310ada23a4375430b858225d42d485a30812229c3e783b10346003c25e8b110fee04a4084830b077e0f0c40c8a2315be2c4c3fd81ef037e0d34286814906e603f407b801b0af601f4121457b8eba2b343ce42c1858216542bd8129103115ee16085950af616a42d188a70b2e068c11581531832171c3f782bd0c2b0c6c31045c7968a1bac33f86370f761cf4328872f141e33422bdc557077e1252160c1a3058208ac2b083cd19121de4160822b0abe12d45688bf289af0ffc26b89b4858312f455387f6834716ac63c828d0b561de42bd8411077a10b4215855d126e009424f81ef044a185415b859b0a32068c45980fd05821c3c39d81c116b90b0639e83eb0b8e1ce422c81c10581171e33d86850bae198c31e8a1f07c623f4039824315a115ee2d5859d05720adc0128ac50b32306c1498519051a1de43c68ad10b56101442c878b0bb619ec206c3eb10b5101660882c108b2) (q (ReplayFast.packedGroup 6 0x1b04045852a814f07e405340ff8eba036c14d829d000a021439381f9010608bc1ee80750f1a118426089d7178e1cf43bc825d03820fbc60388c101221bac37280ff0c6e198c06880350be6116c08385c90c1217c419f80b681b70014042872700ea1e34090875d0ad20f7406d873d04ba293c32086e71036242c081878309822f1c58d88c081b7001404280830e4e1d741ee80750f1a08844eb8c290ac61e0c3bc849f07de036c13a8a631982040206dc017069e036c12281db020303dc57c40db88a604840fc85710dd61bc435088f70bb21a6c472887d05a20b3c1c280db0c21021639380750f1a04843ae81f9000a1e7c5728085098202e4550873c8173238c527408595ca00143cf872700ea1e343ae80830f06114c54385250a4e021439e8221017209140ed8cc101ee326c00fc01f058902e61f9819d0ae2107c375808d980217c2042c1f903820232041c07501061e7c1ee80850ef230a45e384c105fd021603a8bd10c821b9c002875d0e9a09344134083800a1d340b5873d0442161c3ae824d0ad20f7403a8053190a10c43a6875d05321c9c3c68bd1038e07e409088cf0c82190c29285270c9a197c11b808505a100163ae80750f3a2f7c39380050e7a241464e85a30b5e1d343cf8779038e07e420a8082800b07043ce80050b5e1de42d1879f00ea10545ef87270eba0814041c79f0f1a2b945c8800991f61f72002c79d17be1c9c3ae81cb07ba01d43c680530aba10f424f878305fe039c0e08121020208bc05c82f30f3a040c2298205063e133c18180090106034401e884b0f8218e44048af50afe17541878369000a1a3a004c5e51396177c401800910f5040610289bb0c6a0402061c73d038227fc32086890d86114c3c985050f050236081808c817b1e4c22a8ccc814f09740e08916812322140e8408d812209744b5407587aa11fc65b80a703de0884113873d038201d440f80c30f3e2b94072808d0179030e40f84b50eba1cf408485a30b521ffc3ce8b1b01fa245446040758e7a1c9c23f87830206030c084876d017a22ac03a830107d6068465986a2821312ec4e78875178e168c66340c38e7a07043ae847f0f3e2b94072876d0602030a072c4bb063221d424d8519194d030e19c80bc814f32dc39383d50d96054c2b0876d0f0622ac18080c3009e0f1c072849d106203d407c807513ee077c05387d30f261154095814513f620f4084414582361d740fc824b15ca23443a6412b8f261e0c2d185a902131e7459884890ef101d63b6847f017a01d439e83eb0eba02343ef85a30cfe285c3ce40e5808e054c45585610e4e11fc28c8b0b06f2039405e8075011903963cf80e513f620f43bc879d16362cc448840e58f061e4c3cf875d15ca07e42c586f90dee190c27688e70f3a20343a640c38d961db41ea81530f060c0465b88ab002215842b1804500da01bc020810901860f2418d848f02561d740a280e5178a1de42d083390f3d05163c180a1069a16bc3c98b310f3a1d0c536412b85be0b6c07182e116ee009407b81aa8187111406189ed170a1f242174109892627dc1e482df088a27b2076c7830e7a087c4ac86130eda1de41f5885b117a19fc3c686eb11da168c46c879c81a71e7c21881cb02561c44076803b093e12f426384c30f1a1db43c18453060226cc1f581090bae1f3466984eb0e9a2584069879c82572f7c1f583d5183a1e0c42d867b196e1e3422986c481db03b43cf84310e2204ac51e879d163605143b680d3882a26cc33d88350cfe20ac34986eb087228bc0698263011d0516076895882571c440e5879f08621d7460b879d0192256408440ed8f3e08a411280ec81cf1d7439e87270f262dfc0e086c30242292c22c86410d561e7c3ee84870b462422062c5af04f5023621885bb011a1e7c3ae84b50ffe03d44938be9184630dc19c8b3f05e62bc2046c75d0f3e0fac42d8871150901d602c805505922d0c11387c90cc20234062878d096a1e7c21880750eda229c313879d0e4e216c3c181c103e619ec34288350cfe040c415863d0d261bac0e888b5068903160628054811b01545a1808d0e821cf40e088a70eda2f743c1408d80aa1f2423f82270cc2127c02c83d50022132c022804f167e0234097802501ce1e7c23f82d881cf059c08c405980aa0164073411981f611cc44740e7817a01541ea80e713e61d043bc873d0eba16a43c185af0f3e114c570879c81cf02f423f805507aa039c3bc873d0eba12ac39385af025604b4606879e81cf02f402a83d50ef21cf43ae879d0e4e07040f883f301ce04843cf84230b52200443285990526046407087928267009402783c8825b157428284ca8233108c562882f0d4e01941e440bd80aa02f4062ccb70f1902f602a83d5017a1de408c8ca10b5e127c2b081ef02562b9439e87270eda1e340e084b50f060314180812d0e9a25b428384eb12fa1e4a096c73d020607043ae8bcd0d920ff4319864f0f8608d43f98a4e825716bc6508699138e132a08cc779017a1cf4393811900a9049e211859882331d743c6879d02320fcc073879e82330f545e384230b52200464f887900ca1a9a073c1c1040a04ca05ec05500b30fb42da877880ab01543bc80570f3e015c39e80e700aa02f43b68711082a0fac01d89b30cf61a1441a882b0cc6181434983e107c610dc21c8377015a) (ReplayFast.packedGroup 6 0x325c2b084310996087c02c42218b52049a105c59f16be0302102cb5f057e21cc29d849c83e7114c180883f19a5077e0f981ff0e0106361f98a3482ab095427a8574829f116401bc121199d00c612e845501ba14f43de86eb0dda1bc435086370d6a1764236803112e62a5416a862d0c5e063431185c3029e0bbc01b8154839b0a8c4b241c5947615c20dfc1c110be2a8a0d9c60b016d06a633f8a3481ff0fcc07f41a389a60f820d0c3f301fe1b520cfc1c7040200420cec41f054616320c5c5af113d037e01d80de830f0f444e783190b6a0cdc0068225144505c625a8be882d716d444f416187a220cc00684bb13f90576212804f175101c611180708073100c01c88388167106c059843882b3106c5384153838a00d40ea414f8f2a0be423641458b46166a02ec05d0769050600386eb0dde19fc300861d0d2e28b41d98b17005e00cc17a81df138629da09bc4310cf904b62c3819c825700e40d141198a5e138a084c77912621d72083c31707a60f22080c3a9062e0cca06ac3eb01a903ee1f882fd1249024627f879d00ae13ac27f8091114e130c5fa856d0dd619fc3888a2d00761cf205cc0010e2102660178a2c80af015c27f80910f1a1e74000873d0e4e1c440f9803b03820e6c51640578172015c048850105260264594827112b5026605c8853052602e402b80910a06274c2808b3f04e203ec1748099047903ee0de8199047502e627f805701222b943ce875d0f3e1e34000873d0e4e101409080b881171e743cf80010e7a1c44572883b0eb9015e04880570202015c27f80fb012213ac64884c1000228743ce878d080a229c08387330e7a1c9c045875c820f1cd4384875500760aa2080c5630aba16ac000822a80af02441e883d500ad03ee06d8ca30b52274c63780fb07b610f42118ad881f7024465185a9079a2872073c6cf0e0a07fc38e40a18f3a1de43a687110eba2d9c1954091812214045fd80a104ea039c0888bff11c22cd409740e78a6e14d42708025057a08ea06dc5a901860af415d8ac281432fec04880a10cf2156410d850118de0d2406d859b0b3213a40668b00814302845f540db8a6e1384097811101f5030e2d4859d0b3614dc21340a1812202841eb8bc68143298410d8bfb0002024428084ff01420f4400684eb06760bcc45383b3114e19ec33f87c30dd62a0c2b68bf081430ebc1c58b5f161d024605080910a02029e13a81670222256c59a82c4814302442808bfd0436252a048c4ff0a0213ac5fd80910cf2157c050827f0b6a0d440ee40a197f6240c048c21b0f3a0fcc2b68c130dd50016175800505cd01d64af877c80e703bc1ec844880df0f2c4f5406d96061c9a008c4af15b5002644383710b0100160cd8b0c80030f54036879f000201d4002876d0f1a00442d885af0eba2b943bc8a8506721be418080090c861e0c39e8bfb193a2f42008c06d0f3e000403a878d0022159c0f782290442089c393875d0242030a008c49f000201d4002878d0ac227cc44c801080db000403a80050f1a168c2ae856113e6226424f8011844e04b4073400180222a8439e866117ea089c0e08000808b07045ee4011800a1db402280750f1a1e741f9801109861e0c5ee81c102821cf2008c04500e61f243ae80050eda01d43c6849f0f3a0fcc3938011024207e4045873d044200042a381c70fca1d3432086ab11ca14643f180a100de011c1e282cb03d5000603a878d000a1db43ce875d0e4e022c39e822103f204840088001145a19ec33f87c30bb61bac5e887dd08b228bc1498793048a256a000c3f300a600bc00089e900d9022e0fc83f304ba070446080df01221bac01e80350cfe17cc540845b11b901ce002843118520162022c0730f3e01d43ce83f30f1a014c022874d038e0a9c04589fb0ef210542c686f90dee19fc06d408b8f3e2cec48d84c30dd627943c1404581161cf411380750f3a0fcc002878d00a6029c3bc80d30e4e004409081f3008a011c548864101ff20d406dc0010769029e2da83ec801307043cf80d3082a1c9c2c681f30011022e11782c90f3e1e741f980050eda072c4fd88230ef2044431340738f3e127c03a879d07e600143b6875d15ca03fc0458b91033a224c37b82450e9a1a1c1f180731849022e03a80050eda1e741f9849f0eba2b9407f879f01161cf420880a7063a0f240278025069a22cc08581110995029e11080a701b503fe3cf878d0f262d3459788f913222a2444a86f7062209842588c7481b7036c0ae80f702ce077c14781da81b7046407d810b0995029e011802101ea03e412589f7166e09144aa8a5f111e2d32045c75d0f3e01d43ce83f30f1a2304375864302e1021650b875c800b0014041c3ed000a089c041897b0f05020e00285b10f3a16d43bc83ef0106089c1ee80750f1a24dc3cf81c10592114c5ef872703e6040c04882630d121294090861b0c821aac37b8137055e047c1c18b9e8107001411383dd126e1e7c39e80750f1a1af44fc87830ef2114c20a89930e9a183c04180f704da090465a807e8107208c4c9874c800b2f7c002808501b60a4c04183ef0ef216a443240838e4e01d43c680ff0f061294002875d01b60a6c14e8293010a020c090822f014e1cf4110808b145e091460281da8117114c14985870dd61b9447b85f30cc6235c43e8519070a16842e785f10822))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c05380310982053c3ce83f315ca2ada0bbc5bb02fd029e000800d02ee201c26081770002039c006879f07ae029c18c849b135a09a41e4811b0a32011c0f640a78982000400683d7014e0eac183833a82ef015c260811108f1053e3cf814f098205dc0c4819b80621de40cd867f017d066e37c84150b1106265fb84ff01ee11dc12d84e682ff1304426417789821daa0a7c4c1085212441458111101a11ec0ed821b1356078401782f30f3e051c018874d13ae00345d9880717aa2fbc5b9414797ee13fc0a2c477060e03dc0a0c4e509ce0e4c1a4413791661512076c0f90935027611d8b99058a069424b405b85e60e7419d404b8cfe2d02007c00f0f2600c43cf804b0a32016c3ce873d00ca1de41f780b903ea02743ae825d01ba23040e286ef05261a5c503409d81722a4c04e404b801e00c43cf85190f26016c3ce80650ef20fbc02582930b42104407686930dce1a1c0d1856c81db02e4032877901da038647f875c809702e4018879f00ca1de428c800f0f26016c3ce83ef01da1d7409b81fb01ba000407081c9028213cc27a8b3109a607141228261163e1784006872701b61e3428e851f024217b4025841703d60f843158646828303741f7856d0de2176416882d304be09840c7814108260d0c0bb414187de15b437786970dca198c06e8141082e10e20a0c5e70682182c03d83e481c3003c018879f01da1d7405c80650ef2037428c879300b61e740fd814105a6063c168826104be0fbc0708413082e17b400e85e10d7e13cc296845913dd038605c800f00621e7c076875d03f614643c9805b0f3a01943bc80dd02820b4412283ef08721a4c37380e1166215b2070cb1f0e4e000400680db0f1a048407040db80ca036a0a0c0b90f2600c43cf80650ef21464007805b0f3a0fbc076875d03f6000432f865d0c861b9c49d8783104e091458f800d0e4e1f7406d878c826f1d740e38b67049a2a5c32e86e70c9a13542b940ed84362f92069c75d03f6028202dc5a3127a0514665855d0abe07bc02d884f101a087c3ae874d057e1c9c0d283c1093202f60a7878c80b71cf40a2893d0b4601943bc8001018225fc15b83bd0eb900c602d879d0b0e02e40078ca10ef210541f5803101a61cf4427880d0d221d32018cb4d001e146443a805b0f3a003c5a68ca10ef20fac20a8519000200c43a6880d00a900c605c872703fe328400081c70d22213c3ba80311811016e05c805b0e7a00ec3c981c114f228b4268868280b72d34007851900b60bc45f5405b8f261e0c22a81cb00022d340b0876d0602016c10f8a23079a08843bc8bd7026e31c202dc78300022d340b0876d060202e43c984550ad22cc400785190e4e22ac003846d0d4a19b4193830f092900c607e853e801f003c018805b0e7a2034638400f8f26003c5a684b50f0612ec25e849f08aa02e4393876d0d12241c00383010cd213c427780bd17ae05fc1fa894080b7003c5a684bd096a12ec0008c3c801f00c428c879f028a24f42d18065018225fc3a68189056e1d7400780c909821db4076800101721e4c393877901ce001c06e845912922b8c323860300b6012c024831281db05043c6400f8f3e00c428c8145127a25fc15b875d000205043c5879f006214640a2893d12fe0adc2d180c10e9a003c26380e70f1a00de01b8726801f00c428c879f028a24f44bf819b034a0adc2d180c10282019424f800f099603b410f814701fa1db43c1878b100a1a942eb83b0828300c428c879f028a24f44bf8a590b46030466583c3040903b62d1806509ad00c63c9879d006212d45988243093e1e0c3b680ed0fc21bb453640ed86021b8a018c0b904861db45a6879f00ca1de43ce83ef0f261e3422c851d093e14640db875d01ba07ec0188131000e03b411780c10ab2050409584f309ea134c02e81a90b9a1a2c0d9414187de15b43758141184103b63ae863f017100c605c875d03f601943bc8793093e1c9c2618b310f0600c407641b78f1a090c3b68b4d0f3e1e4c22c849f0a322a4c3a681c7036e1c9c2618b31120e1e0a0dbc519169a1e7c549874d038e0b243c6879308b2147428f876d01721e74003812103fe06dc27a88d10bb60a9430c8b9f027506de3b68519169a1e7c549874d0f261e3422c80b903fe048400382c900ca1de43ce83ef0a3a147c0e388d10be6176c15286eb0c3217b42ba813b0c5a09540db4243893e146425d84c1098e2d343c5879d16621e0c00087930f3e1c9c3c6800d0a3e1474032812104862a4c3a682530e7a0f443d942438ef20fbc05c831f0eba15b406e86eb0dde1a8447b869708da21f4179830f05da0c541e883350cce0e742e78417087508f621a86d2846f1b6c36986af10562dbc36842298b5e141a113c4b508ed08862b483cd1635082e25488f483a70c7c63040f1833a17b450a860c81b712d466240c388461132060c5990b360aec4bf40bf997a02e2032c00100c901ae123863d0c9217640e988e700d60b32032c28d00ca0f345e384c10b52207c05f80db018602445af8b2b084e030205fc065079a2f1c26085a9103e108c05f820b179603c205fc3cd0b521a72032c221079a16a42118561017e089c01083a900de31fc032828d06fd089e05f8423192e16a42ce828d0fde0cba05fc5a9079a088464b8423044e14ec29c8c9f017e0092113c5a9079a) (ReplayFast.packedGroup 6 0x98439184c90f3e145c2a786d3105608e452e81bd05c60a4c159858b004a146408088bb09c5005e00282530432013c13680730b5a03bc1e982010372006c1d58017147211242a7841108421b54369802510560ac402f82e30f420fcc0bc823e803700141298219009e09b403985ad045e03bc10081b907f61c8c3cf854f0db61b4c357882b00361e7439187270f1a1e0c08f80b6803709b410c858d0526006c1ac823a80bf10442128421171216340128165118d013e00283d3040206e4029804f04fe018402f854f0da61f0c034826100e616b43cf874d035629544d7407384a603bc1e981b9043208740eb406987a6110422181d680c306e410c80170402001412980ef10261e74027827f037208642a7806900c210440398015003501a62a78ae90da9013e002825301de0f4c10081b904320eac409879d009e112420880170a9e01841f98ab880c31b54369868710562d6439687510f220fcc1f181c704621f1a027c201000a094c07783ab10261e742a583d30372086402983e906da005c55c824504c213245fc81aa802f127c5308722800b08040dc831f03320014122827f04da0a041a7801708c20c1c0fa804f033206e4100800504fe09b41408017060e07d402fc24f09521e32027c8a70a9e2ae436a877b0e9e1e3c24181c70de6249402780271341005e122805300c2153c36a86e703d6071c00b831900bd01863bc8aef1186209a02fc1c7048a229c2a78ab90daa1b4c3c386e710561f0c1348465005a32b455e852f01f21f4a027c54f0daa1b4c37387c30ae207a439581210f1d005e45387230a9e1b54373878d0ae226243c34005846e005c0cc82010372086402981db03ba044407b8069000a038c02f807f061e0c6418b8241004a06ac39182b70b42153c0b4853716c61b52002c0f501ee006400b800500c20ae40278cb50102033a030c54b00ea13240308bc103920b8a030c3d3062e041c030830c80eb0c64585849c800b152c2db800480d303d407b80530a9601a413180cd00fe090403a4263914e10ac21680050b260dcc1a682398e461e74598892a80d30f0c1e980530a96038c034807f061a090403a842b12fe0adc264837315f901d6217839107322e142748074846f08640ed810f162903360668a40839328242d0401b8dfa006a03ac7230a9e1b4c3e1882b0db61abc36a86e70e9600b43748075195906ae391854f0daa1b6c36986af10561f0c368802d02d31d243a388290e3500b632681c70f7e1b6415389af055a0abc1c385fd003a00b43148689126a08e40b489bc80bf0f4c1e4805f03b906660e4828307a606e410c854b1122076c034805f03320c5c08380f5128a0e2c1cc833508ea098a0ccc1c90432224402f828303b6038c07481b903320f4c100842f004a0f24512830f06320b6c17080f5022203dc3918a670356153c28c8236839309940e4402380460b1c22e4265837208640c0857904ca13ac0cc82830402152c44881db008206141428b1501ea0dbc1b58271051a0c64145849c851b03f42a587230f160a3c2a7830f0daa1b6c369869f0d5e20ac23786d10ee62e220e4c1b903320a0c10c854b0b0a22440ed8041081600641b4836d06c609c41468779040206e42a581c916b6153c36d86af051e0c3c08882d90da10a3e1e9833302221322146c2830372086418c80f501ee1274273828b941209d661b82e284e30f4c18b80f506660cd4030810707320444131c49d099106061418c77030222320ccc2830432098a0bcc19902f109be4e0878c84d31b9c34485710f2d0996141860f1085094e2d9828303720864077825284c7169c512858101d20602100c201049d098610c811103b5096e0d0854c84a716040c0c2eb030231da10ec01518ed075e07782190896075c10e84210756009413f8ac0849f06e4393424d83b2126a125c8a5108d090e18c87ac830f12ec61d8186844309b460d82e512fd075e21281d6840b0fbc46c857107c20f8c0ba8353011229420fac4b70632126c07a847a816f107420f854f0daa1b9c5368a2f02ea0fcc369882b0d0e1edc05b826104ca07d205bc6070d0e20d405b41f582ea249441c835b01261f4432a81f5083e10743db41f587c608c42c641ed879e284a0f5ca2f0e9d077e15e895a8393127c23b87a2836f12f42978129092d06ce07a84788353169444e8c80834b09bc2c041a386f610e20acc4230b5a31340ac419b8b5a14bc57f41598b5a2b1452d8024828b08944bb413d8396077c4df412d827a02e200ac019002a103a05bc7d106a60d6c05b83b881e7093455c40d5882e035206ccbbf0afd035e2e685e50c16172417780b68063015c01880f302c100c606c805701ae1e7c3ae80010f3a0fcc449874d028a00c41c78245025905163cf878d0e4e2a1c3c140d780ae1e7c06c875d0e4e1e0c05c879d0f1a12945478453041e107c20e83f3028a05642f685e115ca035a0acc11f0a4e0a8432d414589ee29ac45f40d781ae09840e240d993f6086c02b879f028a127c25d819b0ef2229c4dc879d0e4e1e0c05c878d09f2114c5d687e50d261aac37b815901b2047c20c85ee83370a0c2d8899702ef1e2451241458436240202bc0a7155e029c0bf85b500ae066c3cf40bf817e1de202bc057014e30ec260818680af130402b814508f1029e0a780a7000208ac5298176814f)) (q (ReplayFast.packedGroup 6 0x2fec030c09100c102263b687790002012c3c6804507f21e0c2068bdd117a19fc0e386e10dd61d345178085848a0e3a030c16717fe13940d3812e808b1cf402580130ef201143e48c910eed0116000808500c201143bc83f90382023c375867f0c6e17cc04489b302960ecc42088ad1556116c261870705fa237437f408f87f22d2a042c061008a1de41fc84c100020214044c1c100961de41fc867f0c6e17cc4d9814b1556116407e81070e1d0116025878d0ef2004c025873d008a16ac044845303821de41fc8943017102261fc877f18621d5c5cb81f10aee286437586e50de200d432185f30cc6176422d85c50b9217ec304808907c6023c057829d10dd023e02688db005102262fd8413082e1edc0268192808b1cf43bc806101121e0c1fc80450ed90226489873d0f061de41fc80010e4e031c38840618f1a012e03087790026023c0db80890095023e25e82428113018425e82430e82018600980610b56022429c853b175d02262d5808914ae25fa044c5ab0b310186000800d011e1de403080b50095018605680130002003404787790a5e02242ac84b50eba04740304089802614bc04440b580260004006875d0e22037c06d873c815b15a4009800101ce3224050404b8ad20fe4025408f89760f4418c83368113125424b80f906360d92030c3f9145e15b45cb824509d60182043c0e10171012e370804b081901ee10787268027023c3bc83f900f6004c25a8a7a80271de41fc879f00f61bdc373856d082a1a1c1f083530ae205d41f180890df61a5c37c88f7011e118404382ef00261994182832115521e3410283230909021e03d86f90cfe2c843bc407b8ef21e7c20a808f07f202b403d83b305e61e7c2c48519171202445d3847c80f71de404780ad07f201ec2758921044d01ee3cf8415032e16242c683f911b2053437283810cc60f8c05a87b70c0e1b641da80298052021c03d40ad8f3e10541fc867b0cfe198c375856d0ae205d41f1808907c20d4c2c68589032e02d41c085ee811f031404780ad0ef21e7c20a82c907f204f437c86f70cfe1b9c343856d00e615c41f083e306a6133c044817514a21f7c3b485e908a6195c2f989930382099a09ec7790f3e10541fc85890a3204f433d867f0cc61bac1f0856d02d201ca09ec79f0ef210542c4851907f204f40a2868b0dd60f842b68169867a13ac27141458ef20fe43cf84150b1204f42678967032e05143b3877f150210641d987b705ea19c4346834707c2053431584fb0dde05d42b8414592ce10540cb87df0ed2114c20c808c827b146c3ef8780815b1de4062847f0f3e10541fc813d015a133c206867b12ce2b4a08ec11d0dd504f637c811d8cfe1032056c00f121e01ca047c0c50ef204743cf83f9082a2e3409e87df0cf620d433f86630d261bac1f184390ada15c40568175011d04f65428752823b0fe43cf86f70dce01cc26785710ada05d4343841507c20f8c1a9808914a20fe437c867f16a503fe01d80fe818b1de4062811c825b20ac3318a10818f07fc063411d8ad2015c018873d000207041fc8711027a00ec4a18b5d14f2119c3c140c58ef2031408e86f90cfe26cc5ef8710823b1de43cf8415098e04745c840c5898e031408ec225120103165ef87790f3e0fe43b884150e021cdc39840bd906a1b9c3438a81145a0ecc2b6857110c200cc0ba80d680f307ec14a832b0f3a071c1f582c90eda03243c1830106721e7c2d18bdd0f1a23b439e8bcd0076214203bc7070e161c241f58bdc8007000c032879f02da03143a68299028a1e742d780b90e7a1db4639800f0f2632841e6849f0ac207bc10f8727000e04ac03b8783096a02f203bc1c708aa25f456b88d109e213bc20e811d0fa205a2001c0c50e9a05b40a280650f3e05e4230876d0172081c12381c3053204b40bb803b0c6618ec428882b0c96175c59e8235076e01dc03c83df05ea16442e280030322136c3db852508bd05e60b680c50e9a091c0e1879d0f0602e414887830f2611540bbc85f025903163ce8145101a08a4062873d03821e0c3c980b90eda0c0422a803b0fad05b60a280010eba27ec02a416993ba1edc20f8ad4828b00043ce83d71882131c032879f028a05a4149857d16a105a60c583d700ca310426385af0ac207bc0a28afb02ae1e3424f879f0f261c9c39e89330242070449f414580ca062c2d783d70ac23104263849f0f3e08ac4068c730e9a1e343c98bcf0fce1c9a09dc453109104e65918364823f051402b410f82c224044cd8806820f024423c4101806a00f43e540e38b02144451240cf843616ac11040c78206031a052c5b104360a0c0c0898d014a2892066c4c3043e240203ac075068d02de1418a0281032b243c140758ce21eda039c6e10ad901a6088882280c33254272405f8b96182a027c121000e07fc33f861d027204ec0b6818c80472974162401b94ca0d8c0a040178abe15841e884ca802b0a0c2d38176800b00141e98015063205741298201002e091413f826d0756006c5d48ba1008e0fa41b683330f3e127c2a78ab90da61d3c3e189ae80370c6400d4017800a005c00a401b884200943cf8411187e136441840178632057410c80ef0372076c307810f00fe03dc07a8241093a008c504837904e9005610c800504a603bc1e982010372152c027826d00e616b400b83e9002a) (q (ReplayFast.packedGroup 6 0x25fc2cb8962802f12b41808924801f267c475400d800228dc389875e800f00043cd4003838e2722000c0010006086c006879d109e0a0c00381db08e631ea003c78300060004006879d109e001c24f828304361d14229845500020164001878d0f2630d4052400380b201143cf89b90006001c18f80450f3e00040628c351686006c60480170e9a0a9c0b8800f019e1642022c0c50006000401bc0b70169000e000800d0f3a16c401b87830a0a003400180170e9a1e3405f873d168e1e4a01bc007002e1d343c680b90e7a00ec0f940078eda00040418007006e01140008c91001e12ec3c585ab07a221b4263849f002e1d340e380650f1a031407182450e7a06fc06c4045800216ac42640378002001c2d5817e800f001c02b8ab10001006e00b8ad0800f00040c383d1018a006c57d804480030004003801700b21d343ae82951649001e000875d000e012c03d80170e9a01e405c4007809600dc0038c1101ce1e343ae80170e9a071c00782950e4e04843f4879280970154066804a80ab012c03e80a70b4605fa025c0070f1a1dc439380170e9a2d9c07380170e9a071c01b80070fba1914357878b001e02044724037800e027c03b80c5009602842b280c50102028400b874d038e032402a841111de1e3401b808681b31c2c09d86fe810f1d5c09d871c80ab1e3403d83eb002e1d340e380550d2a021a064c0170e9a071c03d879f135610542c6878d00aa1be2050c07b002e1d342d1879f082a2f0c4c9409f80ee00040f7895901cd01de00b874d038e001c000807b00b20fac0648077014207ec04f40c9800204fc062409f800e01ec1f580170e9a071c04f80a18eb21d4c5ee8756813f01640038001002e1d340e3809f00ef01dc386409f802e1d3403d80790f1a00de5e1803680ab190c2f984530e41012e2608146800f016400384b51542043c5f540078002058405c875d00f6005c3a680790f0600040b0876d060201ec3ae88ab00aa1c9c1f5840d0172001c03d875d002e1d343408685106a19ac30285d90d26231458b81b1010e0e7c3db8295009501f60738059002e028203dc0590ef1015603d80b88037089441e401780b2032404f805500fa0004006879d101a08ac3bc80170b4601f404f805501022034064801b0f161e7c3c1873d082a1ee45c340c980aa006c062856904e616c400180e2813f01f43c6800d0f3a000c3b1880d00fa006c02a878b013e161c2d1833113ea160c122873d038206fc03b409f801a1e7400187631866006c406807d0f3e1e2c3ae829f0e7a2eac5974055813e0004006879d101a16c40bf8054813f032404f807d0036003c60880c5101a1cf43c681c10f26282c393409f813e032606480c4813f25ec000822b101a031203ec00d0f3a335c006879d101a000c00d809f00fa16c413980e3096a053c655805480fb1d74006879d00061e7c00d800f101a01f204fc79f001a1e7461a875d001a1e7440680030036003c03ec29f019e162a00dc01b00b30034001401b818a059c00d87d50f82256c612809f00fa036461985a301a604e200dc167101a050400d8a651532223c2bf896114920d7c28c85a30f3e037420a87350eaa01640e0829f03e20f4407288cf026e1aa40a1895881bb059c00d857f0b461e7c40680cf17c5036e1cc838d0891034e1858a26819f1be433f80be818f0fac3bc40c5801a1e72015c2091401009e0158026817b11a444040b794b225fa05ac5a714b221dc22840b38b4e0a1a057ca150f7d02b60b3888e8137071c11a4091855a29ba047c09b146102360e082ac811716b46548a5b18d62bfa044c5b302ae203c05b81850a290216049865480e71a5437586f90d5a10dc2b6857113b60d5a033c115050a27440f140618426085202ec35b14a1016e091829b03c9013e10884a90242153c3e28a7e80970e84219824905a100fe29b897e80631b7434b86d3105602ca009c4a1145205cc1ca400d806200344fd803f00961bac33f878300260fcc5a9404b87e600c4000803f145e01cc0428b74804f009c0f3403f807e00c400984b517d500fe0098741182200043ae800d00ca1e7c00980310e82039c1f987270e221db43c68121000e04ac05e86410d562f4403086f48063004c006843100b1004e2b4800d07ae0194018811f0026022a018c569001a00c41f9804b007e1cf43ae88c104ba1bac31b8bdf184d012e2b4800d0062012c02283d700ca12ec18c816b120230bc115830d00ce27aa025c569001a00c402584bb063205ac4808875093608ac298815d1141012e2b4800d0062011639e81c10f1a000438887830e4e040c229885f153d00c61eb8065002720cc018400d8ad21de41fc8013009601143c680010e22013c1e888330f661c9c069875d01ce048406e800d0f06114c564805b071e09142b881c5121a1bac14e829b0826023202dc00f123201ca006c0010e220f443d9875d01ba1e34419872702420034260808f066e003c3c9830f08b2123435586b1106a1a5c1d9805b087d013e025878d00021c4402280130ad202245fd872718220484027874d01a6071c648800f0f2611642f58b26809f0004388804b008a02245fd872703fe1db4003878d024230443bc801307f208bc067875d01ba04ac02e8033011e003c3c9804f164e1a2c34a86eb0d5604242b68835074213d406b83b2811f) (ReplayFast.packedGroup 6 0x9c2a387950c2e0152020c0070eba0104031804f11e61e342a687110aa2038425340638da620ac3cf804100a21e4c1a5878c80a3004c3bc404f8eba1e7c08980418082004c3ae879f0ef2042c3d589d50da5010600980590082324c57983e90eba00042a886d5106a0ecc36f85d90dba1a5c369882b10361e7c0ce879f0ef21e4c39e841506aa02e2020c01300b21e7c02088450002013c3bc873d0f06154436f85d90da620ac36a881b0eba1e4c27781cd0171010600984eb0a22013c6418040809f01f400085510f061b5434f879308aa12fc05a4041802609e403b40238692139a010c1ef01b22b9c0324013800e010400980230042013c0c4849f098a2f4a027c4ff05e212dc0fa853117ee0c1c1a489de8043008c4d5801300820084028804f0f3e1cf45a6858b0dee1e4c3a6878d08b22672028c9ab0f3e2d3460a858a809f01040098021004626ac652800d0f3e2d34412402187960bc425b8319093630bc0d9802100de01442858285129e03ac06d4023802601040318023009e220c069895b04fa01fc5be40638f3e018c5a6808d0f262b943c6873d08b22eac2c540638082004c0fa830715ea018a046c0410796004c13c8063011a1e7c3ae8b4d0e4e1e3425480b0811b09e42628ca5022a03945f0886304822edc59188690cb203e4012814901960f241968b0480c712dc18c80ed0139013e27f815f09ca253c0d78c2b0fd5008e00984ff008212dc6408bf7060e2bd407b80228027004c003403d86321272009c0a10f061d743cf804100f6004c3a6854f0daa1b4c41587c3003a1e34229899f0e99007618c88148027010403d854f00261b4c20e8b9280272e8c02085190026127c43a804a80272b943c18041079615a42a786db0da61abc41587c3033a00743c6803d00261c9a01ec04f0242011c43e8ba5061e10441e4401d807a133c23f80f10a52023439e40138a9e1b7c2ec86d515ca08bc09884bf0f1a149c22980130f6e00743298631036a0b3c50289a304d500f6020803d000e1e7c3c1806300f7043402540638eba02c43c9845500c61be443580a10a9d018e5a6874d131e10445d484bf008e1c9c1088002807b1e7c0208063007a1d740898006807b12fc043807d000e1d7439e8555130a1b5440d869f010e1e4c3c1872709e21154081815308e227c401e810480c7018c275807a80c71d740038113008201ec031810d897e021a03dc27900f5018e3c1875d000e0104288810d022e018c35b8726821b1e0c3c98455151a001a031c2791462076c0218063021a2ea208bc27914622c640ed4113969a012c058401f84f2007c4a740418082001a078c27901e2059c5cc41118d3e20d43448bb110090106020879e81f707f44a3404180821d72078c8e11646059c1b2405583ca1a2444d812502620152020c04101f61d3407884ff17d2127c2a686d31056247c28c810f89ca138c1b080f704a103c607d810b0e9a010426785690eda3184369882b10ce247c36f85d90f861b5434f8083163a1e0c05089af012a02ec07840fb95ca010405085510da620ac07d84ff0b161464271810f06c22ab2087c4ff02be138c4a783610fd622241288245102103ee2a886d31056162c3c180830eda154436f85d90da61f0c41586db0cd61b5434f84cf0ad202540ce837d01e102563c1876d031e25a45028547012a005a078c3010aa21b7c2ec86d50d3e007429486b915d6004c07d84fc812b1e0c041876d115202d41ae8bb880831e4c0208431012a001c3cf875d021603c43b680070a322d34087849f092e028408d85510f8a2602087c5230a42001c2a686d50db61b4c335882b0f862d3428c874d014226040e382af102a046c016830f10420ca439340f18b161be4068c86b0f5502560418041000e1e7c3ae876d0e9a1e0c0e9830108aa1b54369869f105602d4469891f09e2148c07880950bc10106020800680f716144a78407003d01063cf80410e7a01ec06880dd1622315a068c79f0e7a1d743b680010aa21b4c415819d0dbe176436a881b0f2603ec05cc79f0eba2b942c581c1142a28ac06885e080f71e4c3c18455017101063c98c69021e153436a86d3106a1acc415807b111213ac0208b4d0f1a2cbc60184dc808322241428279162229f40888040821f127c5f5407b929e317408b8c668083076c020807a8173020c5b2876d1152073c05c410d88222e92085cb6d0f3d007e0ad8c39003e01fa03bc0590b05019603b8b8b00c9042620a882c820f105c3db40e982ca14dc27240e7821a04a45dd40a581d202942628816813f072c106809e81b32dc400340198b4a2c1c4d2818300320364184847c81cb07740f0811500f5038e25b82f106320932070c001194a01da039c41500e5037e00b878281bb1c9c259876c81b312dc0d440cf896e0c6455240cd87d6005a056c0ad0fde256a064c54d018b0fcc36b40bf95a209cc0d2407783fa07e403b40b9895a3192035c1c100d500262d3800880d707c4035408d83ee023205bc3f304ed02d662c8006814f12841ca401f996a007a004c28300110296262811281431ebc003409f930601da000c0010f49021e0008c528107000463140818002317a03ec0010fd901ee000822c80f300042dc407780021ca2032c0010ebd016600085bc80af00042df405580021332025c0010f4501160858b568037)))) (q (q (ReplayFast.packedGroup 6 0x12043c6402d84aa17840578a5080271d342a786d50da620ac3e1801316b210740e382a70f7e0ab44d7802d165e17c402484cf005614a2028c0c7125500b636987c3105600b436a404d808e0132027c047145e0214516404d87de01ca023c1cb006b00d40034041879e057425b82f1063207d40718379185a0c1c017802701b500de25b82f106320f4c45c853912fe04ca01ac0090e7a00dc6288551006a1b5201fc78d0e4e12a401dc05304b500de00480d900a6000a01ac83501fe28b2018c0310bc1000656280c10fde00fc0004031942a25bc2f6400180020202017c0010a2500a60008b30804f00042074025800201e2011c00100ad007e0008714803300043bd401780021dba00ac0010f0d004e1538a4280170a9c1578090801300043ce400383421542000c0070002002400582830006221c2ee8089080e169c251808b0f0a108c0938abf071a07b453940098016000400185a7110e002420580a90506323c53e80148017000c39e8019013e002c00080170166169c64787270f1a1e4c009820b056a02fa00cc0030002005c06c800b01660fa439e85a7191e1e4c3c681c108b217d44a186890bae1c4436a83b50446154c01784a7014a0a5a00bc73d01b21e0c0e0800b00961e3422987b08017000c01b800080071e7c00c80230006002c0008005003e03742a686d3105600040348016803f00040018283153a0062001c00b0ef2007c3c983eb082a1cf406c85511352070436a8031138a000a011c00b0ef21c4410185510da6008c39e8001050620ac01380168047002c3bc82030aa21b5441a89b28033002c000801900461de43a682a7004a0014041824a80470064000878300461e4c22a8025000a208c3b680fd1151008e3c180190002007c002821901061db44488301005e220200cc02900322354005802280530064005800104e61e0c393877911be1b4c013c3eb0259006600589b900321c443a68203135100660008025042e0062012c01f01b2154436a87830f261cf422a89a280471544369882b002d007e267800b01b2154402087788033000414185f710fe224200bc9b916b1004e3c9878d0e9a1cf439381c3013e082a005c0010bba004c005401180f6020a005c0010f061e4c00580d90e7a07043c184550022005a005c00100161d340cf806c801700042d9800b1565005e041876d0aa60c0408886d48027055c000401180221154393846b005e00ec38880ef00e1002e203801e800300040034003906a009c456805e80031d7400980030e7a008c000800b0aa21b5440d8029106a0fac1d982f30032005c12880fd03a2096412287b509fe120c01a86dd0d2e035442086d30f861e343a6805b01d20bdc1ba81df0049008e0018c1e80171d743bc80190006004c39e80010052169413d8b0715a209144a6874d16d2002c3c984ff009e269429a817b0045002e3c6845904161b0c5da8ccf0a9206fc39386d50c66046c388855303a2127c62b80fd18aa0f6400581ad00d500663ae80030e7a00042a886d5106a00641f583b305e6011c00bc483006a154436a86dd0d2e1b4c3e180170f25011e014801309fe14bc5d38250802f070406a83eb106a26cc4e285c50b9217ec304804d11b6064c00b802680331de400985a5005209ec0018b07129a31bc00c82850cea028c0614029800e000c014402b8de61722014c73d00021d743c185510daa268c2a385510daa206c41a85e30056115c08081d508c602f200bc413020d000e00380130006005c27f801b0052062424f854d0da61f0c02383eb124a0bcc128811517a1011e009800305121de2014c2790159006e297811909ca03e456e8361189d005e0148003002e1544624854d00ca329462b4017802e00a436a879300361e3200bc017000609e43d38839005e29f2014c017000600a441a86d5000615446248065134e1424033402987660ed4179802f14fa278c627401b98e21b0a00bc01300060a2406340038f06006c01480030eba1ea436987c3002e012c3a6878d038e262a00bc013002e14bc3a6876d01f6046c01e401b8f06004c014800304f2006c025854d0daa20d41da802f146203f43c680a709d602b2001c003018d006e13c81df0616030400d816f004a011c3e080ac808f09e436380f5011e3092014c7830006072c3bc875d0f2602843d483eb08aa120c36a86dd002e20d41d186890d2e178c1d98a2105f619dc2e581a30bf223c2001c78300261694251878900a21d343ae8793014200a422a86d50006154c023804b0106108c5d4402980521e4a028cc8d0b4a09e42c1894f02fa2bdc533404187d6105436a86d30dba00c441a868710562b4c34b804107660f840cb867305de01d2020c3f70915009e41a8026805311544cf40278d0e0ed401483e28027001c00980590082009c0278519115e127c26f80010f3e04243bc404f89fe15fc40e80ab09ca138c0bd82c2804f004c3cf80270ef21e0c1f3878c804f010400980590f3e014401388af093e12dc0278519125d013e27f810e804f1d74523879f16f601443d586df0bb21b7434b86d30f861b6c33586d50a321e0c020847f099e1e7c2b48ae50142013c08d8195093a00f4187876d064a0df401383a10a5228a420d8a4d1395013e0508ae500821e7c4c08a9b01e21cf2013c69f0a321e0c18f8095106a1a7c18f8a331192) (ReplayFast.packedGroup 5 0x1601a81b9000a006c00a801700b6033400c4005800a00ae050800a800b001400fc3a5001500160058bbd001200d40dc8005003612e4016401b806a06e4007c083007500160058bbd0016003c00d8005003e1e7c62b8b4d047a153200fc035079e0454077801f0a0211f41b3836d089204d40b18044803f00d413f8a9c800b00d40f780051295006e01a800b177a06e43b6800907e6037a007c01f001e002400d8c610592013200dc0350592002c002801b009a32c200fc00b177a00d40dc8c570f3e1d343bc82a7049500760fe80628037080c00f400f806a085c65c400b801200d4007801d0092154436a86e707e615b400584eb134e037402c400b8036012400e800f0aa21b54373800b033629b401a84eb0e9a269c06e802a8017154436a86e7001500b608a87fe8017017c3a6800b09d615bc12a856d012e1544369882b0f8600b2005c0350092007400789a701ba153c36a874d0016133c015400b806a0074024800f134e03742a7800b0da500b63cf8793195e01745ac84010a4202ec018401b806a003c024801d0aa21b54016801309d6269c3a680dd003600ae12d802b0ed9006e00d8034805b154436a86e7179200d400e8049001e269c06e80510f3e1544369882b0daa1b9c024846100be1de402b874d104e0aac12b802c80bf017c2a8405789e61e4a024c0570dc20074041804880c71d4c256875680af007400780650106153c36a86e70c9a018c2978b7500ae29d2032c00f003a020c2a786d5106a018c0cd83b080c70074041854f00bf1b4c267800b801e11fc3a6879f0f8620ac0e3800a80bb26bc3cf405789d61d342b584e516ce054404d401d803a003c25b831905e2126c02b81d8803b003c00e831900ba1b84009405d8a5e2af400980f90a1d015e275801280ab021c495401d801e154436987c310561e7c00e874c809b21ac3cf804d0ef101261f9892a802703142a8400f8012003c0098048801f003c62b803a801f004c00780498e9a1d7402b8710801f00d40078ca500261e343a68b6900aa1c9a015c0490f25004e009802b001e1e343a681c7006a05643c984590416176c393867b0132283202dc0ef0b5a108c1e781ed03761a9a007c04b0f061e343a68453001d00ae015800880b31d34079875c805700ac2a886d50dce29b43bc86e708c20fbc41381750e9a095c41a878d0766071c361805c8057012c2a786d50dce1d340258687106a1e3453686e1099e1de41f78257104e05d4516892506b617842f2866f016e00ac63e823305de189202bc3f310aa23ca02ac1c70f8d0126373883507e605540c640138f3e1d3400985510da620ac3e187bf136e)) (q (ReplayFast.packedGroup 4 0x4008802f0085004600280e70019003e0088002801728b41f98a2f0ada0ecc049800a801b0024001826f001e0004002801f00320fcc06886eb145e00341228a690035003e025800280170d6c01540038012002c0008005045e1c4451b854f0daa20d4373868707e628b40018a2f0ada0ecc01c803304be0d6c06b40038a9a1b5437383f3000615b2005c0c90592000e1f98005045e153442b89250daa05d41ad8014800300240008017079e000c005803b093e00c406e815d05e207d401b83190082033c1bc88b3172a0c1c0128c2f01d6009c584400b807e000c02980470015000e008803a8003000400b8003019229b424f86eb0042174a001c003000213ac022803b01c60372000c3f30006005c0008013097e00d2000c003002e008c00284eb00521de4000879f001e12fc5c580870212146427280f9007900d600b8b8b00a9000e00b8053006a2e2c0014035809200d4023824518ae031c42b4049809600ea01acc6d0069011e6528034808b269c01a4031989600d2016ca3f006900ae0238aec803f255c01a401d924600d200dc1e10069006608a80348027004c00e80c8802f00d400280690012005c043803a802f006c0044015906a1b9c0274005800a00aa005cc5704b5001600f800b177a0024002803b006a04540dc849f0ffd) (q (ReplayFast.packedGroup 1 0x4006800f000a01842a886d5106a1b9c1f988a2800b000400688d50592001411785510daa20d4373800a801b003c0028019001a011400e836f005a) (ReplayFast.packedGroup 0 0x1c0048003093e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h56 h58 h59 h61 h64 h91 h105 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have u42 := (R (R (R Z4119 u56 56) u106 106) u120 120)
  have u45 := (R (R (R Z4136 u56 56) u109 109) u120 120)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u27 Z1384 27),(R u42 Z2346 42),Z3434⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z1519,Z2601,Z3712⟩,⟨Z858,(R u42 Z1707 42),Z2785,Z4016⟩,⟨(R u70 Z1099 70),(R u7 Z1974 7),(R (R Z3206 u122 122) u125 125),Z4148⟩⟩,⟨⟨(R u71 Z312 71),Z1417,(R u107 Z2413 107),Z3515⟩,⟨(R u70 Z670 70),Z1543,Z2649,Z3778⟩,⟨(R u27 Z907 27),Z1800,Z2820,Z4041⟩,⟨(R u71 Z1150 71),Z2022,(R (R Z3263 u123 123) u125 125),Z4167⟩⟩,⟨⟨Z459,(R (R Z1479 u89 89) u125 125),Z2463,Z3574⟩,⟨(R u71 Z720 71),(R Z1582 u91 91),Z2687,Z3825⟩,⟨Z981,(R u45 Z1860 45),(R Z2855 u120 120),Z4062⟩,⟨(R u57 (R u27 Z1220 27) 57),(R u107 Z2201 107),Z3317,(R u57 (R u27 Z1220 27) 57)⟩⟩,⟨⟨Z555,Z1497,Z2541,Z3619⟩,⟨(R Z761 u8 8),Z1633,Z2730,Z3866⟩,⟨(R u81 Z1041 81),(R u70 Z1938 70),(R (R Z3101 u122 122) u123 123),Z4100⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R u45 (R Z2297 u41 41) 45) u61 61),Z3372,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1388,(R (R Z2376 u106 106) u109 109),Z3445⟩,⟨(R u6 Z641 6),Z1525,(R Z2618 u59 59),Z3735⟩,⟨(R u81 Z872 81),(R (R (R Z1741 u66 66) u97 97) u106 106),Z2796,Z4024⟩,⟨Z1110,(R u71 Z1991 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4152⟩⟩,⟨⟨(R u1 Z373 1),Z1421,Z2418,Z3524⟩,⟨(R u70 Z677 70),Z1549,Z2656,Z3784⟩,⟨(R u81 Z928 81),(R Z1824 u44 44),(R Z2829 u56 56),Z4045⟩,⟨(R u71 Z1156 71),Z2042,Z3296,(R u71 Z1156 71)⟩⟩,⟨⟨(R u27 Z477 27),Z1483,Z2483,Z3579⟩,⟨(R u71 Z727 71),Z1587,(R Z2695 u120 120),Z3837⟩,⟨Z1000,(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4084⟩,⟨(R u57 (R u27 Z1232 27) 57),(R (R u107 Z2221 107) u123 123),Z3321,(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨Z564,Z1505,Z2551,Z3653⟩,⟨Z777,Z1637,(R (R Z2752 u113 113) u125 125),Z3875⟩,⟨(R u6 Z1065 6),(R u70 Z1946 70),Z3158,Z4107⟩,⟨(R (R u27 Z1346 27) u59 59),Z2329,Z3378,(R (R u27 Z1346 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1393,Z2382,Z3472⟩,⟨(R u6 Z648 6),Z1533,Z2627,Z3758⟩,⟨(R u81 Z880 81),Z1749,(R Z2802 u120 120),(R (R Z4028 u56 56) u120 120)⟩,⟨(R u7 Z1126 7),(R u71 Z1999 71),(R (R Z3237 u59 59) u61 61),Z4157⟩⟩,⟨⟨Z424,Z1431,Z2435,Z3550⟩,⟨(R u7 Z694 7),Z1562,Z2663,Z3791⟩,⟨Z951,Z1838,Z2844,Z4050⟩,⟨Z1168,(R (R Z2062 u72 72) u120 120),Z3303,Z1168⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z1487,Z2487,Z3598⟩,⟨Z739,(R Z1610 u64 64),Z2701,Z3854⟩,⟨Z1004,(R u6 Z1909 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4089⟩,⟨(R Z1291 u58 58),(R u107 Z2257 107),Z3331,(R Z1291 u58 58)⟩⟩,⟨⟨Z579,Z1510,(R Z2565 u58 58),Z3663⟩,⟨(R Z786 u72 72),(R u1 Z1659 1),Z2760,Z3879⟩,⟨(R u6 Z1073 6),(R u70 Z1951 70),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4112⟩,⟨(R u27 Z1376 27),(R u45 (R u42 Z2334 42) 45),Z3385,(R u27 Z1376 27)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1413,Z2390,Z3508⟩,⟨(R u70 Z661 70),Z1538,(R Z2643 u113 113),Z3763⟩,⟨(R Z897 u66 66),(R u107 Z1780 107),Z2806,Z4032⟩,⟨(R u71 Z1139 71),(R u71 Z2004 71),(R (R Z3258 u123 123) u125 125),Z4161⟩⟩,⟨⟨(R u42 Z434 42),(R Z1454 u61 61),(R (R Z2458 u44 44) u64 64),Z3568⟩,⟨(R u7 Z703 7),Z1570,Z2677,Z3816⟩,⟨Z975,Z1850,Z2849,Z4057⟩,⟨Z1194,(R (R u42 (R Z2142 u41 41) 42) u58 58),(R Z3312 u120 120),Z1194⟩⟩,⟨⟨(R Z551 u44 44),Z1492,(R u57 Z2499 57),Z3613⟩,⟨Z752,Z1620,Z2707,Z3861⟩,⟨(R u81 Z1031 81),(R u6 Z1923 6),Z3096,Z4096⟩,⟨(R Z1295 u58 58),Z2267,Z3339,(R Z1295 u58 58)⟩⟩,⟨⟨(R u45 Z599 45),Z1514,(R (R Z2589 u113 113) u122 122),Z3696⟩,⟨(R u81 (R u65 Z830 65) 81),Z1699,Z2771,Z3883⟩,⟨(R u70 Z1086 70),(R u7 Z1965 7),Z3198,(R (R Z4143 u56 56) u120 120)⟩,⟨(R u27 Z1380 27),(R u42 Z2341 42),Z3417,(R u27 Z1380 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R u27 Z1385 27),(R u42 Z2348 42),Z3437⟩,⟨Z633,Z1520,Z2607,Z3713⟩,⟨Z860,(R u42 Z1710 42),Z2786,Z4018⟩,⟨(R u70 Z1100 70),(R u7 Z1976 7),(R (R Z3207 u122 122) u125 125),(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z313 71),Z1418,(R u107 Z2414 107),Z3517⟩,⟨(R u70 Z673 70),Z1544,Z2650,Z3780⟩,⟨(R u27 Z916 27),Z1811,Z2821,Z4042⟩,⟨(R u71 Z1152 71),(R (R Z2034 u8 8) u56 56),Z3291,(R u71 Z1152 71)⟩⟩,⟨⟨(R (R (R Z469 u66 66) u73 73) u106 106),(R (R Z1480 u89 89) u125 125),Z2469,Z3575⟩,⟨(R u71 Z721 71),(R Z1583 u91 91),Z2688,Z3830⟩,⟨Z991,(R u45 Z1866 45),(R Z2856 u120 120),Z4077⟩,⟨(R u57 Z1223 57),(R u107 (R u105 Z2207 105) 107),Z3318,(R u57 Z1223 57)⟩⟩,⟨⟨Z556,Z1499,Z2545,Z3620⟩,⟨Z771,Z1634,(R (R Z2747 u113 113) u125 125),Z3868⟩,⟨(R u81 Z1043 81),(R u70 Z1940 70),(R (R Z3102 u122 122) u123 123),Z4101⟩,⟨(R Z1321 u122 122),(R (R u45 (R Z2299 u41 41) 45) u61 61),Z3373,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨Z187,Z1389,(R (R Z2377 u106 106) u109 109),Z3446⟩,⟨(R u6 Z642 6),Z1526,(R Z2619 u59 59),Z3737⟩,⟨(R u81 Z873 81),(R (R (R Z1743 u66 66) u97 97) u106 106),Z2797,Z4025⟩,⟨(R u7 Z1116 7),(R u71 Z1993 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4153⟩⟩,⟨⟨(R u1 Z376 1),(R Z1422 u91 91),(R u107 Z2425 107),Z3534⟩,⟨(R u70 Z679 70),Z1550,Z2657,Z3786⟩,⟨Z931,(R Z1825 u44 44),(R Z2830 u56 56),Z4046⟩,⟨Z1158,Z2048,Z3297,Z1158⟩⟩,⟨⟨(R u27 Z480 27),Z1484,Z2484,Z3589⟩,⟨(R u71 Z729 71),Z1589,(R Z2696 u120 120),Z3839⟩,⟨Z1001,(R (R (R Z1903 u69 69) u97 97) u109 109),Z3052,Z4085⟩,⟨Z1269,(R u107 Z2254 107),Z3323,Z1269⟩⟩,⟨⟨Z575,Z1506,Z2557,Z3656⟩,⟨Z778,Z1639,Z2753,Z3876⟩,⟨(R u6 Z1067 6),(R u70 Z1947 70),Z3178,Z4108⟩,⟨(R (R u27 Z1347 27) u59 59),(R u45 (R u42 Z2330 42) 45),Z3380,(R (R u27 Z1347 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1394,(R u45 Z2384 45),Z3488⟩,⟨(R u6 Z650 6),Z1534,Z2630,Z3759⟩,⟨Z884,Z1752,(R Z2803 u120 120),Z4029⟩,⟨(R u7 Z1127 7),(R u71 Z2000 71),Z3245,(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨(R u42 Z425 42),Z1434,Z2444,Z3563⟩,⟨(R u7 Z695 7),Z1563,Z2667,Z3803⟩,⟨Z952,Z1846,Z2845,Z4051⟩,⟨Z1174,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3306,Z1174⟩⟩,⟨⟨Z527,Z1488,(R u57 Z2490 57),Z3599⟩,⟨Z746,(R Z1612 u64 64),Z2703,Z3858⟩,⟨Z1013,(R u6 Z1915 6),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4090⟩,⟨(R Z1292 u58 58),(R u107 Z2258 107),Z3333,(R Z1292 u58 58)⟩⟩,⟨⟨Z580,Z1511,Z2580,Z3670⟩,⟨(R Z789 u72 72),Z1693,Z2761,Z3880⟩,⟨(R u6 Z1074 6),Z1952,(R (R Z3182 u61 61) u64 64),Z4140⟩,⟨(R u27 Z1377 27),(R u45 (R u42 Z2335 42) 45),Z3386,(R u27 Z1377 27)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1414,Z2392,Z3509⟩,⟨(R u70 Z664 70),(R u27 Z1539 27),(R (R Z2644 u113 113) u123 123),Z3774⟩,⟨Z898,(R u107 Z1789 107),Z2817,Z4034⟩,⟨(R u71 Z1144 71),Z2005,(R (R Z3259 u123 123) u125 125),(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R u42 Z437 42),(R (R Z1476 u89 89) u125 125),(R Z2459 u64 64),Z3569⟩,⟨(R u7 Z704 7),Z1575,Z2681,Z3817⟩,⟨Z976,Z1851,Z2850,Z4058⟩,⟨Z1200,(R (R (R u42 Z2143 42) u44 44) u58 58),(R Z3314 u120 120),Z1200⟩⟩,⟨⟨(R Z552 u44 44),Z1493,(R u57 Z2502 57),Z3614⟩,⟨Z755,Z1623,Z2713,Z3862⟩,⟨(R u81 Z1035 81),(R u6 Z1924 6),Z3097,Z4097⟩,⟨(R (R Z1317 u89 89) u122 122),Z2268,Z3341,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R Z601 u5 5),Z1516,(R (R Z2591 u113 113) u122 122),Z3707⟩,⟨(R (R (R u81 Z840 81) u89 89) u113 113),(R u42 Z1701 42),(R Z2776 u56 56),Z3885⟩,⟨(R u70 Z1091 70),(R u7 Z1967 7),Z3199,Z4145⟩,⟨(R u27 Z1381 27),(R u42 Z2342 42),Z3424,(R u27 Z1381 27)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z1386,Z2369,Z3439⟩,⟨(R u6 Z635 6),Z1522,(R Z2615 u59 59),Z3715⟩,⟨Z863,(R Z1716 u2 2),Z2787,Z4019⟩,⟨(R u70 Z1102 70),(R u7 Z1977 7),(R (R Z3209 u122 122) u125 125),Z4150⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1419,(R u107 Z2415 107),Z3519⟩,⟨(R u70 Z674 70),(R u27 Z1546 27),Z2651,Z3782⟩,⟨(R (R Z921 u3 3) u17 17),(R Z1820 u44 44),Z2823,Z4043⟩,⟨(R u71 Z1153 71),(R (R Z2035 u8 8) u56 56),Z3293,(R u71 Z1153 71)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u106 106),Z1481,Z2471,Z3577⟩,⟨(R u71 Z723 71),(R Z1585 u91 91),Z2689,Z3833⟩,⟨Z992,(R u45 Z1869 45),(R Z2857 u120 120),Z4082⟩,⟨(R u57 Z1226 57),(R u107 (R u105 Z2209 105) 107),Z3319,(R u57 Z1226 57)⟩⟩,⟨⟨Z559,Z1500,Z2547,Z3641⟩,⟨Z772,Z1635,(R (R Z2748 u113 113) u125 125),Z3873⟩,⟨Z1045,(R u70 Z1941 70),(R Z3103 u123 123),Z4105⟩,⟨(R (R u27 Z1344 27) u59 59),(R (R u45 (R Z2301 u41 41) 45) u61 61),Z3375,(R (R u27 Z1344 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1390,(R (R Z2378 u106 106) u109 109),Z3469⟩,⟨(R u6 Z644 6),Z1528,(R Z2620 u59 59),Z3739⟩,⟨(R u81 Z875 81),(R (R (R Z1744 u66 66) u97 97) u106 106),(R Z2800 u120 120),Z4026⟩,⟨(R u7 Z1118 7),(R u71 Z1994 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1426 u91 91),(R u107 Z2427 107),Z3545⟩,⟨(R u7 Z688 7),(R u27 Z1552 27),Z2661,Z3787⟩,⟨(R u81 Z937 81),Z1829,(R Z2831 u56 56),Z4047⟩,⟨Z1163,(R (R Z2060 u72 72) u120 120),Z3300,Z1163⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z1485,Z2485,Z3591⟩,⟨(R u71 Z732 71),Z1608,(R Z2699 u120 120),Z3840⟩,⟨Z1002,(R (R (R Z1904 u69 69) u97 97) u109 109),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R Z4086 u56 56) u120 120)⟩,⟨Z1275,(R u107 Z2255 107),Z3327,Z1275⟩⟩,⟨⟨Z577,Z1508,(R Z2562 u58 58),Z3658⟩,⟨Z781,(R u1 Z1644 1),Z2758,Z3877⟩,⟨(R u6 Z1069 6),(R u70 Z1949 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z4109 u56 56) u120 120)⟩,⟨(R (R u27 Z1348 27) u59 59),(R u45 Z2331 45),Z3382,(R (R u27 Z1348 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1395,(R u45 Z2385 45),Z3491⟩,⟨(R u6 Z651 6),(R u27 Z1535 27),(R (R Z2641 u113 113) u123 123),Z3760⟩,⟨Z886,(R (R Z1768 u3 3) u43 43),Z2804,Z4030⟩,⟨(R u7 Z1129 7),(R u71 Z2002 71),Z3246,Z4159⟩⟩,⟨⟨(R u42 Z431 42),(R Z1450 u61 61),Z2450,Z3564⟩,⟨(R u7 Z700 7),Z1564,Z2675,Z3806⟩,⟨Z964,Z1847,Z2846,Z4055⟩,⟨(R (R Z1186 u8 8) u56 56),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3309,(R (R Z1186 u8 8) u56 56)⟩⟩,⟨⟨Z528,Z1490,(R u57 Z2493 57),Z3602⟩,⟨Z749,(R Z1613 u64 64),Z2704,Z3859⟩,⟨(R (R Z1025 u5 5) u17 17),(R u6 Z1918 6),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4094⟩,⟨(R Z1293 u58 58),(R u107 Z2259 107),Z3335,(R Z1293 u58 58)⟩⟩,⟨⟨(R u45 Z590 45),Z1512,Z2583,Z3689⟩,⟨(R u81 (R u65 Z821 65) 81),(R u42 Z1695 42),Z2762,Z3881⟩,⟨(R u6 Z1077 6),Z1958,(R (R Z3183 u58 58) u61 61),Z4141⟩,⟨(R u27 Z1378 27),(R u45 (R u42 Z2336 42) 45),Z3388,(R u27 Z1378 27)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1415,(R u45 Z2396 45),Z3510⟩,⟨(R u70 Z667 70),(R u27 Z1540 27),(R (R Z2646 u113 113) u123 123),Z3775⟩,⟨(R u27 Z903 27),(R (R Z1795 u67 67) u97 97),Z2818,Z4035⟩,⟨(R u71 Z1146 71),Z2011,(R (R Z3260 u123 123) u125 125),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R u42 Z440 42),(R (R Z1477 u89 89) u125 125),(R (R Z2460 u44 44) u64 64),Z3570⟩,⟨(R u71 Z714 71),Z1576,Z2682,Z3823⟩,⟨Z977,Z1852,(R Z2853 u120 120),(R (R Z4059 u56 56) u120 120)⟩,⟨(R (R Z1212 u72 72) u120 120),(R u107 (R u105 Z2197 105) 107),(R Z3315 u120 120),(R (R Z1212 u72 72) u120 120)⟩⟩,⟨⟨(R Z553 u44 44),Z1494,(R u57 Z2505 57),Z3615⟩,⟨Z758,Z1625,(R Z2722 u61 61),Z3863⟩,⟨(R u81 Z1037 81),(R u6 Z1925 6),(R (R Z3099 u122 122) u123 123),(R (R Z4098 u56 56) u120 120)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2269,Z3352,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z609,Z1517,(R (R Z2592 u113 113) u122 122),Z3708⟩,⟨Z845,(R u42 Z1704 42),(R Z2777 u56 56),Z3886⟩,⟨(R u70 Z1093 70),(R u7 Z1968 7),Z3204,Z4146⟩,⟨(R u27 Z1382 27),Z2343,Z3425,(R u27 Z1382 27)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1387,Z2371,Z3443⟩,⟨(R u6 Z638 6),Z1523,(R Z2616 u59 59),Z3733⟩,⟨(R (R Z868 u2 2) u17 17),Z1731,Z2788,Z4020⟩,⟨(R u70 Z1103 70),(R u7 Z1978 7),Z3211,Z4151⟩⟩,⟨⟨(R u1 Z370 1),Z1420,Z2416,Z3521⟩,⟨(R u70 Z676 70),(R u27 Z1547 27),Z2655,Z3783⟩,⟨(R u81 Z925 81),(R Z1823 u44 44),Z2824,(R (R Z4044 u56 56) u120 120)⟩,⟨(R u71 Z1155 71),Z2038,Z3294,(R u71 Z1155 71)⟩⟩,⟨⟨Z474,Z1482,Z2482,Z3578⟩,⟨(R u71 Z726 71),(R Z1586 u91 91),Z2693,Z3835⟩,⟨Z998,(R Z1875 u5 5),(R u57 Z2927 57),Z4083⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u107 (R u105 Z2211 105) 107),Z3320,(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨Z561,Z1502,Z2548,Z3651⟩,⟨Z775,Z1636,(R (R Z2751 u113 113) u125 125),Z3874⟩,⟨(R u81 Z1048 81),(R u70 Z1944 70),(R Z3104 u122 122),Z4106⟩,⟨(R (R u27 Z1345 27) u59 59),(R (R u45 (R Z2302 u41 41) 45) u61 61),Z3376,(R (R u27 Z1345 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1392,(R (R Z2380 u106 106) u109 109),Z3470⟩,⟨(R u6 Z647 6),Z1531,Z2626,Z3756⟩,⟨(R u81 Z876 81),Z1746,(R Z2801 u120 120),Z4027⟩,⟨(R u7 Z1120 7),(R u71 Z1997 71),(R (R Z3236 u59 59) u64 64),Z4156⟩⟩,⟨⟨Z421,Z1428,(R Z2432 u109 109),Z3546⟩,⟨(R u7 Z691 7),(R u27 Z1553 27),Z2662,Z3789⟩,⟨(R (R Z949 u67 67) u91 91),Z1831,Z2843,Z4049⟩,⟨Z1164,(R (R Z2061 u72 72) u120 120),Z3302,Z1164⟩⟩,⟨⟨(R u107 Z507 107),Z1486,Z2486,Z3593⟩,⟨Z735,(R Z1609 u64 64),Z2700,Z3841⟩,⟨Z1003,Z1905,(R (R (R Z3074 u58 58) u59 59) u64 64),Z4088⟩,⟨Z1277,(R u107 Z2256 107),Z3328,Z1277⟩⟩,⟨⟨Z578,Z1509,(R Z2563 u58 58),Z3661⟩,⟨Z784,(R u1 Z1647 1),Z2759,Z3878⟩,⟨(R u6 Z1071 6),(R u70 Z1950 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4111⟩,⟨Z1375,(R u45 Z2332 45),Z3384,Z1375⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1412,(R u45 Z2386 45),Z3500⟩,⟨(R u6 Z653 6),Z1536,(R (R Z2642 u113 113) u123 123),Z3762⟩,⟨Z889,(R u107 Z1777 107),(R Z2805 u120 120),Z4031⟩,⟨(R u7 Z1130 7),(R u71 Z2003 71),Z3247,Z4160⟩⟩,⟨⟨Z433,(R Z1451 u61 61),(R (R Z2456 u44 44) u64 64),Z3566⟩,⟨(R u7 Z701 7),Z1569,Z2676,Z3811⟩,⟨Z973,Z1849,Z2847,Z4056⟩,⟨(R (R Z1187 u8 8) u56 56),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R Z3311 u120 120),(R (R Z1187 u8 8) u56 56)⟩⟩,⟨⟨(R Z550 u44 44),Z1491,(R u57 Z2496 57),Z3603⟩,⟨Z751,Z1619,Z2706,Z3860⟩,⟨(R (R Z1027 u5 5) u17 17),(R u6 Z1921 6),Z3095,Z4095⟩,⟨(R Z1294 u58 58),Z2266,Z3337,(R Z1294 u58 58)⟩⟩,⟨⟨(R u45 Z596 45),Z1513,(R (R Z2588 u113 113) u122 122),Z3691⟩,⟨(R u81 (R u65 Z824 65) 81),(R u42 Z1698 42),Z2770,Z3882⟩,⟨Z1079,(R u7 Z1962 7),(R (R Z3184 u58 58) u64 64),Z4142⟩,⟨(R u27 Z1379 27),(R u42 Z2340 42),Z3390,(R u27 Z1379 27)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1416,(R u45 Z2398 45),Z3512⟩,⟨(R u70 Z668 70),(R u27 Z1541 27),Z2647,Z3776⟩,⟨Z905,Z1799,Z2819,Z4040⟩,⟨(R u71 Z1148 71),Z2016,(R Z3261 u125 125),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R Z442 u2 2),(R Z1478 u125 125),(R (R Z2461 u44 44) u64 64),Z3572⟩,⟨(R u71 Z717 71),(R Z1581 u91 91),Z2683,Z3824⟩,⟨Z979,(R u45 Z1854 45),(R Z2854 u120 120),Z4061⟩,⟨(R (R Z1213 u72 72) u120 120),(R u107 (R u105 Z2198 105) 107),(R Z3316 u120 120),(R (R Z1213 u72 72) u120 120)⟩⟩,⟨⟨Z554,Z1496,(R Z2511 u17 17),Z3616⟩,⟨(R Z760 u8 8),Z1629,(R Z2725 u61 61),Z3864⟩,⟨Z1039,(R u70 Z1935 70),(R (R Z3100 u122 122) u123 123),Z4099⟩,⟨(R (R Z1319 u89 89) u122 122),(R u45 Z2280 45),Z3353,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1518,Z2594,Z3710⟩,⟨Z856,Z1705,Z2784,Z4015⟩,⟨(R u70 Z1095 70),(R u7 Z1973 7),(R (R Z3205 u122 122) u125 125),Z4147⟩,⟨(R u27 Z1383 27),Z2345,Z3433,(R u27 Z1383 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
