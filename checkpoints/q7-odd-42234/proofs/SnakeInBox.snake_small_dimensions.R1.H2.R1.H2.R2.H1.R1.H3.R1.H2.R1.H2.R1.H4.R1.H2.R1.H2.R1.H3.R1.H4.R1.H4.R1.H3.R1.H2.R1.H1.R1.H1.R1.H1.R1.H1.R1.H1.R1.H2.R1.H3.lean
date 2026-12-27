import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2429189 : Store4 := (node (node (node (node (node (lf 286739) (lf 129204361715875) (lf 129207314784459) (lf 1067481769849749676)) (node (lf 1237015) (lf 12282388643) (lf 46734747664404) (lf 3326221)) (node (lf 6241361941) (lf 1531963) (lf 14832804045) (lf 125354526933016)) (node (lf 99517145063587) (lf 11953868503918762827842) (lf 1044961022799544484) (lf 99517145063587))) (node (node (lf 1417373) (lf 12684992683) (lf 13758980293) (lf 131407411994799)) (node (lf 100615985488019) (lf 103916265447573) (lf 51682885648406) (lf 3277089)) (node (lf 2080595991) (lf 846779546229620890) (lf 122610245099727) (lf 109963242962996)) (node (lf 56627600613411) (lf 1026937276964839618) (lf 9076843046387410583718) (lf 56627600613411))) (node (node (lf 5570224147) (lf 7449600047) (lf 7449862223) (lf 2023651)) (node (lf 101715631349911) (lf 105015777091735) (lf 119311441666201) (lf 3227973)) (node (lf 158331889238044) (lf 103915929829532) (lf 6778806307) (lf 116560715481146)) (node (lf 127005875364007) (lf 127007486189767) (lf 59930565173323) (lf 127005875364007))) (node (node (lf 46732801187861) (lf 97318457409704) (lf 5839167571) (lf 7382745150)) (node (lf 120407194837147) (lf 3825655861) (lf 122060556427418) (lf 3342687)) (node (lf 12013838499) (lf 6644342851) (lf 1876069) (lf 128656283091016)) (node (lf 6789194545579406164104) (lf 110514274869385) (lf 1941613) (lf 6789194545579406164104)))) (node (node (node (lf 1335443) (lf 1053937981860438178) (lf 129207314768067) (lf 61030076833839)) (node (lf 47830836387863) (lf 1482805) (lf 121510330671253) (lf 3260687)) (node (lf 12684861595) (lf 279256166205636634) (lf 6376087639) (lf 100066832859176)) (node (lf 125906229436579) (lf 117111478853827) (lf 61029808136231) (lf 125906229436579))) (node (node (lf 385055) (lf 12684992677) (lf 14832738501) (lf 1941737)) (node (lf 819742003801809042) (lf 846777897163571348) (lf 122609976533143) (lf 3309863)) (node (lf 6375596055) (lf 33539064504349) (lf 1827037) (lf 126455917625396)) (node (lf 56628540203047) (lf 56629748359235) (lf 128108608659657) (lf 56628540203047))) (node (node (lf 12013707411) (lf 16040468655) (lf 16040714443) (lf 16577781975)) (node (lf 7969822190145161576596) (lf 105015642841239) (lf 14564270233) (lf 3162443)) (node (lf 88521290514584) (lf 4228341791) (lf 7181459523) (lf 128655343566906)) (node (lf 1035927981531660455) (lf 127008023044291) (lf 495455339820105770) (lf 1035927981531660455))) (node (node (lf 99516071190675) (lf 3557187619) (lf 6107619411) (lf 3219847)) (node (lf 102815008776339) (lf 31339638497305) (lf 1810525) (lf 3309935)) (node (lf 1351717) (lf 15235326147) (lf 59380406698052) (lf 128657088397396)) (node (lf 8560118009301034123400) (lf 8560262142083443769540) (lf 7315742797) (lf 8560118009301034123400)))) (node (node (node (lf 40134926082057) (lf 4094009387) (lf 5167996997) (lf 7449927727)) (node (lf 10256632915856673923090) (lf 33538930286629) (lf 118761551593620) (lf 3227925)) (node (lf 12684861589) (lf 105016045559963) (lf 6376054863) (lf 116559507521576)) (node (lf 125906229502117) (lf 125908377182403) (lf 60480052314150) (lf 125906229502117))) (node (node (lf 1695919) (lf 3288719399) (lf 1695823) (lf 1908945)) (node (lf 13745439023113) (lf 1499191) (lf 1108007568621101206) (lf 3178801)) (node (lf 12819112095) (lf 4094074925) (lf 14832836769) (lf 109963377180726)) (node (lf 100616656707747) (lf 56630687883331) (lf 128108608430249) (lf 100616656707747))) (node (node (lf 801725406134829203) (lf 12819226791) (lf 8781650092566125297862) (lf 7315628093)) (node (lf 1269787) (lf 7010591510958326464662) (lf 423388948615282762) (lf 3178833)) (node (lf 3422855203) (lf 105015911309487) (lf 15369789635) (lf 1785946)) (node (lf 31338833174537) (lf 1035945575865442498) (lf 131407411962059) (lf 31338833174537))) (node (node (lf 117110136283283) (lf 3691405331) (lf 6107586579) (lf 3350935)) (node (lf 837756402579759250) (lf 101717107974313) (lf 6241820749) (lf 92369177608216)) (node (lf 29140078370853) (lf 1017924579749298371) (lf 128108474425541) (lf 126459138850916)) (node (lf 10994520702001000833058) (lf 8560262142083443753096) (lf 13429720636300764741676) (lf 10994520702001000833058)))) (node (node (node (lf 11275534473) (lf 7315234853) (lf 6241787981) (lf 16040943791)) (node (lf 118207768879251) (lf 252230719546621972) (lf 52232641470535) (lf 3162395)) (node (lf 1302559) (lf 105015911211163) (lf 14967070927) (lf 128654135607336)) (node (lf 1026919682631049378) (lf 125908377247941) (lf 135805726941383) (lf 1026919682631049378))) (node (node (lf 3422724115) (lf 4228243499) (lf 6375989323) (lf 811091)) (node (lf 252219172996694024) (lf 279253966913945638) (lf 119311441764553) (lf 3277119)) (node (lf 12819095703) (lf 103916399665309) (lf 1859683) (lf 126456051843126)) (node (lf 127005875314855) (lf 113812943986883) (lf 15638012073) (lf 127005875314855))) (node (node (lf 46732801122323) (lf 167129056133164) (lf 1712335) (lf 7449862207)) (node (lf 10404224882845128286226) (lf 9076653869361651826838) (lf 121510733373595) (lf 3277149)) (node (lf 3422904355) (lf 105015844126878) (lf 15504007331) (lf 116561655005256)) (node (lf 252227970163572744) (lf 43985364631560) (lf 1071986469458690218) (lf 252227970163572744))) (node (node (lf 117110136348821) (lf 12550840499) (lf 46734814781461) (lf 3195149)) (node (lf 4093878299) (lf 101717040857256) (lf 14832853197) (lf 1245208)) (node (lf 10773132750418941878306) (lf 46734412161093) (lf 128108474179749) (lf 10773132750418941878306)) (node (lf 102815948431523) (lf 120410416455883) (lf 130307900350669) (lf 102815948431523))))) (node (node (node (node (lf 548883) (lf 129205167055019) (lf 120410416439491) (lf 1957999)) (node (lf 30238247673875) (lf 12282388627) (lf 414377900465750036) (lf 3162383)) (node (lf 6241624093) (lf 34638710399019) (lf 14832803997) (lf 126454038577176)) (node (lf 125905424130211) (lf 11953940561512800755778) (lf 1062975421309026468) (lf 125905424130211))) (node (node (lf 1679517) (lf 15906218155) (lf 14832738507) (lf 1958125)) (node (lf 118208171532435) (lf 101716973625493) (lf 47834259308566) (lf 3178789)) (node (lf 4228112411) (lf 855786745484361882) (lf 122610245099679) (lf 116560312827956)) (node (lf 56628003282983) (lf 1026937276964864197) (lf 9076870068535266164902) (lf 56628003282983))) (node (node (lf 5570256915) (lf 11879702699) (lf 14027448519) (lf 2023603)) (node (lf 119309428007063) (lf 135802505339063) (lf 14564368585) (lf 3342661)) (node (lf 88521357631641) (lf 1564735) (lf 7181492323) (lf 117660227125306)) (node (lf 819750800968704162) (lf 127008023060679) (lf 59930565173291) (lf 819750800968704162))) (node (node (lf 10182836931263069331474) (lf 1466419) (lf 6107603027) (lf 3162371)) (node (lf 102814874558611) (lf 31339772715033) (lf 999920078253801626) (lf 3342701)) (node (lf 11476983971) (lf 5033746499) (lf 59930162520133) (lf 117661971955796)) (node (lf 8560118009301034123428) (lf 114912455614601) (lf 7315742821) (lf 8560118009301034123428)))) (node (node (node (lf 1597587) (lf 1053944578930204834) (lf 981897982156300482) (lf 7449960527)) (node (lf 47832447000599) (lf 33538661834789) (lf 120960776315076) (lf 3293455)) (node (lf 14832345243) (lf 279256166205571098) (lf 52232909938719) (lf 102265856147496)) (node (lf 99517413531813) (lf 125907571876035) (lf 60480052543558) (lf 99517413531813))) (node (node (lf 148439304618014) (lf 15906218149) (lf 15906480325) (lf 15906709681)) (node (lf 963857191877664914) (lf 828761849185206420) (lf 135804653068439) (lf 3162411)) (node (lf 6375858207) (lf 4094124085) (lf 1827033) (lf 128654940913716)) (node (lf 10846928735012546469922) (lf 47834058006599) (lf 128108608659625) (lf 10846928735012546469922))) (node (node (lf 10403111059) (lf 11745452199) (lf 14966972615) (lf 16577781943)) (node (lf 7969822186296669536392) (lf 105015642742935) (lf 977398781112287384) (lf 3195211)) (node (lf 1335331) (lf 4228309039) (lf 7181459491) (lf 1638472)) (node (lf 1035927981531652258) (lf 127008023109831) (lf 495455339819909162) (lf 1035927981531652258))) (node (node (lf 117108257235091) (lf 3557187603) (lf 5839151171) (lf 3227907)) (node (lf 120407194820755) (lf 3825639465) (lf 6241869909) (lf 3252619)) (node (lf 29139809902627) (lf 13624729795) (lf 59380406698020) (lf 125358687682646)) (node (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 7315742765) (lf 8560118009301034107016)))) (node (node (node (lf 145138219417609) (lf 7315234859) (lf 6241755211) (lf 13503516619794991923246)) (node (lf 10256777031044749778962) (lf 33538661720085) (lf 120960574849172) (lf 3277077)) (node (lf 14832345237) (lf 103916399648939) (lf 6376054815) (lf 117659019165736)) (node (lf 810742502202319010) (lf 117111747322053) (lf 495452590436827174) (lf 810742502202319010))) (node (node (lf 13825851550) (lf 4228259887) (lf 5436465223) (lf 1908913)) (node (lf 31337759301641) (lf 34638307680295) (lf 1108004270018969750) (lf 3211569)) (node (lf 10671579287) (lf 4094074909) (lf 1810641) (lf 116560447045686)) (node (lf 127004935774371) (lf 56630687948871) (lf 15638241481) (lf 127004935774371))) (node (node (lf 1220629) (lf 16040452263) (lf 184723389923404) (lf 884828)) (node (lf 50031738724379) (lf 9076653869361651925158) (lf 423388948615282714) (lf 3211601)) (node (lf 6644080675) (lf 105015911309471) (lf 15369789603) (lf 1867876)) (node (lf 252227970163589156) (lf 1646665) (lf 131407411765419) (lf 252227970163589156))) (node (node (lf 99516339658901) (lf 3959840803) (lf 1744981) (lf 3178761)) (node (lf 981871590655615122) (lf 101717107974297) (lf 6241820701) (lf 98966247473176)) (node (lf 55528357437477) (lf 1613893) (lf 130307497681093) (lf 128658162139236)) (node (lf 10994736874783114616866) (lf 1663051) (lf 15906726117) (lf 10994736874783114616866)))) (node (node (node (lf 13423018121) (lf 7315365933) (lf 6241755205) (lf 16040911055)) (node (lf 100615985504407) (lf 270245118056103956) (lf 47834326425623) (lf 3195163)) (node (lf 2214846487) (lf 855787295844221098) (lf 14967070879) (lf 100067638165556)) (node (lf 1026919682631073957) (lf 954875284611965122) (lf 9076870068535266394310) (lf 1026919682631073957))) (node (node (lf 5570207763) (lf 7449468971) (lf 7449731147) (lf 811059)) (node (lf 252219172996677640) (lf 279253966913945622) (lf 119311441764505) (lf 3309887)) (node (lf 14966579351) (lf 103916332548268) (lf 6913040483) (lf 128655075131446)) (node (lf 100617059360931) (lf 118210990497987) (lf 1049465172316979368) (lf 100617059360931))) (node (node (lf 29139004497941) (lf 11879702701) (lf 14027432137) (lf 901214)) (node (lf 10404368998033204142098) (lf 9076653868811560468630) (lf 122610245001371) (lf 3342685)) (node (lf 6644129827) (lf 105015575691422) (lf 15772442819) (lf 117661166649416)) (node (lf 128104447402149) (lf 43985364615176) (lf 1071986469458493610) (lf 128104447402149))) (node (node (lf 810733705035423890) (lf 12148170915) (lf 51132995510293) (lf 3244301)) (node (lf 6241361947) (lf 101717040857240) (lf 14832853149) (lf 109961363914776)) (node (lf 10773348923201055662114) (lf 55530505183301) (lf 130307497435301) (lf 10773348923201055662114)) (node (lf 129204227498147) (lf 129206509478091) (lf 130307900350637) (lf 129204227498147))))) (node (node (node (node (lf 548899) (lf 129205167022243) (lf 129206509461699) (lf 7449960551)) (node (lf 47830433718291) (lf 12550824099) (lf 50583239688212) (lf 3211535)) (node (lf 10805813403) (lf 33539064487963) (lf 995415378645057692) (lf 128653061865496)) (node (lf 99517413499043) (lf 11953940565911115702338) (lf 1062977070777794724) (lf 99517413499043))) (node (node (lf 1679533) (lf 11879686309) (lf 15906480331) (lf 1958121)) (node (lf 118209782145171) (lf 103915996881045) (lf 51682885550102) (lf 3227941)) (node (lf 6375596059) (lf 1548349) (lf 1004422578034032798) (lf 117659824472116)) (node (lf 56628540153895) (lf 1630279) (lf 9076870067985174806694) (lf 56628540153895))) (node (node (lf 10134659219) (lf 11879702695) (lf 13893198023) (lf 1859763)) (node (lf 6789122479188201341064) (lf 135802102669479) (lf 14564368537) (lf 3162439)) (node (lf 10805829785) (lf 4228341815) (lf 6913024067) (lf 125356808634426)) (node (lf 1035923583082487970) (lf 118211393151171) (lf 61030076801067) (lf 1035923583082487970))) (node (node (lf 10182981046451145187346) (lf 3691421747) (lf 5704933443) (lf 3187075)) (node (lf 120407060603027) (lf 3825655849) (lf 120960977551514) (lf 3162479)) (node (lf 15235080355) (lf 13356277955) (lf 59930162520101) (lf 125358553464916)) (node (lf 8560081976655523119240) (lf 128107668906181) (lf 59930565189709) (lf 8560081976655523119240)))) (node (node (node (lf 1597603) (lf 1417261) (lf 1053955576194228418) (lf 7449960495)) (node (lf 47832446984211) (lf 33538661834773) (lf 990910679573102740) (lf 3326223)) (node (lf 10805813397) (lf 270248416591036442) (lf 6376087631) (lf 1376296)) (node (lf 125905692598437) (lf 117111747289283) (lf 60480052543526) (lf 125905692598437))) (node (node (lf 1433759) (lf 15906349229) (lf 15906611405) (lf 1941713)) (node (lf 963870386419851410) (lf 846776247694688404) (lf 1108007568621101254) (lf 3195179)) (node (lf 10805829787) (lf 4094124077) (lf 1827025) (lf 102266795671606)) (node (lf 10847144912193109418018) (lf 56630151028807) (lf 15638257865) (lf 10847144912193109418018))) (node (node (lf 12013723795) (lf 12819226795) (lf 16040714439) (lf 16577650871)) (node (lf 7969822190145161576584) (lf 135802505322663) (lf 1794139) (lf 3293515)) (node (lf 2617548835) (lf 4228309023) (lf 15504023779) (lf 1736788)) (node (lf 1384489) (lf 963883583378350274) (lf 495454789460115498) (lf 1384489))) (node (node (lf 99516339626131) (lf 3959873587) (lf 5839151123) (lf 3260675)) (node (lf 120409073901723) (lf 3825639449) (lf 6241869901) (lf 3187075)) (node (lf 55528088969251) (lf 15235342531) (lf 55531914428452) (lf 126458199326806)) (node (lf 1400875) (lf 8560262138234951729288) (lf 7315693645) (lf 1400875)))) (node (node (node (lf 145140366901257) (lf 3288703013) (lf 7315497035) (lf 16040943847)) (node (lf 87421443301523) (lf 270246767524986916) (lf 990910679573102740) (lf 3227927)) (node (lf 14832607389) (lf 103916399648923) (lf 12913148743045081579550) (lf 125355600674856)) (node (lf 1026915284316102818) (lf 125907840344261) (lf 135805726957799) (lf 1026915284316102818))) (node (node (lf 1543675923) (lf 7449485359) (lf 6376005711) (lf 15638077617)) (node (lf 252219172996694036) (lf 34638307680279) (lf 1108007568553853078) (lf 3309873)) (node (lf 12819095707) (lf 11658617006051033448476) (lf 1777825) (lf 117659958689846)) (node (lf 100617059377319) (lf 12027664488512367419458) (lf 15638241449) (lf 100617059377319))) (node (node (lf 29138736029715) (lf 16040583343) (lf 114912858317001) (lf 884796)) (node (lf 50031738740763) (lf 9076653869361651925142) (lf 414381199000682522) (lf 3342673)) (node (lf 2886000675) (lf 105015844192430) (lf 15772475619) (lf 1884262)) (node (lf 252224121671548936) (lf 43985364631620) (lf 129207851638955) (lf 252224121671548936))) (node (node (lf 117108525703317) (lf 3959840787) (lf 51132995625029) (lf 3211529)) (node (lf 981886983952629915) (lf 101717107875993) (lf 12839352759550854397980) (lf 100065759117336)) (node (lf 55528894308389) (lf 46734143692867) (lf 125909316706469) (lf 128658296356966)) (node (lf 102816082665643) (lf 12175256455500821782594) (lf 15906726093) (lf 102816082665643)))) (node (node (node (lf 13423149193) (lf 11879686315) (lf 7315497029) (lf 16040911023)) (node (lf 118208171548823) (lf 270246767524872212) (lf 52232641372183) (lf 3277083)) (node (lf 4228128799) (lf 855787295844221082) (lf 14967038159) (lf 102266661453876)) (node (lf 1368103) (lf 1026932878649893058) (lf 9076870068535266394278) (lf 1368103))) (node (node (lf 1812127763) (lf 4228243495) (lf 6375989319) (lf 679987)) (node (lf 88520954929301) (lf 252231819058266134) (lf 14564384969) (lf 3350935)) (node (lf 14966841503) (lf 103916332548252) (lf 7181475939) (lf 1523770)) (node (lf 127005338427555) (lf 127007083520195) (lf 1925227) (lf 127005338427555))) (node (node (lf 46731190542357) (lf 11879702697) (lf 1712333) (lf 901182)) (node (lf 87421711769747) (lf 1515577) (lf 122060556427466) (lf 3277151)) (node (lf 11208532131) (lf 1597507) (lf 15772442787) (lf 125357748158536)) (node (lf 128105521160359) (lf 114912455614661) (lf 1062978719843958954) (lf 128105521160359))) (node (node (lf 954848893111279762) (lf 12148170899) (lf 50583239802948) (lf 3260685)) (node (lf 6241394717) (lf 101717040758936) (lf 121510733455565) (lf 116558433779736)) (node (lf 10773348927599370608674) (lf 55531042054213) (lf 1062977070778040516) (lf 10773348927599370608674)) (node (lf 129205167038635) (lf 120410282221763) (lf 15906676941) (lf 129205167038635))))) (node (node (node (node (lf 141841429446674) (lf 837765199746654370) (lf 129207314800843) (lf 61030076833871)) (node (lf 30238650343447) (lf 12550824083) (lf 119311307415701) (lf 3244303)) (node (lf 10537361557) (lf 279256166205636650) (lf 1826911) (lf 98967321215016)) (node (lf 125905692565667) (lf 112713432342723) (lf 1892455) (lf 125905692565667))) (node (node (lf 13691617436) (lf 12685025453) (lf 14027432133) (lf 16040927409)) (node (lf 118209782210711) (lf 846777897163571364) (lf 423386199232135190) (lf 3227943)) (node (lf 4228112407) (lf 33539064504365) (lf 14967087313) (lf 125356405981236)) (node (lf 56628540137507) (lf 47833655337027) (lf 15638257893) (lf 56628540137507))) (node (node (lf 10403094675) (lf 12819243183) (lf 14966972619) (lf 16510632114)) (node (lf 7969714099905612644488) (lf 135802102669463) (lf 119311307448473) (lf 3211591)) (node (lf 10805813401) (lf 4228341807) (lf 6913024035) (lf 126456320278586)) (node (lf 1035927981128999074) (lf 127007486173379) (lf 495455339820105802) (lf 1035927981128999074))) (node (node (lf 86321931657363) (lf 3959857203) (lf 5704933395) (lf 3195139)) (node (lf 120409073885339) (lf 3825655833) (lf 122060489179290) (lf 3285391)) (node (lf 8338730055520019054755) (lf 13624713411) (lf 55531981545509) (lf 126458065109076)) (node (lf 8560118005452542083208) (lf 128106595131529) (lf 59930565189677) (lf 8560118005452542083208)))) (node (node (node (lf 13020446866) (lf 3020251173) (lf 1679437) (lf 7449927759)) (node (lf 47832447049751) (lf 29140480991253) (lf 120960776315028) (lf 3178773)) (node (lf 12684894365) (lf 279255615845777434) (lf 6376087583) (lf 109962437656616)) (node (lf 125906229469349) (lf 125907840311491) (lf 56631426072614) (lf 125906229469349))) (node (node (lf 1695903) (lf 8707709976289488486564) (lf 8707854109071898132676) (lf 1941681)) (node (lf 1253401) (lf 846777897163456660) (lf 999917878962077846) (lf 3309867)) (node (lf 10805829783) (lf 4094124061) (lf 1810649) (lf 1490998)) (node (lf 96218610196643) (lf 56630687899719) (lf 15638257833) (lf 96218610196643))) (node (node (lf 12013756563) (lf 16040452267) (lf 16040845519) (lf 135805122822326)) (node (lf 7969822190145161560200) (lf 135801968320663) (lf 51133398278171) (lf 3342667)) (node (lf 2885984291) (lf 11732412989545260630046) (lf 15772459235) (lf 1753174)) (node (lf 22542605918217) (lf 1035941177416278210) (lf 130307900137643) (lf 22542605918217))) (node (node (lf 117108525670547) (lf 3691405347) (lf 6107586627) (lf 3293443)) (node (lf 120409073868947) (lf 3825541145) (lf 6241869853) (lf 3219847)) (node (lf 55528894275619) (lf 15235375299) (lf 59380406452260) (lf 128657222615126)) (node (lf 58827831894059) (lf 8560262142083443769480) (lf 7315693613) (lf 58827831894059)))) (node (node (node (lf 110512261243017) (lf 4094009381) (lf 5436448837) (lf 16040943823)) (node (lf 100615582834835) (lf 270246767524986900) (lf 1761367) (lf 3277079)) (node (lf 8117414157133615939732) (lf 103916399583387) (lf 14967070935) (lf 126455112319016)) (node (lf 1026919682362613922) (lf 125908377215173) (lf 131407143526599) (lf 1026919682362613922))) (node (node (lf 1812111379) (lf 3154468903) (lf 7449747535) (lf 1071986469257216176)) (node (lf 252215324504653832) (lf 34638307581975) (lf 14564384981) (lf 3277117)) (node (lf 14966579355) (lf 103916399665325) (lf 999920078052524192) (lf 125356540198966)) (node (lf 127005338443943) (lf 12027736550504854511682) (lf 128108474212521) (lf 127005338443943))) (node (node (lf 46730922074131) (lf 8781505959783715651750) (lf 14027448521) (lf 753724)) (node (lf 50031738707987) (lf 9076626847213796245654) (lf 423388398255423514) (lf 3178845)) (node (lf 3422871587) (lf 105015844192414) (lf 15504007363) (lf 1917034)) (node (lf 252227970163589128) (lf 40136872591368) (lf 1071986469458690250) (lf 252227970163589128))) (node (node (lf 117110136316053) (lf 12282405043) (lf 51132995624981) (lf 3178765)) (node (lf 1286173) (lf 101716973658265) (lf 14832853205) (lf 102264782405656)) (node (lf 55528894341157) (lf 55531042021443) (lf 130307766132933) (lf 55528894341157)) (node (lf 129204361732267) (lf 12175328513094859710530) (lf 15906726061) (lf 129204361732267)))) (node (node (node (lf 147339658756124) (lf 11611234469) (lf 7315628109) (lf 131407411994831)) (node (lf 118209782161559) (lf 103916265447589) (lf 51682885648454) (lf 3178785)) (node (lf 6375612447) (lf 855787295844155546) (lf 14967038111) (lf 1474612)) (node (lf 30239321546787) (lf 1026937276696404162) (lf 8781695141208057757862) (lf 30239321546787))) (node (node (lf 3422740499) (lf 7449468967) (lf 7449731143) (lf 6577340466)) (node (lf 101715094462613) (lf 279253966913847318) (lf 14564384921) (lf 3195205)) (node (lf 8191210140627843104918) (lf 103916332482716) (lf 6778806339) (lf 109963645616186)) (node (lf 127005875298467) (lf 118211393167559) (lf 61030211084331) (lf 127005875298467))) (node (node (lf 46732801155093) (lf 11879686313) (lf 1712329) (lf 770110)) (node (lf 102815008792731) (lf 31339772813337) (lf 999920078253801626) (lf 3318163)) (node (lf 11476967587) (lf 5033730115) (lf 8634112179769926238370) (lf 126457259802696)) (node (lf 128105521160357) (lf 128106595147973) (lf 1071985919098699946) (lf 128105521160357))) (node (node (lf 954862087519248530) (lf 12550856883) (lf 50583239802900) (lf 3293453)) (node (lf 4093878293) (lf 101716906541208) (lf 121510733455517) (lf 117657945423896)) (node (lf 95119098552483) (lf 55531042086981) (lf 1062977070778040484) (lf 95119098552483)) (node (lf 102816082649251) (lf 129206375243971) (lf 15906676909) (lf 102816082649251))))))
set_option maxRecDepth 524288 in
private def p2429189 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ec3424905888e21d2481c6150b352406175832784ce0c9a23cc2990c7211e42b648ff88ca119c331447188e219aa3bfc64d0efd23f604f84b091f711bc31f48f9834606843c348f78b0215f41158192864f0c9c0b8829491eb0d1415d48f386920d1c33c48ef8c8a0b52348c6910cf5036647780d88d2b1a5434348f186fe11f2477c69b0f0923b638682eb0e3d23ae47582e505d61c6a475c70705c21c22474c26d0571239e0fb85da91cb081444548e38e76178c39b48e185de00440ec48df8fce009c1cc858291bb093c129816691b7081445585d891b322ac2eb48d78062111c2ef86df040d23562d6859a91a7112c1e848258a862092467c8cf0e7923461a2872e919f231439748cd826e03c2465c8771193178c2b448c78a7a15a2462c3450cbd230e2ae827b0c8d230631286290bad22fe2ad86469023155c2cd480f85520abc13d81948f5f1244089848a8ddf029416a46ed8bb21bae2c186cd82be1b32373c2ab055208a40ca46df8bae088c2ef46cd843e064a365c1730f5d1af62ab88108d5b155c40743558c960d5200fc6bd003d00ae36f802a800f1b7c00346ab8dbe1b3233ec6e70cf919be373866e8cdb1b9c336466b8dd619aa352c6eb0d491a5637586948d231bac348468b8dde1b2a344c6ef0d591a0637686aa80571a2c015467d8d1200aa00fc681003d19ee33d801e8cdf19f400f40078cde001a336c66d000d19ae33580068b27150c2c9435585020d5245ec64b11792226325888890cb192c43248158ab220523d4c5550f5121d62108874917b09fc44448bb880e137245cc01707dd22de1a5865c819f005c06747ff8c921ffa3ecc6490fb1173e2e784e4916b192432348b383ea095a458c3950b0922be09b831c915b11a43b148ab8bea17dc01348a98202195a341c6830055229e1118208914b0ccc32b48a3848208fc15c48a18666195c44fc101052d19fe00f86df0cfd22762848469093d226e29d87649123224432d46678cce001a3f8c7f106351b0637586c08d7f1bbc35f4899843e0c6a44bc1a70a8e163244ac6050cb5224e102831a9123141c256488f8b1618e4251488d872a15f2445c323063604243cb47e78bfe1f9a362c6ed0d8922260dc82d2910f09b41a2830886af1e343974355837e0b6a16cc357005a0d52168c2d90c860b423edc64b0fb522161d784a491070d34289865e90571564325882a91030f34221844d0c6d21fe09e835890fb0aac153811100f921ee0c1857e90f3099c132872c90ef14ec29e87748d071bb4341487586ce1032372c6ed0dc921ce01580910d121b9c34b487184ce0a52437c5e30ca521b61be847c90d7150c302883890d317541914867809e03c2432c54d10b1218e13f864690c30d0c32e485f82ea0a6242ec1b30b39216e00881d490b309dc323485780220f5a42ac27d0c8d214e2a6818f0b56160215bc2b70b211a1e343802a90a30ebc251484f8b4e15f2426c4e90ca5212e2f0865290930cac32b4847864a195a422c279063920c61d2883090870be403b82fc908305d43d7483f8c06196a41ec5e10ad120ee02f8298907306942c648378aaa175a41ac08b094120ce230847c9063180c2c5482f88c211fa416c1bf0b4920ae0df85a0905314f42b548278c0a162a412c6050b190dee1bd85689047178c32a4821834a163a2f2c53d0bca0dfc2b446678dde199a33cc6790055207e2e685c9082a0fd23e2c05f0f8919de33b801e903b017c23f466586fa15a2331c6650cc5206e1d7849e9033017c14b46e98056184c34586df0dd11b2637686c8867b0d9c21083a086770cf4010833a902f013405448158c3a06f42ce47ff87961ffa409c4290735204632483c9101e166c25a861d0c36029c019480f801a0f24406c59b0b4218740e1480b88520e82404c54d0b0102ee00880ba900f0f042cd4805897612ca401c1af03cd2006301865c8fff186c2cd47fd80560d3c34486e70d711fee0c785b50afd1fe62a187f7875e162a3fac54f0c8d1f560c785b50dc3153c2f9857e886b10d43ea468d8dc219c601586710d191fce19583088fe319142ec47ef8c7a12023f6c365079d1fae307865a8fd3099414c47e78bfa009a3f2c5830fc7178432a47e1872e15f23efc53b0b151f7629d858e8fb706e42ce47d98786166a3ebc25100651f5621b865a8fa7145c25845938c0a164a3e8c5010f9f0e4c24546998dda1a623e6c13d06b51f2e32f84410cb91a1601580db0d0a1a6e377869a8f93127c21f865a8f8f0e6401347c588c212023e1c521080e139a3e0c38d09151efe283865a8f7b0f2425a47bb8a0e197a3dcc4f709c11ede1d6858a8f6b14ec2b646a78dd61a9a3d9c26706560a523d8c37d0ad91ebe29d856a8f5b16042bf842b0bfe009a3d5c5810afe10ac1cd47a5889a1e923d4c6150bbd1e9e29e85e30b8d1e9612a80328f470c5427047a18aa6191a3cfc08f011a1e223cec1690b051e6e07784e08f33069415c4791800e05dc3c847978bb2177c1168425884a009a33cc6850cd3007c33486788cc7198c00347958ab610242ee4793800e1e4600f86630dda19da3c7c6450c861df23c6c3450cb91e2e1e184ac8f13069c0d48787800e00ac33386ef0d091e16342802a8f070da41b385d68f030bd4066477f813e12ca3bec1b90b411dee0c785808ef31cbc3bbc2e10e3d) (ReplayFast.packedGroup 6 0x27fe2228a528ae715cc516415f82be27fa4bbc04b12ed29ce1f6844307e1201e403803294e30d144744a6f850a191a536c87509b929ae13c87f494d309dc326809f05e60b5a533c07705ee0aaa532c15f0329298e10285d894c301dc1564a5f83620b4a52ec2650579296e308865d047a295a4c3c32d130d296629d856894af14ec2c64a558bc614f4411856b064a05a41534a5386d60f3a431c64d10c5294623485091035223e1d7888e949f197c526c1270941292e2798656949313c41bc847c925311044944a4783120ab2522c6110cb9290e20484dc8efb16ac3be4a418c96218a43ec2ab008a21f23f7c2ed1032017c3f74a3f86da0f3a51ec2750c7d28ee02989c4915313b4329429d866622a414e4a39814a12d251bc5e30ad528d6275865294670da41d04a3181de1392517c369073928b61b48a0482d709a40b54a2b86e615f22d1c6410b4528a61778011016d289e3258646944b18442c8823d0cb9288e03b848e87a30fbc1e883f0944300ac35481aa943f1cb44358748943b0b5c4e682d4943708142ee4a1385560a9c0888a12943309e41538a17866e0ce40134a1584f6154c15582a70afe1604088842b142708b40134a11850a268e143800e89af080c18d82550bb112964b0849f094a183c31c846b08da268a238c42d022a009a237c46f08e1036626b84d1024603ec06c4a0f8b5e28360db859c86f717b41bd4a0b8aa2154c0074a0989ee20a2503c01f0dc617c2502c42b0739280e261892c9403142432d49ff843e081a4fec555116927ee1708265052927e632485a48f230dfc1bb879093ef155430a859e93eb128c21e84a082db05cc0b6879293e705bc134829893e3022c05a485f80be217a4f7c0a705a927b62aa8621135d27ae008890d13920f5a4f4c5af0fb5279e1be885693cb13bc32b49e38a1e197a4f0c1a30ff9016e199805b0539277e275847c93b711a44ed485f82ea217c31d87b093bb181432e49db8a1212824ecc43508a5275e339801293ab142432f49d389ba113c2eb49d18282047408f865e939f027c25f87d2939b09440e249cb84d618fa4e4c43308a526961be89a50cc9271e2758656938b118c275847e9387080c19149c18d4a05ea288c43d0b150eae28883ab093d26fe3058682937b10ec26b49bb869a0aec094865e937317b434289b78836194a043c34d010e0aea11dc23b12651ade1af83f4866b19bc35b8334936b12d425c83ce8833105c20c8832905f040c07f882e93670cac32a499f933e13824d8c34b114619724d7c2030bb1158e2b18652935b159c24049ab88f60a623ecc6150fb1158e31f856308f926a60ba856a934f14fc2a08662934b18e424049a38b1e022447c49a186fe0ddc3c9499f888e1392414c4b7091d05de0bb8828933b17ec2fc8026933706942a282bd011a19aa4ccc0770551265e01180210c0126561d883b30f0d264e07384e49323117c1f743d186ca0f424c7c31d04420c8a11bc23702aa07c2453c84506420934453498d831e15fa4c0c9810ad1262e31d82948f2305bc3c849038aaa240a4c4c331130f17bc32a49858a8209a431f49838cd225d24bec4b7091525de09980a892eb10f4095878492e70aec11e82bc8f8f123c24881150f8d249628687ea8db71b6c1a3834912e62492483c2eb120d1ece30a859c8db70cac17589070ea6212432a87b3064e0ca436d89750bc205a44bb87eb12f926061b9848a92ff0e64427497d92161d52107c14f041e07ca4bdc15302f525e618385bf0cb925de424832b0caa107c175832906920d1c479850d124a1b6a4bac4ed09de23ca4b9c4eb109125c6230871092df0f7c1b2839c92db13dc247468d8d1a14524b5c36b088a0f324b4c51f0a3a00ca4b3c37907a908c6339801483b307640ea823104b125962a1863e91fb12fc47e496380be12023c5c4bd0f1525862c58639093d257e1978656846b08d411f81d692bb086432a495b83ae075410a825892b317ac32a49578a8e06842c6495586ce10841ce49158c8224521d3c3a712a924c611981d682b7056c498495588d6127a4a9c75512a322543ab494f88c2127a4a6c2830502003a4a5c445081925064a084dc929317cc2be49478506191a4a2c2811287157432347a185021e824a0c13709c924e60088938927f07042d2489f820e011c03d432984ce0ca211dc267052e0c241838059024a08ea194c329113d05ae0b58298927b0cb432a8213060d24ee1a483470f0924e621a843f07b124de2f786ca91eb09b447a4935813e193416a4121824200f406d493389ea19bc36c46db883e13d436d8901003d1a463488064900b12ec4024091894a127c0208090900b193404f82d5100a0a04141848b06ca003a498c5c303e524be1cb8584925b0e5c245492b8722122a2e2c5c503e51f2628887c8925310fc24f49278a221faa492c2eb04ce0cac4248655120221c44888297083e05ac02c84770cee19ec335863f0d321a042a480db03e60c32491c53d0e551f662d687d8924311942338666923f058c103491d846a08fc0e9469588ce016423f40938576228c34a809291fb193447e491b86fa15ba48cc19d1049245e2ae891583f61762489c46109412446133832900c20a5a487c5c9082a1732484c54d0be62422486c01107b5242e2a689098b4e15fa483c17510e11a160ba856e8477)) (q (ReplayFast.packedGroup 6 0x2c9621484f707410b3613c8b7081e32c942bc80f116be0d9c166842909f6009c29484e706320c445674b37827a2cda2cac5950c8d2df632484ac96f71cdc1708726964b0b3427b8b2496d307f42ee4b25859a10a41d185ad01e22d7c1b3834306e62da427384fb06320c440138795164a2b3a5bcc45100652d7e16684f716bd2dde2da85b907392dd63248b739422191a58ac7750e322c5439d497792ee12ba5b8c285032d22ee13c88ba96bf0b345af880a96df20cc3a74b6d827200ca5b5c2e50f3103c60788b698a520b325b3c4fb004d2a3613d827d001d03c616680f115192d963b489dd0ecd2d8e089811505592a3616684f715192d3e1788b4e96c31d0c04586f6951b2a341668b5f8b66204a5aec847045d2cee1798b4e966f113c0194283827204d4007828300a12cce42a88c3001d2a4e195871e951b0b3427b8a8c951f12bc53b84e681e3002c1b380f0951b0b3429482cd067a202c00580f189ce042c09a80f0933f189c11748bb942e0ab2166ca8f1176267c1668a4311af1e6c00748bb951e267c46b857116762a3445d803291af0b344cf88d715262a3c54ec4dd09c2255459f8b3291af0cf459b8b5d0066137446b844f1466009454e4b5d84aa239c54e499f859a267c1a187bb16b5111e019844714612d6e3cd8b5109b9215e3b087190eea1dbc42b870496b327743a38267065625e44d94a1f8e8e287c3854b5788420d9c1cd4b55875e253a4cfca8f133d215e1d7885694db09dc43e82d6933f2d545368358906b267c3a188350ded2d560178875166d2d4e3ab89dd0ea92d461b3800e969f09dc1554a7994f21c721e2c4b707892a1e5438728969b2cfc58543c58c9a12c42568033014a0f140074b4b8c0a1d525a4cb0b167e25b2536c03114d92d1e1b283cc8097012c0554b4585ee0aa25a1c51900652cfe0238b349673008c012833e859b0b345498033167e2ce25a0c185045d2ce6166887516712cfe2ae8b3a967b07fc0b34b3b84aa09342ec4b3986861eec26e4b37827a04d42714b35820e03c2599c3e5091d1fce13387f2859b0b34598c031005e0d62597c64d09592cb62a1858c9073150c41c4b278ed220943b3499f8e8611843a044df801a002432684df01e2008c1cd83e507be12b2166c031050a267c18c8b270aa615e42da85a705992cae3b9876b0ee21d74594c3af104d2c9e547899f0622039c18c800d06860dcc26e83f9080e0e742d68ad1164b05a443b865d0ada2c8e3b986050ee12c861d7874a90ef21dc3b985430ee10b360b381c9059a191a58fc51909b92c76327864696370a9c15682f700f92c6629e856c962f15643234b1584ca1e62213c42707352c4e32484b29623009c20088d89517285c54547e18b661f82587c54d161b12cc258844b147d18260d186090b192c2e4cf887509c92c262498053052d2a0e0c08a82960f16d4556442d898610b2582c64505552bc62a681b315e12c0e2a6859b0b4a16ac0e14b018976288a57fc18b055d2ac603b8ab095fb15342d5859c885b15342d4842c95f706d41684af78a562bda57cc5b1077a1e3a57bc52909152bd604d82d095e70f24007477d8a9a1df2578c5ab0b412bbe1e485a495db186c30e803295d71a9433d4ae98812081a573c27705e22222572c3cb0065272613b82f115a90f6e1eb89c907b52b8e19282ae95c3009c1cc848a95bf15642ab800e90b70bbc42d4add8b3a07044034adb8a56123a221c44307992b662628a9f091d14d600e80cb0a6a031254dc51b15352b5e30c89bf84ba18da4b3c60d137d106620c896695ab06e432582d695a713ac26a4ad1804e2b3e3198629045d2b3627084dd01ce10040134acb85e209dc5094ac98df20b9e173872e8f270c3c185827304ea0cbc1968792840308040194ac7854e210c1564ac58cba1f2c3744ac38c2e2b0630c8032957b2af42ad8abf8aba003a55ec5d70bba093c30b80329577086c19a4ab988c218fa55bc46508ce1e2255ac5ad0c360f042cf4ab389fe13f40134ab18976124251bc53d146d2abe11582ac955b063c4c68581155710ac5094aa9904218ec15e4aa7822a0cfa552c22d04560aba529c64b05ae1684529859c915f04f44574aa38c8619142d0881104a6070a550c48f0926130c1ce4a9f8a02140c01342078bba175c1278206953b175c2ed855d049a081a216c397125a15f42c087af085a08ac0134405801a10141044a9b8802009c27d8a9981c2138254bc3cd001602aa53bc13314ed18b63168536952b04340a44a93827a2a32548c5a70b390f561be83d48db314f441185e310de18342b5837b0206085c33786690db21e1428784f4951f0d0c3dd4a8d826a1382545c0e706412a261df84ac950f181439540a38146003a04ac095001d2a1610e8260950706cc0f34a818382167253fc229063505660ac81f2894f144c32f8127094d10ee32f865b09a2090421d86e8919314f446447df875e1f7a53ec71d04da1c6a53dc423081929e63a281750e1529de02580f094eb04441a043ed87da0fbc21383a094a704e43d24a2d84a600ca465c0a70961206617688188bcf16f446541778bce05da377c2830ddd168e08380268b3f168c2cf497f8bfa25fa46bc44f11ad209e2a188268d5b19243564a0f8c3a283a377c64d0ddd286e2ae8a1a939f19344e7415b8426056a48fc24b123d) (ReplayFast.packedGroup 6 0xc8c10185d3001e082c223419b8046002407883130335108641f8b1086270a14449419b8266008c00480f10336191418d831d115e17540778abc833704cc011800901e2141c0cd84db13460c72166c313107e17620fcc4e5062e17720d7c285035d04ce26e842116ee04cc0118009159a07f427080ed09ba101c07881f906361fc4166899e83f31e6c3d18229001e157447288dd006504ce0048023159a07f42b885d90af2267c011800909ba101c27080ed159a07f42b885d9145a15e43cd87a303f2003a011c133153a04cc2b88579113200241428647004624144a08905050a238c28c81ba91c72e543274023850a238c0fc819d0045238e26e84e10842039c013489980122d6c482880b9462003a0cdc83f0bad04ce2d380090b5a2dc44aa8941026616bc518800f073a00940cd8519050a156459e81bd006507e60fc81668b47076c12b44878ff21d2a1cfc7ef0e0506be1028322826700240788279026606bc21484891566285c44c88ba835f04cc0d783e50012121c1cf852b16e1165632a855f8ea6178c3ab440f811622121cfc57903ff0e6445d41af8266123c038800901e2157c0d785ad12aa2dc44a0800f0a3218cc20741af891e157c0388a23073e25542dd801b16e2250428c800f04f2060401981ff035e097418d82a103c10e7e247807100f209e41c9839e8abf01c403c827907320e7e50b8027073e0c6a099c00904f203c409984291016285c2bc831b108a0ab407785a3073f07e40074133963a0e7c2d68132881f09e42ac8033037a07fc2ca8256837700cc0dd8b3c82672c741d0840f001203c45a68a3104f20dcc5ca8b51157a2e8c5c586410abe13740b287530a3204cc471874c82672e2416d82f302652e8e43b81690ada1d4a5c5c373001203c45a68a31163a0e842078b51157a2d445ca8a3104f21d4c26e8519001e00cc59e819d03762c9c471c74f08c221dc3a6874f171a1f242f3856911c61dd42f7888316df296c33c4b5181da146c2714b1d963a15e44854b3d967a00ca58ec00904f203c45a68a310af215c45ca84dd0a32146c007803303fe059c0dd8b1c969b09e4210833d142e15e418d8845117603bc2d181f916a104ce09980aa9617070416948cd919a2c2c43a8ac1805e2cfa011cb8b0ead002601180090b662b025a4c3a5104d2b0627b881291bf2a4c32b4867813600ca36ecb6f0e990d5e1ab873c8d7323e42c744df811623d21f3c7490e320f9c39d402391be00242d385b50046287c4688b52804700242d385b50b662b0446f80f10d722d3428b839b00462d5c32684df09c629dc43384b505b60f3c01881c48d73002456088df16922e8a28ac6050a86209c412865b047a10f4095867d0dba1ae428a834f0fee1c3c36d8720969316d42d385b306e613345d384c5169102fe16980bf05b52e9e42b8755104e209430289dd047a1d2c1d6865b025619f41d786dd0a292e962628a22974700242d985a711be2d5c26e8b9f8a0e254a5a6cb4d14112e5628b84dc970b1d2441287469583237c5604133827604cc2714ac1805e21d44a048df801215c45cf85791746274c56085d907be237c270852b091e2e1401948df97222e5446f4ba380122e7c1cc8ba18a361384312807a973f00242d9857116ae23025cec07515b1274e20389d287cf09b417283e6973709dc17882a697330ca44994b978ae2191a5c9cad905f92c7e2038b1e83e70c34184823903e52a4e549873c972303940074b8f95d605e25c6c481020211f241ac8350e592e16599840107be17640fb8b929667175c12785dc964b1d143c6873695b705fc0b34ad181d6003a025c033036a0b4c16d82f50095210e11082ac906f0cac18645d189660116022800e87cf0d143cc43df8aba08042ec4009964a00245bb85b908420e7c5b888cd15b5082e4a0840100f6146c270407b81c203ac5c24009841620dc2d683df07ce0f940048b8d15a2250419e85d1091e210c28d84e1020e011c53b812d095e03343278b3300f52b465c6820b106e0f945c7839315a2123a5c7c33d12812e361058ac3041620dc2d6800907ca03c45c78393091e23342038b970aba17545c68033038e009c12d8256971f0cf426e8a7d8a0e233a004c20b106e0f9407880090726123c53e862515a3146c5c84a7d841620dc1f2894d01e2002424788cd080e0e4c5608b8f172e0cec320855d0baa29f40cb8ad0972f17641008b93172b07dc0194b9380de009a5c7c07900e22e165c78026957f19345c28647014a2afa466c4dd16fe139241bc9550b76185441b400987420cf4011802509ba139409b88cd10ce29dc0048ac3040e176c320891f05b52e4627085a3008e2e3e48b800e971b008c1d0848f00df01bc0074a7d80460e84247807500f201bc17f8b8890f321e453e4b8b904a1d525c4c2d3001e06ec0194b87868a1cca5bfc137167d082e10585ad153b0dcc5bf420b953a2c940788373073a008c012820b0a0e2e065c0865e8417146443a851b0a0e2e1c2dd84e5119a00cc004825d036a082c41f8256970f192c2728a7710ce00cc0e082da970b19342594b8191c60d145c04b838c0a1e325c0cb810e89238e4718736970323243a448e38e76238c4634a9d964a137454e833c96ff1d5c2f3875296e325541ce842909b92a7626e8a9d005e21d25afc75310de1d5a228c51908a1))) (q (q (ReplayFast.packedGroup 6 0x16cc2da84990e2e1c643878605104e196c3fc83a50a0e0f9c38944998b661d5429a8757099a18142a18827104a2774304865b087a0d242b884990762259413a88f88ae30d2434645358e7e1d1c3a48605104e1fe432d83a50e86141c1f3c64d01e221621c3c289143e15c41c3875f0eea1ce413682e5068a26ec3c682b9127a259c0cf86a302fa0f9c4bc865487cf1dd439c878d04da15c417289bb12ce1ac43068345127a0cbc12c85350cee238432984f10e0613a45d28766870f0f9c4358605104e20944ee87310ff20eb41d483490e6a23e413a896508ce00ec020838714522ac437a45778aee00222b8c7170e322e0c38445358eea1ce42f4826d13761e34297c9670ced030605485b50b66133429a82b10a5e1cac06087288a5f14d415884cd0ae221244d9841f0a5e15e406087188af30cac36d890105d608ee32e865f0f960ca411d45718e7e1d1c3858749170a18145ac88270cb61fe41d2843d0752141c095874311f2193413584b512ca020404f803b14521bda29aca1f0a6a1cac394871b10d61c1a29ac5350a5f1c5c29787748a6b0f9c3028b590f1a1b6c384452f8db62d6228ac5cf064102a631480a889b71b342ec44a586a60d440194487942e0c72228cab30925111e4e786f888430e1427043fd89c2137407383fd004d0fce27483f309b90b36077879b131e0e12054c2cd0152153c2da8023088e160c0c885070a9e1eec1a1842101ce0ce442244478a9e1bac2ec86030f7d0b36054854f00460b342c18191073d0f962308850859b0b3405443a18c3226ba1cfcacd070b13e45b342cd8b6a008c166431594fe064a189c4070c2e175a166c54f0b061b342ec85dd0c06112430c865d068600cc0768315153502a605485b30b6a0c4c28382cd0ea90da627b848a859b196c32f87eb0c0a1d843b78719074e0ebc44282cd10350d8619889588627145c05442cd824e18e423686b88217064445d40f18c9a28e450540ab8d061ac412c40a9815211cc01184f70f721e6c26e848b092603b41f984c5096e02ac44f82790b6616d42b080f10eaa014c08587610ede1c6442b8705124e0ebc00884a507b2105c4ec86d10da61afc1c282ef016e04a4341836103eb18442c5410b84f2150c302882513ba17340ce834303da0b44150831a81e3193c1cd40c3908a0c841268208818314544ee40a9859a1e6c2d985b5004602a407880c104f20e6a060cb530686030413f810a81832d4c08580c1033a1d54412876f0626196422340c185a60b6c17f80c30182066a085cb5312a61d5432c810b090e1d5a078c79b0c82190c2c184dd09c2039c07886cd063e07d2054c2cd0f36008c5ca84e101ce02a413c83690737282c32343698c82160c078c1910312009c1fe800e81530b3427080ed01ce16cc5ca89ff0f3616d401180f1096a12b450584bf10c602a2078c6410c8619342c186cd063e0c6c1a180f0863f08a41a042cd8b660b3418f433d81de003a18fc74f0eae2d2c2438754859b008c2da84f909f6009c166831f074a1d5c4138754863f14bc256431584520c7a166c6410c86160c0c886cd045207d618d834316a503c6476865d150e2d2c58a4023859a03c40118429001216b41d140f18b4e00260118429059a002418a84fb067a0e8c1f2896f09d20dcc0788a8f0db903c6166802301e213a40fa40f1804610a4166800914660cf41d0831509f6009c1d1896f01e2218c00685b9038e18941b441f586e61b72085c7130eda1dbc41c8734801307d40048367062a008c166836509ce13a41b986dd021629dc29784ae83eb0b3401184290b662d5c18a839b09ce042c2b8802716d203b41b2800d0b6a15e427480f106e613341cf8863038e0da430186270cae0c941178755041a0d740f681f508a210c401944518cae1d5c2a18b2d121e17341fa86c9070e121407f8676870f1c440d2873286d3139c0768369070e22cc019439f859a15c42d98b57004610a418a839b09ce042c0138b690af213a41b9839f0c061d3c22888330ecd114622887f910661d62228c8330ed1111e5968591075e1d821cfc02308520c54273810b004e03b41b284e906d20e1c01981f516b90e1e22c845086d318d412d8b78862f08842ee43158a52008a167c64d10b10b3627b8022858b1484291803283f307e4463872a83f3231c342871880ff1c4c3b6886b0e69008e011836700fe13720cdc6310a6d01fe1b9802300fe0d9c4a08369033607e41b28b9f0a0e1464019861d1702082e325893e83f3141c2d3895280ff008c1b3836903362504272807f0b4e0dcc3a988c90ead065e0ba8a3680ff039c0788197062a0c5c03f8a9c826706d412b407f864a18cc3128507001a002c1b9838b072216d41c78b970a32285c019807f04ae145c0ce81c7058a04cc1678535164e0c4c412839e832f03c40cb82790636082c283837303f20e1c1c685170626179c3b8875d0ed62d543b241f9859a009a0cbc6330c4a03c40cb85b90a3200cc0fc8027071a141c28b83131696196a189c7610ed21dd45aa876e83f307d42d1822e832f082c00685bb032e0e1c0fc42cd83ea2d0a105c579071e07e628c8027006607d456741af8e5e0b94386419b9282274c599803282671ca4412872a8047066c0788009004604cc0fc8a1b09b606ba0fcc1f91016191426d886883f307e426d8507059a) (ReplayFast.packedGroup 6 0xf6c149822f062615ac4d9865505221d243a080610e8d0f6e10684cd07af0a2443b81cd16be0cec1cfc76707e61da219dc33b0cca1d7c1f98760867713cc1bf85e30ca21dd43b087490cee19ec2e68a5b0f621a04352820f02f209cc183432793ba08f41eb41df841a21dc0e684cd03be08bc14983130caa15ac2b481030516106c31f847512650c4e2f185ed0ca21d843b4837d09e61fbc33486750da6004c1ed42938e521cac39185cd13b908be43786570ec21da439587b106fa0a4c24241df860200842838279066e062c0ee84e90f362c6a0eec28910de194c32b87610ed217b40ee404f8c520e7c02781df0046141c22e8385004e0c9c283800f1532157418980ea83bf00342ad8ae883bb0df424280ff157503ae019861907bd013e01a8753073e141c01a80eb009d076e2ad840906e220c446c40eb804a13dc3dc8a4317422cfc550404f88a20e7c05c81dd04be008428385a309c22c7c53b80eb009e00cc56181f70bb2190419d822f03b6077c12b82d705b1168e2838a4304be0cec007817f03f608ba0eec507148607740078625122d07760c5825f09c22c7c02380eb00662b0c0fb85d9160a2d3c0ee82d904ad11461cf84e908a213a446f4451817211442ad8409118111460c5825f041a141c2668847045e07ec0fb800f08a2139c203803302321d543a68a5b0ca617b42d185cd0f95114613e8450873f18a41cf45358bc2194c2748acc8227044c013451586860c8a26cc2791516009a22ec45d0ba50b3619b825f05990e7e2838625073e141c0fe89170f2a17642ed864511ae13a426c884706410b360fe818b045d0a1e13c8a170a2903be0778287059a1f0c1918523040600ca1d9c55d050a23921b4c60f0766162a103c1fb168102e631480b9004600d41b485ba80f713845218207092601ec59a40b98eaa00d43a980b90e19114e3f588f30cbd114602382ac882f23cc15ac4f312bd02e605c84170a2e1d3429a853b0fd60ad432f4417806a105c2dd80b90e9a14d429d87eb0cbe114415ac2b50e9d114632f83430fd6117c30b83d3092e114c22888cf0e3e189e50b82790bab0c7418d80e70ba902e605c87548467247432e8233047a074a30bc5f50046174a05cc0b90e19114e25e864d0fa6029c56186290c9a2cbc2588149877e0eec0528452817300d42dd81490172105a29ac1a30c22295a223c41f0ad102e63a685cf14b624dc26685cd0cba1f2c30185350b4602e417282ef0e9e10d6223872e817314ec266843501721d3a2eac1fd004d02e608c853b0a0e12f4397864d139e2cbc3e986f9074a0efc1dd80a50b1e003c05c83df039e17842b545d38bea100427c842e8b9f17b44db8a5888a314ec1bf893702ea15dc2b686690cee19ec1bb86c708a223fc4e5866a8b9b14ec1bf8a5b0cb204ac2c5843d0b4714d43464579883a194a2bbc33314950da626183688ae30dcc41e8008869f087c53242b592262ae42308127007e127c15a802b132a1aec139834e882f105c3ab45358a2612ae3c2849d0cd110d60d28434893b13cc417865688a300140d083b50b1d0dfe1bf85ed0ad110d62c782bf093a04a43464417882e1d52210c4390d6d105e30281490cb60fce51b85e710de208c4138a5b13ba085c20d81031305052601a8752825b04b4082814880c3209c21e882502ee17944ee812b047a260c01587851222018435d89f3069e2484132863e87af10f4095868c858f21bc1f987a6856f2b2c59c8b9a84771d1c3028748840f01c4249410f812e003a072c073055d03062a2858a81530ebc15b888e806b15dc01a80c10be6153c2c18191015206241038401004e0e1c20485b304760b3c20b82770eda003c3b383d701ca01b40288081058e025c48982a90996141c08781150335105e0c881890e96153c2f98207059e09dc200802708120e1400780e500da014427080810a0e22143a7423b840e102411d864f07af2154007423b840e1004204823a870f01e4228432781ca138211dc027001e09f4072806d0c8e01442558420823f19c436a8386806b02a406085f30a9e0c4c2d985b50aee00d205cc129017100d62668035082e0f5c08f87170e520cac42489b30db60bac193841f0475047e158854f099a047c38787070e260cac4248267124e10d430185d903da12641868659127603ec442869b024110d61d7865d0fee16441a383490a8e288208fc54f023e10d224cc32b04ce0c1a21ac65d0db61c7a20bc54f0e7e1d1c3858743082e0ac408f8927075e223c32e865b0b2204a44f04417924e0ebc38e82eb10f21cb43cc89bb10420d2c34383d98a8e266a01ac4cd006a0f6438b87290e8e0cac13382eb139e1c0c40c884913660c9c20f8b9887b300d432684970a9e133420b8517139e10d41ec86030bae10244ff8a39096a029c229c3df001d10d638386f10656099c17682971032014c504871087b3197436d8721068e0d2436d86f300220f6432d44178a9e047c38e870b05d61cfc32d865d0256125c26689cf0dee00441f383d98d1a10d41d683d887cf068c498403587ae00d43a343d78a9e047c32e878d0e121b6c38d403590f223ac2a7870b0e3a1cb40d28799057a0d2c01a811f8c061bb201ac65b0b1a255c2c889750a8a199c01a879d053102e608f80b8870f0f5c1ec841708a5030606080a90b6616d42bb8561070e)) (q (ReplayFast.packedGroup 6 0x5bc0bb853d10de208c149828b066618fc33d846f126520561308243048e0c6a08ec54d1169046e08e811b0575202e0c8857e8ff316ac4c647f78e1a0bbc37c47f186d60f323f7c5ff0c6d1f4e2a685a70b351f0e06d814f06190e163a787550e9a118439787530e7a09b41c241c382c6070a3dfc53d0f351e7633d86770cd61e7404689728f73036c18647a58ab21b9a3d1c18f0b091bae13b86ea8f3f06e457e46eb81361baa3cec6830cc602344fa479b84ca2ae23ccc54d15211e5e2f9854f14551e5643a84248f171eb40c680268efb0b7457d88ec8d6f16c435b462f8c5e090c2ec45bb8b76139a3a4c1b70e8f005c0f2473985ea005c30b413384ba04ca38bc387155d1c4617d81e28b7711141b585ba891b131c24647038b62078a376c15f10851bae17982d483d7097c0c581ea8dcb154c0c3857e8dbb097c0f5822b0c6d1b6617b8aac8d8f15341c886131346191a35dc1b715f91ae61de83e88d6f06dc2cf45db84f222ec19b821f064115ce4aa85db12aa15cc2ef46a78c4228322cec6210bbd113e40a80328897112c227859a841308241914245849209142ce424f8496093c2ce46a386fa05d4387469783fa17dc2ec4681946e1a02342c5a10fae1e942ce468192361d8220dc3bd083516862d08a2d0b3519d622484450b3518d62a185c88c67190c3208203111518c611581988c4f153c0fe899d0bb9109631384250af918a6590874e8c4f1604115857c8c4b154442c461980be0a6a16fc2df1075185e12e81b503d1184e2a98a6e81230244190460b896212b404c83bb141629bc007460984ba07a22eac2851285174e3f3857c8b9b23d439e45bb89ce29ec27045a3831a16122b8c86b0ead0e8e21583a284e309c433545358bfa2232295c54f04f206240bc44d9804206443d6447984f2285c50c82a9032201cc01340238b06008c2bf4209931e0822060c3b1018111c632f865b0686180c1d941cb831e0ba40f581e7048a072a22ec54f1291114e17a8afa88a3132422f88b8888f118c56943fd8c960ff2061c279018510f60d28aa8886f09e44534281891223320ddc281037510862a1860888370034551407b804201ea20bc64b161510461338836881f19243c544058c822c3a1fec559105905ae175816a87e7157446d43db882210821ebc2890ef10f56325877c874f00c4202439f8a9a25fa1c3c22d08e10e1629d863e86f700dc0f9433b831e2e6a174c1891429041e174885e80fb011c083807c864f01143734319844a089c156431392e21c4a166cb870e810b1e302876e858b063c5a742938836111a148c1470a6d08863cb8221067d0a1e1958906846f190c15441df8c8601cc5a241db8132003a067c4c905ee01cc0a380ce8357014c5714179840a059a0a5c55d02cd03be2638a22817323fc51e866281630a141904091849a0c7203dc8ab0c32239a027c4790c7d0026027800912a5012e2f7856b042e195201ac28114bd0026077804f006a02e42dc80090eba1dc4025876b075e221404089610cbe1fac40d83a70c220d0c093811f0c7218f4236867d0d0e163c3358697033a1e7c0a680910e6e02c405982d105320bc439340098012013c07787550296196c30185bd0a7615c403d87eb0e3e0a4c39e407b89ee122c2498079115614ac03d404b89ee2e544aa804a801306ac077804f006a02e40a581790011012e27b897c801316e427b8009091612dc26287550cb6197c301853b0b9e1c7c4c4834309ee2c7c0a58473099a077c13f85d5064a195432b85e1126603dc01381db03fa263c5d085d90c82012a0efc6f90e9e103c3974009801225544c988aa82f30184559862709b2009c18c8387050e0022077c5bd009e00d405c85b902f208dc07781df0eba1d943a287270656099c40c8701118a2d5439b89cf0ed5077e2de82370b7a0a443f581df0e821c8c149c2670656173c42489870cbe24ec4798689020203ec14d816f03e5077e29d87eb06fa1ec42e786650cbe17bc0ef84170e390a4639f87590e42173c4c3857708a508de3af87710ece1ca44c485770cb6197c120822f0cee1b94309843f086e0f52117c37b0c722922077c5b9045e1d743b2865b0cbe180c1a183b316aa1dac077800f0ab6102436f85d70bbe080c1628534845f16e43a5874d0b9e14ec1be87b10cca086438f81df8aee05bc33b88ff0c7e0776147848082f300d43a98755035605e4027814b03ba009c07b87eb0cbe1d3429d85cf0cca17bc479873c83bb08343f5865f0e7a1d342e78416835702e42dc874a82f3013c32f83430c4e052e2fa802308b901862fb82cc809f00d405c85b9039a1334027887700c21dc4591875d0ee6209441389dd047a10f44ba83a902561a1c344868b0d4e207c0aa81ab068a08dc2f582110ca90186030804f017216e43ab84730a0e0b1c302860b0db21d7a030c04f006a02e42dc84cd00c21dc4591875d0ee6209441387f9064d018601a804f017216e42668061029621dc0e6839f02f20a241cf8877039a077451b882310de085c19d41dd873e21dc3b087b10cca08641eb414b809e00d443b80b90b7207341cf814b02f308bc0bc87610e5619944c4831282970e7c144830103ba13cc0a581798bc619941f9875e82970dfc28383850f361d843d88665043219ec352817902960ff4007406183be083443b81cd099a) (q (ReplayFast.packedGroup 6 0xcac32b81011366107c1338989130a19bc33f869d0d261abc1bd81f309d601623dcc94d0c8d01662bb832b0cae26cc133847700b218fc06d8123121d0d1e1a3834902b61ee2487c4990fe6243c0ad49498656195c27789b3083e099c4a48958841f083c24c49598d0a18fa4a4c4cf08de053c208468584322bac4a4444b88961a12487c02901b50a062aa890e8047014c14d8169004616142a78280929315944bd494784ee29a44e68934801316bc004494384ee1c0a433c54104e709cc31f44178c96105c43382d4928301ac24848eb8bd223aa49fc45b072a0fc249bc3731181106e13b841b1519061e0c38026926301dc3e34787894a0c6a044c089010a1e1a494c031168d248e00782a8924319142ac8557001e1e9248ec5291051245e2ab8559001d231e1be88c692232a34323490f8c2a1762483c33112ba262a44fc89f106d1f1e03181910f8e124415482ab87222a32031c2ab00c60aba1bdc06500020dea46ec24f150a18da031c64500c62a3240cc55311b905860b086468a1713bc33d44a184aa2db2228c4690a16022425040cb802e206422f84c908a20fc41b28069021e032a465c64d0a3e232a480c2f3133123ee03580ca91df0acc31f48eb8bd622544ee8983104d229627788a49113118c1be89de900716bc0dc859e8fd7051406645a195da1f5c2cf43e383722ad403885ad11122b5409c803315da091c30b86b707c618da01cc4eb00710f2e13788028133192458984ad013a02642d0436787920f2c32483668c1f144c52744298c8223ba1cec429073914463f5860f0a2123a652982d28eff12fc3bf48e785c209944dd48e58c1e1eda2b3c5671355049e093865e9173155445c48e39186003a46fc387058a0ba446ec551001d236e0b7804f1309235e53488fd036a25a2419c4f300ba11fa2bcc4f10af220ca468c5cf16dd00e601c89c4809f18e431e804e808b155c2ac8044919b028406e8050911b1314247892b00d51df64a68abe864f2a34193462f8efa1de2124c2490c5d109e13b84268d2309fc44640f384ee1a42038caf91299003e038800e81c7038c00740dd81ba003a074c0e9001d0296052800e80cf019c007406b80d6003a034c069001d0126024800e809b01340074047808e003a005c00b01e5232641c87508f03005c3c048c188fa1d3242ac855117e003a45cc64b128e251400746ef8c9a1bbc01a800e91670ba403682a89147253c3a64821918a20d2403c4610f911ae61c586b8887b00cc30f880687b318e432984750ad10b965788b02812f1904322854d0aa6025c50e40a985ca02a421e8821011e18e431d83d91252228c34348af80ee2cea04cc09915bd1a1609e8684914f2bb42cf483f8ea61d343a5837d107e15a213ec64504f609f2427c3c91021203612881c884fb09dc13e8af3101916762aa824d04161fc42ce46f18de20df44b147118e221c92389c7190e1e2ca4389405180a2003a355c9230e4d0286050800e87b710e40f886af0d5600ac28783da8a6b16cc29a41578a8e18fc0ab858e8e07155451340e585ee03921cdc38f004d025e04b839a8327154c0c94631844a0982221c54d109d109e03982f3055101b6036800e87bb0f742134199837216bc4448ad50272294c5768adf0ab2167c05280970c62110c00d86dd0332079a318c1b90b5e167c55a803304ba185c38183e30c6218da44cc2f515e904c6098812f05b5160e0178582912709e4190488f8bb211242ee488d86a2270a3c7c78f15a90d6e190831b026a0d6a16fc26505bd20262a68809155615fa058c205016121be30883470cb918862a288fa895305fc2548ada87d30ef41c483e884af00cc0de82010c42095a434c55707920c5e5be851d16260c5c5be485f953e2b8242cc12f0a6d215e03c8503091d065611581948b43112c2d048478b56211a2ccc5990c8d212632182a682cf06cc0b348478a9a2ab2416c08b13b5207e32581b90b5e1d1a3d9c96909691d6e1e088d48e8f15543d947118dfe1c4c3ad8763020e1daa371c7470e211b663a1826d0e691a461798934890f01e401343bb8992005c24340ad877602b214ac16f000227cc14a80ff0d211a5651a874c83970bdc00b85b7031e1b6417481cb101209f41c5800e8be3196c120865e8b83280439a458380620d6a2b1c4f10bd2194a1f3c011023d08c6261899081530694172858d0c760af415c81270a8a16444ab80a9011602344ca866304620f9a20ac4d5082a194a254c21d03c9121e22f85b907dd111e2d789f6815b130400b82f7013a0264056800e870f09dc5564367813a0264227800e862f1924254813b0b410a363218486822b0e1c08a855b08520d9c18b802680c70e4424983870b0500e623189c70ca611f410d80ff083a19dc337801f0d261b0c37184470072018c1468695105a18fa01cc0030072158c1c1444788c611f420e837d06ea17c434a8063007200dc31f85c1088d1a5623e841d0d2a207c3314843956a00ca41fc53d0ead20f6468873c857f23a45b082be907313ac3a641438136050c03980c4906f263c53a831c905f194c32b841501f22aea1d6c98b0f610ea61d483ad0f0d20b64d385490be1207e4c282690be2200e2a5863e87db19d420643eb877a0e2c1f540ad801a06041748803006602b41df83ec815b003c0568819830206c40f3428b946e) (ReplayFast.packedGroup 6 0x26a439541658aa2191a06fc5d901be175a099c20306a204ca02ec47d08fe01744d040718372192c038854d11d103a6431864d04fe059402880e900660d4416d81c1123a26d4258416584fe059425282da899f2df42678b1284a71914129478381aa0c2a137c26f0cf510160ed84048a5314a425645d58bae1e0c1ff87af004d05e62ae81788aeb09fc45f85d501490c461888050890f1534520444989ae17742ec835b08921e1a049c55d14c501063e5826d0082000404941ff903215d40ff41c58aa615343208487021e0bcc0e247498c7226b2387c6490b351c0e13f87028de308f43fe46db8696291236cc5eb065a195236bc1ef082517a634189d7023d172e26282f31261152615682a9031e2e4a06dc0db0b0114b6101854f111510e629686368843095459b408791ea021c041878887f709944d843a7825608f434642398842150c288886b13ba225409587fc81c7183c4b387850cb6197411c841281bf080c0fe80df00660fec1d380e2882717242e58549082610e42f483f48237046c0a046c98f821602336c217066916de29d851111a10e1e4b488fc839716dc0c78699070e072a0f8c14f03e1151e07f8334857b19b435042bb8a8e19aa0e7c7c90af219e20a9c265136218fc4838577057a0aec0a986ff0af2128c4c1891282a7099402f82df08fe02dc0e7815282f30a140bc46bf95da1e62165c2cb14a51a6e30a8636827704ec42c41e5802e07943a481b3006601ac3374455951a215220ac53b0fba07d4510429989da105214bc4c708a9054e27984f109020a6414b856702a60cc44e0867a878712f41e144b38a9a031430a88dc878719341e185ad105621a405284b28d33121c58246938b660e5c261845f0d1e0fc40c680188d1f130c54f892c8d1701cc24387ac8ceb11c44a945158e56017c38243b38cea1fc2129c5590aae01a43d241c984061452066c145013603320e3c1c70392203412983b288af1bc4387414b8362052a125c3810ad907161628a1c8387092c0e1415d82ba071213dc27b148d11561cb82710fc10fbe1e0845707dd079e00b82f508aa009c539838903ce06c408788fa83cf079c11281e888ab0e4c22a83f0819716e406543158d9a0c52342c05702d919be0a28095018d18664a680a5143917a636486768b8b09ec58b45c384ee24022cec2f715fd1606007848e80c701dc17b818f00c511061cc84408acb00843f782250f59142e03b82f309761f1a27ac5b505e2237a269c7ff15da2a0401944d18b6624ba267c13b102d12662ae85dc890f15442a9806888ef192c3cf420984fe08240194287831e0bc41438a18888317f42c2417182e20cc44fd443f942e024221ac103126508261a98208829708140a544118bd617a433b43f783b612c21ebc89b0ecd085610a80aa876b134c26888c5105d08661be87b10ad208645c743838456284a1bdca9f090e2a82054c3af01510d7e54f8828868f1d0c4a78740808309b43c688c5068a23d44d889bb0882024c0158041007a1abc31f8887061e08442e2432b8db226ea194ca8d11650a6e1e184c101310a1e2fe88b085030e444a642718aa615444a0426f84de09c2133c35f0d7e1a2c1c185e307ed084e598835904aa167206fc20503fa03a406f83ff004d083e016802f0f0e0d6a0c1c58106ca1eaa0bdc4f111e1038e0718026824701dc533818b15b1036e1c4848a818b17cc14040658a9e202a021c95703421f7421f83b4807715543ec402989861f42011c027153e1f3a004c7e70bfe2e72003c009039a001c2bb802880130cac32b828911da03140c140078656195c27489b30bc200ec1338301039a00a407d832909de0c2420882dd05da0f5c3a88343029e1be43a68009098a20143a7800700461d4a014c9b30656195c20f803b0432099c33786850d3a18fc021834900ca00a400087c280870cac32b803b09321fcc0a784cf005300ec4d982190656195c20f867f0d5e19ec352866f0d3a099c0bd882303e6010c06d80290246083a011c02312d9001e10c88230aca07cc31f86af08da11ac00341838652099c01d832b0cae26cc20f86850c7e086414b847700ca24ca062c03b136608641958657083e099c14386db05d61fcc14b8329140e060c23b868e80cb00ec4d982190656195c20f89490a15016606280c90992007201dc26706560a6c43889b30cae107c08080590ac200ec032866f140e1a7434982ed0c7e170c183830d024600dc1bd80da830726cc133863f0db6170c24c406584ce0cac14d8657020226cc109830d006e24f4091806509d6036c34d86190bd621c414482e111da0f5c23988c90eae10d440f893b0e9e249c3aa406584ce0cac14d89b304260c34068803b00b21784029887105120b84176863f11da14e4397874d0b6a15fc2be818307222534028810f0df100ee133832b0536195c08089b3083e21c423b803b00ca084c49e830d0246133c06d86990dae13d2032c03b08ee040420f866f0d26019202cc26706560a6c32b810110e2016423b803b068e019617680648d1f133c49943478656195c4d9841f04ce1a3c34986990cde084c49e830d0692133c06d4059865621c417682670c7e26cc2af85bd06560a6c32b8101083e21c41448059140e2dec109893d11da207c1868771006e151c2a2866d000e1a7434986af068e0dee4e3806480b3))))) (q (q (q (ReplayFast.packedGroup 6 0x3620edc64916fa12c41e4829103b519162ad83ff0bad18ee20084e507e70fcc0768ac28c6316bc0d9859e8c5f0c9c245462986a604fa2eec955145e17722e2c60306ad154e0888109064e124a25cc4e1064e2bda201c6490b890b4e169848e864f139448284e085a70c9c169848a83c3100c2a940f580ee0782074c2770c9a12e445f88e30efa02941df80e900a203d4258448d8d92009a1acc8bf11c60ab201ac277030200d20f0c393091900d60d8803505ae078409c824706b1189e0958a4c8c4b16d43d141e383c2078c2dc801a8c3f19142ae855b1245163620085dc87e7039c2a283f306791516204855b0bad0ea62ac885c8353225c0d485450cd506a644b858d0b1606a41d446078a9a181c26e8b570af90fde25f89690a3619241fb461d966600cc28c84dc8a4b101c29285aa89a7155430f84d28c33141c26e46178bae1a5c20080268c0f0f8c21884448adf15a42b78541042e2e3a033c0e70162045c033840909c917fe07084e08bf7101c26e45e98a9a1ffa2efc02701ce13822e8c3b30b7f1b7c1cd84dc8b570e6c2abc4070aa7145c26e451d90be01d41af451b897e21a2282c40109b9134e20385d689a3039c27244b38982280a1d8c3b10cc50f562a683d50b562d1c2be4479831e0bc453643cf91fa19340f384b71052232c49584ad152a0f3c22c8536889b147432681e7096e20a4245892b0fda1e842e84445867a138212ac24704aa10e2211caed13d216c401984590c6218da139c2f308f102e613980b880430094010850487db155c1e48370873713dc27c802685c7004417181d686d703b428c84e086130e6c19e421d843a096c1ad430781c2138a0f7c36b1295035628384e081a70c2418380d501a616fc0f786770cc2143434141ff8b6a07fa1e8c2a9055a063c17e427f872e138421183ec849f2844019844f049e0f42104c6ad0d7a146c269413d8b56153430e81b704ba167c31b813d0af9059612f87ee81e309fc32688630c2605940488209026e03c41cb83bf13fd10c62a9887a87c715441c8857c83ff063c3fd81ff0b090f4619e83228773219432686250bbd05960b2833c853716b414d41378a3612cc01940f5826e03d2193c4dd16fe1392169c90510ea2b0427042918ab22dd2129c5bf0f06259a128c5590aae09dc179810f15aa01c2126c5430c0e1eda0f3c2970d261a3c2ff84d0811b023433341e58fae1afa038c54d04a501162d6827702fe192c16b82d3156a0b0409c854d0aae0114019832705520d4459c807082ff192c2ac81bf11d101c6178881f00e20f8c552860080d70eec1e0801708be0fa412f81e5045605fc31b806b0cde2bb209ac4bd12d22a24019412994d2094407940018e3e04d43bc88ed05da1d5437c80010e9e093447e809f070e1d5c283862f0686181433040018ef223b409a87550e3e0bb437c85fb05d61ddc16e849702521d2c2dc80170776132422f83d1089a0ee446986dd0002228c0f38a9f0521000621886f907761114226845f0b7214242f4874d08c20002305c14709f214da2f4c4c903ce130414840018a261be426485fb104e128c3ab808100021e0429c814711b104a63bc88ed026a1d5438f82ed0df217ec17581290c7214440fa85e9024f144c09388848253206c42883ab025228942f440018b1e07d4510800110e517ee1d2877f077618a22eac74f15721d3216dc63905b5159e2ad85d4852b09a414a42ef8b4e0bba164c63b0acd037e04980de85830b04164427d8c8609f2172c6bb05c9050e1798142838b15440e245c98c921722292c0210c4d133626685248a0b1334282400b899a002a205c4cd081503d626680f489cb13943a844e189c21d42291cad10ea10cf619e87508a432e443a8440388061d4227ec4fd0ea113fe27f875081c303843a840e781ce1d42076c0ed0ea1146e29187508a33146c3a845178a321d4227dc5170ea113e627d875089ef13e43a844c189ee1d42203c4070ea112ce290875087f30fe43a8440988121d42200c4010ea10b6e31d82da8087001402143fb8982182a170c2e107f50bbe2f984b283cf131c0f340238986008a165c5b50f150b2616482ca81770bbc05d45df8c9a1862269c64b09a50a1e2d982868bb725344664267883a099a23bc2f3128d032e17980ca85cb11dc172443d8aaa10f21e2c0250bb50a164b483c4838b2a340e2414b850a052a1f7c5ad07dd17262ab8aee8b77153449045a98b521ae22d8c64b1501160630d875a87d716a41f544e78b721ce2210c5550d4d0b4617a82d083970bdc0e540658bf601921eec649109d0db62a687f8827b0d941ee40cd802e13240668420826b0b743bc88ed0e3e0bb437c82d10e9e06e4273809b113204f409a8343103e16bc1b6878e89cf0b743bc88ed03332bb40cc44218372005c21042d1813e0b4226ec4dd0ea1138e271875088a70d4c39e44218b62185c42142d18c9a06e456a82d10c8a25341e48aef084212d21cbc4e70ea10db64ea85bb0ea1093604f88fd0efe25a40da84530b02093412a8645129a0dac2ef41998b5e06e4325880315fa1f6c1b6864503310a5e14b8397098e1ebc3f345818c9a027c17a82d6894b15442a980a488ff1554387439d801e16041ce849087670ecc2cd42db8a7e15043ce42038b72005c26483d0817f09fc05f889e838321dc2e487190ee6) (ReplayFast.packedGroup 6 0x9062aa86150bb216b422f863704922a12119c64b0f7107d630a84d30a8a27b4049832b088900de3a980370e3e013c23981f5096e07e4105c28b0ead07e62d788690c921854481842107522b944b480a3096107d64c488a503ea194c3a784ed03ba11a450089d50c4e14ba0fac5e303b907c63a581730e9d07762c381ad8e9e067e234850914021f2430785f10dd100de01b8752832f11a40cb862713a900de38f804f033e161c239870d0ca613bc27689890cf61b0433f86b50d5219dc3348175135206b41198639134e239c3f48785006e14344de865a833f1c7c02784730b0e17bc2f688a50cf61b0433f86b50d521c340d682e10bde22942f6867f0d6a096433d86c10d5219a42f18175035a074c4fd88e7033e19443c2846f0a1a10ea0d6c175046609640e981ad000a0a542a088e10495076e2d6845f0d7901ae261845f0b5e005c03583f107262e740134199868a26ec349419782e6259c500417b820615ac1498217126505ce23489d51402183c1d582410dd105be23182ba824f03dc4528333115613ec32b83f30d59004e52d851113120ebc02d846b08da1f7431e812711a21a0c08f88f9114219cc1768012809f013c3a640d9930a296c4c485cf000e142445289d50cee234406c866306c6129a096c46b08da007c33b86c30cc60e040b7405b94b614444c4863f130a183c132826b132a2344251841510e605d4175805a8133039c45583f28113118452483e5075e15dc1768963010a0dd433180890cee241c0fa404f809e1d4a045c4fb097a117c033c537025a1382027c71f0002013c46d87550a7626242bb837f0cee23fc31f826b134207742b6404f8e9a1c7c02780af00ce12fc00380990e3e000402780670116001c0b984bf0c9202bc01c84fb01c6076c04085cd0e5905ce14d816d0e061cfc53c8a93075905b632486150b5e10841d483f680cf1c7c000806702da1dac39b85790f36020c403849d120e0b8433c416d80ce05b438f40678e3e022c00380670e061d12033c71f02e6022c003804f103e18540578039019a17844558655028e13e419280670e7e29e448d41738e3e022c050875302db26242bb816b8e9e041e2308579100e183c334878505c21cba066c5451171028632586150aaa23541de88b881171c7c02780af014212fc2af808b136602663a280390199022e027871f014212fc32480af011616bc04c83670072038e27d84b0819b13ec0ed40a18abe1c7c02780af01421dcc3b584610af2195419883330072201c334867701c62d7a050c55f0e3e013c05080cd08b60bd40dc81990caa22641a98a92819b157c34086a303f10286027808b00be116a045c757032e1c3202fc2f50199013e3a68753009e041c04580a100be1be20a9c40907d9017e2aa864900be1de44c4857713e6191c131883b0e9218fc23388ff0f2219dc2788484820f022c05081070ee61c0439b855f1366195451a833106662d7c2b182df11ce0b8433f867712ce1abc32d81f10825041e04580a1009e1de42af8655066628d427d840f02da1452045c0a10ef2013c32487270e461c6c04585550c2a00ec390822f020e16bc1ee8747033a2dcc538871c820f1c841be86f3092e161c38382bd121a27ac1d284330da21b4c4fc86c5033a0edc42d846502e62e34334408b8abe022c51a8721016f13ec20740a1809e02dc05087650516001c3b487030e8102861e180a1103e1c0c08380070e89041e003870b0dee041c39f40a187861d4c2af80a10e0a231c37d40a18abe0bb432a8331066614542b18b5f014219da05bc04f0786192424b85870e4e1c8c379872106fa08bc045881f0aaa185438382bd121a27ac1d284330da2082c1fe86c50f660edc1ae80a481171c9c2af86ab0cc9013e3a6871f009e1de4045871f009e1de42bb8989016e017c397826505be1d3c3a48ab8816f1bfc37a857901060b6c3cd408b8e021dac39b84610116054a050c05f13e623fc24082c90625013e3a680b70e3e207c00382ff009e18542aa864b0b5a23543a385b1077a06fc21e894d0142114c16a40b78e3e1d343a989890df21d3c3ab87c508c214f4189404f91da15dc02787150e021dac3ae805f0f8a1184307816b06ea02da027c57711da013c22b898902f61c440ba86770c1e1f241198682862718fc419826904d626820c9c57d03261612027c31302ea013a35ec4c307e107be0f784d082bb04a40ae8a688d7704dc2fd46b9922e22d2356c4e909c1114622887fc8bf717ec27080ed006514563b987610a2a2692353c7450e82199439f466b89ba13844ff8976857b1bcc38389e70e41050623188ac817725ac26e40b7802202ec05b8141010a0af2273c72d0e862d844ed42bb8c420aec31f428f84ee0bc442341778c2a05da13ec27d023905de324879882db139c0bb853d11b623fc31f826b134212041478b188087119c232867702da1b1447f87b10085179655b88ee89cf1794353437986f20dd4335438789ce0e1a353c1770ced1a4e4d88ac48d1f1da429e876488b71d343ab87530e9e1cbc3df871e885f193427d8863094a12c21cac45b072a10ba095c12b0de112b627d84ac8cd702e433b466788c21974307879b0de110be200842e8cc31a44019432b8a3200ca148c52109c1023e19580838a26023c489405580aa020c05a416f82de15b2001c00306c6)) (q (ReplayFast.packedGroup 6 0x2ec56184da81d7079c2d9845f070e0eec1df803302ca1d54075874c82cb17cc56b413d87ce00440d182350b21041e28187ac81db194c32b832f10de23aa05dc5b30dc1022622683ce80eb169c05d859e805f192c56e4009802602242d3854d00d6002403a851901da00bc1b583970982069a017c0ed0a3200bc009845f06d613dc27c839b0fce0e5c083801904820fac20641078b4e097c0c6869b10ea161203ac0090b4e2bb40838075098213e41cd87e7043a09140194075820e006c57680750b4e153409e803302ca16c417d818704b2070412180e709a2154c1d986430121070627084dd01ce1e520c3c1b70c1104f62d3854d08b2145c0e084e1073e039c2b28026820f2bb42d3854d08be082422f8aed0b4e1534083801907d614d412c8565004e039c268818709c1041e2168aed020e00cc09e86b70be61f9c2fe81ee820f2ad428b81e103661112004c5a70a9a0024083851901da09341b58397034f13e40d3424d828a03b428c802f0b4e117c26485a90c1614dc50887e709ee0e6c4c7835304061a6c2068396820f00242d38aed020e0874019816509f20e6c3f3824584b614cc31b416595da15342d380330b62059403a81c10486039c26883b312d6190c2cf85a103860c8a121c5a70a9a1f9c21c8255048a096c121864306820c6a10ec5a70a9a116428b81c1041315941cd4203844e08720e0c54d09c2137407381a796ae10920b2caed00ea169c0b28033036e04f445387e712d613e426841658b4e116428b81a702ca0e6a0d3c5a70c0e138407387e6820f2bb400485a70a9a117c26485a9020e14d42b282590736009c30584d1030f145c20641078992117c57685a70a9a1f6c1dd801707820fc401981b7027a09742bd86e280eb169c2a6864909f61ffc03a8209020e03b41b5827f09f218542f98616820f169c2a681e5049d01d62d380750a9a1ffc27d80b70c92283c01980ed06d60e5c27c839b16ae1f9c2d140758c92130425b86c7091500261cf84c1098a0024247890b111a01d40c340bd8c9212fc18b836701c5022638f806b060202f404481070eaa1d343a787570af2150c3028927157209a4135857706c2199c33b83b10b25041e3aa808900d60c0405e874d020e03ac0b5c2b102af1d2c3ab824d0255041e25e8013017a01ac044874d085e03ae4a985770e5e1d5c5a9826505c2158c1b089651306069c33b40898eaa004c03580eb017a149404c874d040605ac083874b0e9e1be41d78461100e055c044416b8aee17cc292854f074200cc28c80990b6a07042708233073608340b542038a4a1d3404c85b304060704083c2330aee1d3c386872f02e2041a119c691006614640a2809b0c51080e2d98525021a07063a786f90f2e1f12086c45f040503ae2f980990a9e13ec270839709f20e6c204861703fa284430188610645029e32684fb0aae13744ff8409096a029c07580a4817b004c035810d03ce08cc05e83010eaa1c4c11c875682671db4412876e821b02f4260836b0382153c2f98ac30c9e15145b940bd8982079c09984b7105213ec15d828b09ba043428e89ff0dca02f42574233898208cc14a87e701ce2e7c27042958b6a130414a83e3067a12e2119c1e709820a7415d81c104650aee2608133096e13ec335406b80d61c7a14ec009111a0a562da8430821b1f9c086862c8517130425b84fb111a19aa138c411115219da046c3cb0119096606286cd1211092e2758463103a00e20d3c8ff034e164a119c64f03d1082e27f802683eb20dc02841e98b6a17cc3fa83e31421074e2da87e7059610c420241c9897609c43d785d28257277444a812b10490706260817586d602642ab86608267193425b84c109f612b447e84dd011627fa096c967116e1a0a009c0130ea5049e26084dc817f1e240d486590571013e27e85f50c7500de20383968027004c027803708e602fc260871f000e0a2c39e875701b30dac04c84e109ca141c28b84090cbe00cc50881c8817f14ec288804b08e6016c38f873d0516036445287570e9e234408c850f11ce2b0c238872f02660a1201bc0370ea9016e02d8067865e279202dc9870a7614442e788d111e6278a009c71f00ce00dc027875500261c3425b85cf14b62624003817510821ed42f083730e7a049c2db86690232239c3598ac30e5e0964049864d03a60a140ce8351017e1242009c5cf131211cc3868175053a1d3c29d8013025a016a06cc53b08d218fc13580d8834311444ea4067806e013c23980670abe21dc4d4828b0e31019e2af80370e521cac3838a8714ae196c0e081a30342296436586550f4e197418183da806f1d4c119803700cd01ae003873c80cf16bc027871f09820a541b58aed00ce01ac2aa81f503f222ac2688407076625ac01985a10c6501ae02784730415019e02784c106d62bb42d7806b0986117c0338517006606dc12e86b704960bec0f483e115ed0a56027871f15260a542ca881f107a21e43dd84c109ba255458441f9896e07e214ac06b0986117c14a883d0f76019e2608066852b130c260881f05a5092e40f85af0986117c1f484c106d62bb432583a9067a18ba119c753006e08ca0cdc4ff0d7502f605e819a84671c7c02784730466194c4c486550e1a26e421a4233809e130423985e10abe17bc2f685550c2a07d42a28a93046621e432b88a11265) (ReplayFast.packedGroup 6 0x32429b806909d20ef42d4890316bd017e000804504ee192c22f85ad0986017c00c81db04620fbc0548a9f09120c6438b86470b2e18da054c001098609dc325845f0b5a010c2ac81bf089e04c409d853708960d52022c00103720bc4022405f800210b413b85ad00be01dc179817f0dcd02165d2800080cb2c1c000404180960cd201ec755000200f441e80410e7a1cbc1368b6b0e1a1f545a9403d8eaa00f404280650e7a1d5c41c80ec80cb000402084f503ce0192042c03d008215842de80850e7a1d3441c84630cae194c196832f140e0a6449280a910de035c182816f0d0d021600080410faa17cc2a787e100cb000401e892500821cf4037870d0e9602a4437864d0a1600ac37c86b5002204f44ad83a50b1212dc448403d8eaa00f441e8b53007a019432780410b8a03ac0004065807a20f45a9803d107a01042a785f3007f13ec24b8357119e1f2c30186110a8a17642eb868d0802101c08c8033040207dc1cd8291004d00f63aa8001020e0ac4042804100ca1f5402480fd015e1cf4437874f0e961d344938003075e0f9420c849d10e600ac3418677007e00f4357832d0baa02ee186815b0ca9019604281010eae254c49386050a8620944ee85130e9a030411e86710ac6127436788eb07ea171a024c00108be16cc2a785f301761174032857f0716009c0c4806d0b56176c01982490091041e020849701f604064a987570a8620944ee8511074d021600084c1174a01042598085020213d43ea883d0eaa0d5c4ee82c704761cec26f870482031d5407ec73d10de1d3c38686f90e96249c00183af07cd03ee2a7808a81d7153c2f980b98a8a244203ec07d09c1021625b84fb01d6021205ac0df02fa0762045c2cf00010216260866a80b700042608127081210041bd8aa10bee238c48a800e80831d4c3aa80410a76012c02d873d0e9e000c2db82b50e99016e000853b0a22296c02585cf00821cf402d80b90bc61d3c00187850b6e1a24197865709d2040407d80fd174a1be405a8085011618f424d81f3061a05543ee408b8a7618fc4338159132a0c2c2c58659093d010e00084c301b501063aa80430e7a125c020872f068a09b446289b10f96022a053c0df138e151c4e2408b93761a3202ec09d0226022c27c88aa80871d4c3aa81070b9e1cf402d80b90abe016c3a685cf0172178429d804b092e017408980a709d2195c386874b065e010c43641138c9a12f446584ad01c62b0c0a4405d800214ec178805d0e96029c1be87b109d212140b481ab0cad017632684bd0b72117c4658ad70269015e23184eb138a219c02b805c817314ec02586530caa2964197843506ee19dc1ec80b881d712dc26080eb091d021e000818b03022a7c24640418152016c4928737164a09b41a28a710082188404341078e7a041c3aa810f80b61d4a083c001096e13042458ba509f6049c045895481d713ec4658b3f09c1037e1448000818f0f1c08740bf89ee153c2fc84010a4a187205dc4f70bf20e52055c4fb073614142ef40a98692278a04ec4fb11f902360fe839a80d7153c431405586d6155c01940038a260d2432f40018002000a024c5f3158618da010c7550e9e1cbc3a580a90e1900263f388b1004d001e3ba876f0e761d840548718800701ac1808007009200842c38009000600be05781648007050401785090f92067c30789d50be2276c44e80030ffa02343c2402f82821c9437f876309d62072009caed005d001e02480130042169c2a6858700120e7c2168055000e02ac04e80f70fce1eb4013831f01760f8c10f802d14220d6a05dcaed085a0e7c2d3854d0fce1eb401383e30dca08942b28a11110211642d083148157004c010842d073e01242a6858700120b2c07b809d8e3e1d2c0f88361011309c40cb874e800f015441e80490012197c2848743000e1c9202ac013004210b402485a70a9a01543ed861b0c460f5202ac5a700a902062e08a010f1a1d0a02ac54d0c961e84323828111ed012600980210012012405f871e809b0d4c4f740498b4e19242a684b710d2012428f84b1025e028c0b085a70a9a242c083862c809304742d386490bd2113c57684b710d21534024804d06be20a425885270ac90086004802100aa01be3aa874f14a21d2a02ac00900261c7c0f380be80431c7c01080bf0011008638f875500de12dc46580210012015417c8925003a04643a5872f0e1a05c40d286db0156297417180810fd61be202ac06f096e232c010806b0012004c075805480431c7c00981e70b66117c0378009097a147c41c874d08c6207437c8145013a14dc25780210112005c1f0884b0325022649f8113018d01be38f8755011202ec0358009002602fc180806f012705ac08d406f896e17cc56180df01260d7c42f856700dd046e38685710e5d037e2a78ac30d2d02263aa80bb00d6002404480bf84961d32044c1870026022402ac0130b6a1be43a5872f04ca228431089250db6239c343867d0d42046c02a81a90f1202fc3018a5d0572254433a80810686153c2f981e901be0f8c32181f4811312dc32680890a02140c16584a51619061e00980af01d6059601c874c81d712fc2da829d03921404281839103a502ee38f8013001202ec07584eb08c6207437c40eb83ce1d3205dc7550026002407581e700d61d341808a350e1a178411c87570a9e))) (q (q (ReplayFast.packedGroup 6 0x1cbc1ee819d01ca0afa03ec00d003200ec01e85a7006217842218b57073600a430c88ce80770004006803d0b4e00c41cf802700f200ec0008655153e0c9443284930556152201dc001007a00341cf85a70062009c03c80f700fa17841f18a8d023a219441e8ad90a9200ec2738325010217ac129827080fb000401e800d0032169c018802d073e009c03c84ff09260e44060818904f6242c19287e280bf107c27586510ed21d0416687330bd609b4069402d8b4e00c430a80c51212117448f815f02ee24a42cf400d801a006401680578abe20fa016c057005a00342af8019007a161c32984ef0caa1d5c39e832d01121d2a02bc001007a100c006855f0032194c25b84e9091e288c1ce86b9079209dc267402d801a157c32a875716be1d4c239853d02f50036006802d0b7a077401e402d801a006401680470ea6261c3a680570071011e39f874111121d12021c75902e61d8a01dc03d0b0e067c27380430e6900b6000802d115617dc03c835e805b00f40fc8615000219242aa84031286176422a81c30b91007e283862c801b000400c803b005a00f402f80470bc222ac32a801f05b220f419284f90bee16f400682fd011e203c283807c801b000445584f90aae0e8c2aa814700e6045c06880a9001a10240ca87a906e2137415681ed074a141c131830f068d02a645580e1006618541e68521037a095c315859e803f000419280f7003e1cfc3a087450d4e1c2c213822f134a246c29f86850ded007e0008325065a1d2c3a9874d0e1a0df411789a51236007c02981690daa0abc4f582f30df1011e000805f007a00ec00c86150aaa134c2eb85d90a8a25ac1a78a8d016e070c2d28047015213845b1839b044207ec42482ad00d20bf2054c0b714f9011e0008545151a175c20085d90152009c11081fb008e0ab205bc03d0c2a033202fc001007a006401686150aaa192402f83a302a6244202fc00100be00f2054c54501c20f7c2904095800203cc53481bf0fae01a4141402d807a18540168a7d00b500ee000803d0c2a155400c881f0b5e0b6401d8095119e141c2e880a30bc222ac32a84f9064a13840ef8105099618b2051c6150b5e155426985d70bb215144b58631088e06dc48f803304be148c34d853309c102562d786150aaa192423f83dd141e0ea457281370146148c258813f0a62138201dc0010c2a00ec45585f700f213fc2498a050ae60d9448f84468077000401d86150aaa175c2ec854512d62a343188447001e06dc376891e811f006441a803d0b0e208432f865b0be21cc438486f5069224e4374405f8aaa02e2021c26d033100ee00086490c2a155401688c308aa17241ee84090b5e070c3d4402d92860002014c8650001006622f803d00be00a4021802d0bc2023c00c82fd0caa0c94329803b0eae02dc04a80a8816f00042d687e707d60ca201dc001005a178401e8029011e194c274805f0caa1cbc192804305fa20f42d6803b10720afc0ce88210e8e141c03e8236811f00b42f080290d2a000422f805f005200f4016829b099202dc2f0808f0fce16a40a3807309f21954192811704f6148205bc5e10d2a22ac53e860a805b000401e85ad0086106c0148241005a02542218373023a050441c88c0812b20e45af402d800200f4014802d00be010c17e80190482117c2d680b7011e153429a803107d60ba446780270736148406a402d807a010c12080290b5a0a6c01680d7006300042a684d8805b0004264803d0536010c120802908be16b406b854d0a6a110c48585a9004e0dcc0c480f5028200b427488c0805b00040a380690a6e00b4130863715da025406e80c9053e045a016c031005a133207ac39b01831484193408f8abe1d5c0608652808700a402185e1011e1d5c07a865281fb000422f84c903960bdc00b81eb07e210ac300408f8002010c014805f107a00f42c385bd007622ac06783570e5e0afc11f8ac51106023c3b14043800200a401e836d0086157c3ab8b5f01eb20e4054c03d005202dc06040a18002117c2d684c905ee005c1dd8a8307de0ef405080690cdd010e02f845f007a16b42c385bd00761a6c12f88cf0a0e06b41cd869b04be18542aa84d30bae028420085ff004d00a6000805f08be00f42d6842d09860fa45468029008602a44cb80f500320bf40ed83930706180207ac00101da08ac1168a6081db000454f80f5004d02a6000803d00be00a4021842d0abe117c2d684c307d22a3441e80ed00320bf40ed82310b760e4c05485990c6d02a6000845f0b5a130c1f48a8d0152000422f85ad09860fa4216837a81db117c2d680ed0c6e2bb40a2884d09861eec29b40ed800201dc22f85ad09860fa4546831915b102a61138225158d010e00084c310ae22ac1204029800200f422f85ad09860fa4546805f06ae180c0148a9f0316097c31b82230e2e245c0b3800e8053000422f85ad09860fa4546842d008615640d986310052122c1bd83e10951028657689bf0065017e000845f007a16b432583c3008a017c05480190142153417784d90a6a0fac0098581004e103407581411072194c2f08937088503ae1cd8519060d028601e805f0786028406bc55f16be20e43ab80c18caa040c39e832d0e9e1d340018461039e17c430686d68153000401e82770c96117c2d6825109920bcc009817f005a0514375809b10fe) (ReplayFast.packedGroup 6 0x2c1e9803d107200ea01ec8390ca61d4c32b85ed01be086c00183010e9a1d54397833508c61b6c49283b501fe03e4287848309aa099c3c2400b800200cc00d84c900ee00040018279091e13a454f85030a022d7c19b81fd06360d6c10783210b0601ec005840a8067006c001802f000222bc2e18229067203b200dc0050006006c01980370077194c5af85e1048100de00184e901b2008e2af86550abe1d4c01187568067000400180330057195c5af8325013200ac06c403381be000c18084e901b21d4c2af88770e9a0a4c32a804b09e60cd2006c65716be0c9404c8691001900ae04688928027000403b800304f20bcc2e186e7064a004c2ca402381be14f4329810300060c041498040803f0d4c375401b800201dc26380ef092213fc27e8389004e22ec0c2833d0789001600280af00720004001827902461d32002c01b000a000400180170abe09e409181cd0caa2d7c00c875301be13c432a81030ade0f64340837d06ee11ec3a482170e6209bc31f40198eca1a3c0bd4017800209e403080990736139402a8401087d001600180050abe006443b85b9002e132422f83f106e60eec1d285690ee22c8c2c54005800216e417b801703d6033c013801901560264002810c8037000400182790246073404e80cb003e006c00082f70b5e22f44e482510581006e06f855f0caa2d7c08188771656006c1bf856b009619941ec8b8f0ec21d7c0a88964803f000403080990b5608ca009c0010132004a00ec0010302052a009c2050162157450b85f50b1900360008003013221141a183530cbe00cc2838036800b13dc28b83f909c5000e000800d05ba000c00981af000a211c1b688530c862a341b2862305c90016000800d0026000c41e801d035e2b242d7801f00320b9c16e80050cbe141c02b80a30aaa1784455865500e60c9430a82370ba1007e0008123098a01dc3218a8d09220d944008810803b000400681af159200642d782dd0a3605b40118a8d108e015a00cc0010b5e033c05088ab01f9004e0008003001a0b7432582770032007c3fb82510056169c01882e90026007401d841703ca0b040a2814300b21f9c0138069071e110a01dc0010b4e0ba413b864b0c362cc43e980c705a9004e00085a705d2094422f84c9002616a40a2809b00d20322015c001001a0b740018019003e1fdc01e8251015e09dc325802b003a001402b86150076105c10981450136050c16b8059115606fc2a280688077145c20385be8057000412882770c960b742d684c90b02004c0bf8417028a026c1a180c900d20ef4400859a803f000413b85af008a06e457389c91662294c09c85a104a22a5a00cc00104ee000c00682dd00321fdc49a8129166221fc04f864b0f7a025200cc001008a2b9c4e4801916621282002c0030b0e011c03380390ec61d643b28043032e261c13840038002003416e8003035e2b2441e8005003e0e142da87d5031e1a643bd84d90f5a1d5c34582af02122a9c32f83270a1227743b6401f80022b240d7812300c601dc2628a8d174a2b64248859d06e6045432e87570bce2c8a002c001001a2b240d782dd097e00142da818f0d32263426c868b055e1eb45538147003e197a002c001001a06bc5648023097e0734173873d0eaa1d4c3a6872f0a7609b401c80050c7e0eec2dc80ad07b22d4c07185e10c8200fa011c001097e048c5808ab10c862a341b285288007003401187f700761d3c01e800d0eaa249c16e87f700b6025c05782b10e7a1d34386886f000600e4230849d005619f43c286af0d3a01743a583af07ca292408f8873024219a40e88275065a02ec2c7405d800216cc22f84c90a6a012426c8953004e141c305405b8eaa249c39e87530e9a261c43780030b9e12aa01ec00100ee170c457822915b100ee000864d0252027c25f89690961008e011803b007a1d540008277001a0b7402d80650faa063c3208757123229b202dc73d0ea61d3c3a68987000612742db403d8002008c0e6800d05ba032c01e800104ee0714032403d800a1d5201dc001004609dc00682dd11ae193401d85b500ca0cec0c782c508f215442528b39056e04440da86ef0f66009c3128b31147e0f840f5403b8eaa008c01d8755039a00f4002c74b01be1cf43a9874d0a761ec41178987056a23942db821911e600140a7865f024a1e4a01ec64d00ba12f43ab8b490959008e000875509ea008c01dc10f0e79008e000800d05ba00ec27a827702461304011874b0002003416e873d0ea61d3c37c886f0006295449383af0fbe047c3ab86030166016c28388848047000413b81230986036c42b81b10302008c12f81e28077000413b8123096e232c42b8087054e0cfc12f81e3036206d4142403580721d9c3b18a510eb100b628b832a80370f5c0bd40198002192c17881b913920b442e4801b006a0292006c03b00ea1a54000803d0032003401d85a7005a01d42f0836d08860dcc03e805f118209f40a0407d807a00a40064075801a006401d803d0b4e00c42a6807d073619540408089017a00a43978357119e180c2838075033a29c439e40898caa194c081803d0032003401687570ac21cf436c874b0e1a1be43a6801109e219a433d86b30da61a944f580b508ea152c1bc408180020c942d380310a9a0a3c1b68853031e20f43f38b570f56060c0758aed114e)) (q (ReplayFast.packedGroup 6 0x104434f865513a20c9401289f08003000c2438005000600842d38001073e00c417e803b004e00d4015400b8012001c00580890031002e00280030052002c17e8013017e0e6c01d802701ce005a005c0290042003402b85f9133a00ec07380410036024400540078022001c0118007001e0ac400183010eaa1d5c3a789270255001e00780090006001c008800f0012007400a8048801f0044004800f08e600240018015003e008a012c05300e9008e3aa875716a61cbc2a188250a220d342f2401f8c9a008443186130aa2129419e805100ba1f9c00f8077005e03c200fc0610102204c193400f800a000c01080fb001e271c1928a3b00e900463a680030012000400881e7003d004e0128013006d007e001830101261d52000c00d0b6a000422087e7006a00fa008c74d002200242a785f30fc20076001806f001d0046004854f0be601c400280030eaa1c3437c874d0fc2019c035874b124a1cbc008801d0db606940eb821503a9005e0108091005a1382005c5fb09ca1f3420080548013008c00b804d0012000c2aa86150d2e002a00bc0170006008400489fd003316f40ee40178006005c019400980121d4c43b855f00060c04329865500960a4c08180448013002400c801f000a000c18080150dfa1d941eb87670ec60da452d882d0341007e001800f81320364007839a803300240268003013202ac007c01f03fa0162004c0030012006400780338042013c04c803b00b20c741a7803d00660b0c03e4019800600240108067096e016c455806d038e01a427488290916010c2ae8179040a0e8400c835a80db000c010864d128a01fc45f807280d3002400282fd0006008432986570bc20c9403d84d706b60d3c01e40678042013c04c803b0122016435d81fd0415010e0368069004e07f42ee400980ce0024021874c80cf005c004804d802a1d32021c8770abe000c180865516be13cc2788042802b13ac00a86528087011402582110ee21dcc5918634802b118c27580030602195c23e821b083a029a004c01500120734021887708e6194c32a81030ea60a4c025856b009a05340a8863f02f611a40994043802a003c00b40158012005443b8753096e194c2748980802b00240e68003011619543a9865309de13b4274808506e625f2004c08d0012003e00286f90e9e20b4002800306021be43a9874f0eaa249452d81a0801302343aa80030abe010c001855f0012178401087530e5e24942f7853b003a234407b84ef004e195c19284b706be021c01980030042005403e864108920814007838d07fe19144188370803b143c1a6865e80130084004801d10c619342ba855b00f60b540338310811b157c00bc0170005022e0108043009e026401d80270122066a044c00300420472042c0df0add00060ff800081031894000407f81d2000203ec359000101ee30f800080f30cec00040778772000203ac3d1000101ce1ce800080e31f54000406d8d920002034c0db0001019e471800080c7211c0004061850e000202fc819000101760368000801f003c000405b90ae000202cc8930001015e1b6800080ab0a34000404d81be2e3a023c2c50001011606f833480870184000404196c6000201fc8bb000100f656380008077285c000403990fa000201bca19000100d603c800080670a9c000402f85420002015c2a90001008613c8000803f0cdc0004019854a000200ac2a30001004e0c88000801b063c000400985e20002003c64f003500160018005015e00340038165000200242a685a709b209e403b839f142e1522004c0010b4e153413c82f304e6192c40485fd003e108a003c001001a00240018279000a004c00a802f0032193c010800712a6142403f4021800209e42a781c70a56215200cc001097e01dc558851d0732042a00ac001001a00240018279000a004c05782f3038a09cc2e585fd006a11dc0ae8a690c9a24d402681bb02c60d0c447803916c9003600080090006001400a854d0b4e136400c890b08860624006839b16ae036419384d10611006600085f30fce0ce4073807304f610da00ac0010012000c13c80050026005400c8020803729ac00040198002000c1588273017e000c18081570ea90056000800304f200140098015003219743018b530a9e1a5c055401980060d0c3aa811b000209e404c898f0155005600081c50115004e00082f7031e1a6403240098012001414b802e80170e6c06c4009800200140e580030016117c26485b304f2004c32e865f0c06141c30587e70c6e080c1308247102a009c004852d053e14d40388b528027000400281cb052e000c00581af0e9a00643a7849d0e5e020c40384610e1a0f4c057834b0d06073c33986b1041a00541cd895b01b20acc00985390ba90066000845f099216cc27d860b07f6190429a84d9004d004e00085b30a6a136450b802701ce01cc13d80c2801700040e2853504e50016002802f0002000c01b802a800b00040058005000601dc2628085000209e42748a9f16be0cdc38b831903fa081c1ad8449073a0dbc03d400d800213045d2400580160014006802f00020bcc001827900ee131445785c30dce0d3c1148325142e2a7c24a8955085612642ca400d800a002c0098003001a13a40ba855f0caa040c00c84f10ea6037c00183010cda1a02006c00d0005002e002801b0066) (q (ReplayFast.packedGroup 2 0xc010800105ba001c03187f6800f001c000875500120b740018021000a1fdc00680391592019403884290eae0d0c4ee400780020b74004800500061fdc564800d008e01e401b805f064a0e643f24001800e002c00480010012000c010811d0052001400180210e9a1cbc3ab86f90e9e201c24e8083025a) (ReplayFast.packedGroup 0 0x9000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2429189 : (runProg 6 (evenMask 217) (s2429189,get4 s2429189 0) p2429189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h32 h44 h52 h58 h59 h61 h105 h112 h120 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u120 (R u112 Z3298 112) 120) 128)
  have u126 := (R u128 (R u120 (R u112 Z3304 112) 120) 128)
  have u124 := (R u128 (R u120 (R u112 Z3307 112) 120) 128)
  have u96 := (R u128 (R u120 (R u112 Z3310 112) 120) 128)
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u60 := (R (R (R Z4099 u32 32) u96 96) u124 124)
  have u62 := (R (R (R Z4100 u32 32) u96 96) u126 126)
  have u63 := (R (R (R Z4101 u32 32) u96 96) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2429189 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1043,Z1886,(R Z2804 u126 126)⟩,⟨Z474,(R u121 Z1257 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3380⟩,⟨(R u6 Z651 6),Z1428,(R u112 Z2366 112),Z4025⟩,⟨Z873,(R Z1715 u2 2),(R Z2591 u122 122),Z873⟩⟩,⟨⟨(R u70 Z277 70),(R u70 Z1091 70),(R u70 Z1938 70),Z2845⟩,⟨Z512,Z1307,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3472⟩,⟨(R u7 Z697 7),(R Z1479 u125 125),Z2419,Z4051⟩,⟨Z902,(R Z1744 u66 66),Z2644,Z902⟩⟩,⟨⟨(R u1 Z383 1),(R u7 Z1130 7),(R u7 Z1978 7),(R u121 Z2936 121)⟩,⟨Z559,Z1354,Z2258,Z3635⟩,⟨(R (R (R Z763 u8 8) u32 32) u48 48),(R (R Z1533 u96 96) u126 126),(R u57 Z2497 57),Z4079⟩,⟨Z942,Z1778,Z2706,Z942⟩⟩,⟨⟨Z440,(R (R Z1210 u72 72) u96 96),(R u57 Z2067 57),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨Z610,(R u60 Z1379 60),(R (R Z2325 u105 105) u125 125),Z3757⟩,⟨(R u65 Z826 65),(R u1 Z1650 1),Z2541,Z4108⟩,⟨Z998,Z1829,Z2753,Z998⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1053 u69 69),Z1895,Z2819⟩,⟨Z481,Z1269,Z2161,Z3386⟩,⟨(R u70 Z667 70),(R (R Z1451 u61 61) u157 157),(R u63 Z2394 63),Z4033⟩,⟨Z880,Z1721,Z2613,Z880⟩⟩,⟨⟨(R u7 Z295 7),(R u70 Z1100 70),(R u70 Z1949 70),(R u128 (R u120 Z2896 120) 128)⟩,⟨(R Z521 u67 67),(R Z1318 u122 122),Z2214,Z3505⟩,⟨(R u7 Z704 7),Z1487,(R u128 (R u112 Z2464 112) 128),Z4057⟩,⟨Z916,Z1749,Z2676,Z916⟩⟩,⟨⟨(R u65 Z402 65),(R u71 Z1146 71),(R u71 Z2000 71),(R u121 Z3039 121)⟩,⟨Z576,Z1360,(R u112 Z2267 112),Z3661⟩,⟨(R (R Z786 u72 72) u96 96),(R u63 Z1550 63),(R u57 Z2505 57),Z4085⟩,⟨(R Z949 u67 67),Z1786,(R (R Z2722 u61 61) u181 181),(R Z949 u67 67)⟩⟩,⟨⟨Z450,(R u57 Z1225 57),(R u57 Z2076 57),Z3320⟩,⟨Z618,Z1389,Z2329,Z3824⟩,⟨Z845,(R u65 Z1676 65),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4118⟩,⟨Z1002,Z1846,(R u62 Z2761 62),Z1002⟩⟩⟩,⟨⟨⟨Z161,(R u6 Z1065 6),(R u6 Z1912 6),(R u63 Z2824 63)⟩,⟨(R Z495 u3 3),Z1280,(R (R Z2167 u105 105) u122 122),Z3415⟩,⟨(R u70 Z676 70),Z1457,(R u63 Z2399 63),Z4037⟩,⟨Z889,Z1727,(R (R (R Z2619 u52 52) u59 59) u179 179),Z889⟩⟩,⟨⟨(R u71 Z313 71),(R u7 Z1116 7),Z1958,(R u128 (R u120 Z2902 120) 128)⟩,⟨Z529,Z1322,(R Z2219 u105 105),Z3545⟩,⟨(R u71 Z720 71),(R u62 Z1499 62),(R u112 Z2474 112),Z4065⟩,⟨Z926,Z1760,Z2683,Z926⟩⟩,⟨⟨(R Z417 u105 105),(R u71 Z1153 71),Z2005,(R u62 Z3178 62)⟩,⟨Z580,Z1369,(R (R Z2297 u61 61) u173 173),Z3689⟩,⟨(R u1 Z800 1),Z1571,(R u121 Z2522 121),(R (R Z4093 u32 32) u96 96)⟩,⟨Z959,(R Z1798 u67 67),Z2738,Z959⟩⟩,⟨⟨Z457,(R u57 Z1232 57),(R u57 Z2083 57),Z3328⟩,⟨(R Z627 u69 69),Z1403,(R u62 Z2346 62),Z4015⟩,⟨Z856,(R Z1687 u105 105),Z2570,Z4147⟩,⟨(R Z1025 u5 5),Z1851,(R Z2776 u56 56),(R Z1025 u5 5)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u6 Z1076 6),(R u6 Z1920 6),(R u120 Z2836 120)⟩,⟨Z504,(R (R Z1293 u58 58) u154 154),Z2181,Z3441⟩,⟨Z686,Z1468,(R u112 Z2410 112),Z4043⟩,⟨(R Z896 u66 66),Z1736,Z2637,(R Z896 u66 66)⟩⟩,⟨⟨(R u1 Z376 1),(R u7 Z1124 7),(R u7 Z1973 7),(R u57 Z2926 57)⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1344 u59 59) u155 155),Z2251,Z3610⟩,⟨(R u71 Z729 71),Z1513,Z2488,Z4071⟩,⟨Z933,Z1773,(R u120 Z2692 120),Z933⟩⟩,⟨⟨Z431,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u120 (R u112 Z2045 112) 120),(R u63 Z3231 63)⟩,⟨(R Z601 u5 5),Z1373,Z2311,Z3746⟩,⟨(R u1 Z809 1),(R (R Z1584 u96 96) u127 127),(R u121 Z2529 121),Z4102⟩,⟨(R (R Z977 u52 52) u148 148),(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2748 u125 125),(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨Z466,(R u121 Z1249 121),Z2126,Z3373⟩,⟨(R u6 Z641 6),(R (R Z1423 u96 96) u124 124),(R u112 Z2357 112),(R (R Z4019 u32 32) u96 96)⟩,⟨(R Z866 u2 2),Z1704,Z2583,(R Z866 u2 2)⟩,⟨Z1035,Z1880,Z2785,Z1035⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1045,Z1889,Z2806⟩,⟨Z477,(R u121 Z1258 121),(R (R Z2142 u58 58) u170 170),Z3382⟩,⟨(R u6 Z653 6),Z1430,(R u112 Z2368 112),Z4026⟩,⟨Z875,(R Z1716 u2 2),(R Z2592 u122 122),Z875⟩⟩,⟨⟨(R u70 Z278 70),(R u70 Z1093 70),(R u70 Z1940 70),(R u128 (R u120 Z2887 120) 128)⟩,⟨Z513,Z1309,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3488⟩,⟨(R u7 Z700 7),(R Z1480 u125 125),Z2421,Z4052⟩,⟨Z905,(R Z1745 u66 66),Z2645,Z905⟩⟩,⟨⟨(R u1 Z386 1),(R u71 Z1139 71),(R u71 Z1991 71),(R u121 Z2938 121)⟩,⟨Z563,Z1355,(R u112 Z2260 112),Z3641⟩,⟨Z766,Z1534,(R u57 Z2499 57),Z4080⟩,⟨(R Z945 u67 67),Z1780,Z2707,(R Z945 u67 67)⟩⟩,⟨⟨(R Z442 u2 2),Z1216,(R u57 Z2070 57),Z3317⟩,⟨Z612,Z1383,(R Z2326 u125 125),Z3817⟩,⟨(R u65 Z830 65),(R u1 Z1653 1),Z2547,Z4113⟩,⟨Z999,Z1832,(R u62 Z2758 62),Z999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1055 u69 69),(R Z1900 u69 69),(R u63 Z2820 63)⟩,⟨Z484,Z1274,(R (R Z2164 u105 105) u122 122),Z3388⟩,⟨(R u70 Z668 70),(R (R Z1452 u61 61) u157 157),Z2395,Z4034⟩,⟨Z882,Z1722,(R (R (R Z2615 u52 52) u59 59) u179 179),Z882⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u70 Z1102 70),(R u70 Z1950 70),(R u120 Z2898 120)⟩,⟨(R Z522 u67 67),(R Z1319 u122 122),Z2215,Z3517⟩,⟨(R u7 Z706 7),(R u62 Z1488 62),(R u128 (R u112 Z2467 112) 128),Z4058⟩,⟨(R Z919 u3 3),Z1751,Z2677,(R Z919 u3 3)⟩⟩,⟨⟨(R u65 Z405 65),(R u71 Z1148 71),(R u71 Z2002 71),(R u121 Z3040 121)⟩,⟨Z577,Z1365,(R Z2273 u124 124),Z3663⟩,⟨Z792,(R u63 Z1552 63),(R u57 Z2506 57),(R (R Z4090 u32 32) u96 96)⟩,⟨(R Z950 u67 67),Z1789,(R (R Z2724 u61 61) u181 181),(R Z950 u67 67)⟩⟩,⟨⟨Z451,(R u57 Z1226 57),(R u57 Z2078 57),Z3321⟩,⟨Z619,(R u60 Z1390 60),(R u62 Z2335 62),Z3854⟩,⟨Z847,(R u65 Z1679 65),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4125⟩,⟨Z1003,Z1848,(R u62 Z2762 62),Z1003⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u6 Z1067 6),(R u6 Z1914 6),(R Z2829 u56 56)⟩,⟨(R Z496 u3 3),Z1286,(R (R Z2168 u105 105) u122 122),Z3417⟩,⟨(R u70 Z677 70),Z1459,(R u63 Z2401 63),Z4038⟩,⟨(R Z892 u66 66),Z1730,(R (R Z2620 u59 59) u179 179),(R Z892 u66 66)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u7 Z1118 7),(R u7 Z1965 7),(R u128 (R u120 Z2903 120) 128)⟩,⟨Z535,Z1333,(R Z2220 u105 105),Z3546⟩,⟨(R u71 Z723 71),(R u62 Z1500 62),(R u128 (R u112 Z2475 112) 128),Z4066⟩,⟨Z928,Z1763,(R u120 Z2685 120),Z928⟩⟩,⟨⟨Z421,(R u71 Z1155 71),(R (R (R Z2035 u8 8) u48 48) u56 56),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z590,Z1370,(R (R Z2299 u61 61) u173 173),Z3690⟩,⟨(R u1 Z802 1),Z1572,(R u121 Z2523 121),(R (R Z4095 u32 32) u96 96)⟩,⟨(R (R Z973 u52 52) u148 148),Z1799,Z2742,(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨Z459,(R u57 Z1234 57),Z2117,Z3351⟩,⟨(R Z628 u69 69),Z1404,(R u62 Z2348 62),Z4016⟩,⟨Z858,Z1693,Z2573,Z4148⟩,⟨(R Z1027 u5 5),Z1852,(R u120 Z2780 120),(R Z1027 u5 5)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u6 Z1077 6),(R u6 Z1923 6),(R u120 Z2838 120)⟩,⟨Z506,(R (R Z1294 u58 58) u154 154),Z2185,Z3443⟩,⟨(R u7 Z691 7),(R Z1476 u125 125),(R u112 Z2412 112),Z4048⟩,⟨(R Z897 u66 66),(R Z1741 u66 66),Z2641,(R Z897 u66 66)⟩⟩,⟨⟨(R u1 Z377 1),(R u7 Z1126 7),(R u7 Z1974 7),(R u57 Z2927 57)⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1345 u59 59) u155 155),Z2253,Z3611⟩,⟨(R u71 Z730 71),(R (R Z1529 u96 96) u126 126),(R u57 Z2490 57),Z4072⟩,⟨Z935,Z1774,(R Z2697 u124 124),Z935⟩⟩,⟨⟨Z433,(R u120 Z1193 120),(R u112 Z2048 112),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z602 u5 5),Z1374,Z2317,Z3749⟩,⟨(R u1 Z811 1),(R (R Z1585 u96 96) u127 127),(R u121 Z2531 121),Z4103⟩,⟨Z981,(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2750 u125 125),Z981⟩⟩,⟨⟨(R Z468 u66 66),(R u121 Z1251 121),Z2135,Z3375⟩,⟨(R u6 Z642 6),(R (R Z1424 u96 96) u124 124),(R u112 Z2359 112),Z4020⟩,⟨(R Z868 u2 2),Z1705,Z2586,(R Z868 u2 2)⟩,⟨Z1037,Z1881,Z2786,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1048,Z1890,(R u63 Z2817 63)⟩,⟨Z478,(R u121 Z1260 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3384⟩,⟨(R u70 Z661 70),Z1434,(R Z2380 u126 126),Z4027⟩,⟨Z876,(R Z1718 u2 2),(R Z2593 u122 122),Z876⟩⟩,⟨⟨(R u70 Z279 70),(R u70 Z1095 70),(R u70 Z1941 70),(R u128 (R u120 Z2890 120) 128)⟩,⟨Z516,Z1312,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491⟩,⟨(R u7 Z701 7),Z1481,(R Z2434 u127 127),Z4053⟩,⟨Z907,Z1746,Z2646,Z907⟩⟩,⟨⟨(R u65 Z396 65),(R u71 Z1142 71),(R u71 Z1997 71),(R u121 Z2943 121)⟩,⟨Z574,Z1357,(R u112 Z2262 112),Z3642⟩,⟨(R u112 Z772 112),(R u63 Z1547 63),(R u57 Z2502 57),Z4083⟩,⟨(R Z947 u67 67),Z1783,Z2713,(R Z947 u67 67)⟩⟩,⟨⟨(R Z443 u2 2),(R u57 Z1220 57),(R u57 Z2072 57),Z3318⟩,⟨Z613,(R u60 Z1384 60),(R (R Z2327 u105 105) u125 125),Z3818⟩,⟨(R u65 Z834 65),(R u65 Z1670 65),Z2548,Z4116⟩,⟨Z1000,Z1839,Z2759,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1057,(R Z1901 u69 69),(R u63 Z2821 63)⟩,⟨Z490,Z1275,(R Z2165 u105 105),Z3390⟩,⟨(R u70 Z670 70),(R (R Z1453 u61 61) u157 157),(R u63 Z2396 63),(R (R Z4035 u32 32) u96 96)⟩,⟨Z884,Z1724,(R (R (R Z2616 u52 52) u59 59) u179 179),Z884⟩⟩,⟨⟨(R u71 Z311 71),(R u70 Z1103 70),(R u70 Z1951 70),(R u128 (R u120 Z2899 120) 128)⟩,⟨(R Z526 u67 67),(R Z1320 u122 122),(R Z2217 u105 105),Z3519⟩,⟨(R u71 Z714 71),(R u62 Z1490 62),(R u128 (R u112 Z2469 112) 128),Z4063⟩,⟨(R Z924 u3 3),Z1752,(R u120 Z2679 120),(R Z924 u3 3)⟩⟩,⟨⟨(R u65 Z408 65),(R u71 Z1150 71),(R u71 Z2003 71),(R u121 Z3041 121)⟩,⟨Z578,Z1366,Z2276,Z3668⟩,⟨(R u1 Z795 1),(R u63 Z1553 63),(R u121 Z2516 121),(R (R Z4091 u32 32) u96 96)⟩,⟨Z951,(R Z1794 u67 67),(R (R Z2726 u61 61) u181 181),Z951⟩⟩,⟨⟨Z453,(R u57 Z1229 57),(R u57 Z2080 57),Z3323⟩,⟨Z622,(R u60 Z1391 60),(R u62 Z2337 62),Z3866⟩,⟨Z849,(R u65 Z1682 65),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4126⟩,⟨Z1004,Z1849,(R u62 Z2770 62),Z1004⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u6 Z1069 6),(R u6 Z1915 6),(R u120 Z2833 120)⟩,⟨Z501,(R (R Z1291 u58 58) u154 154),(R Z2169 u122 122),Z3425⟩,⟨(R u70 Z679 70),Z1460,(R Z2404 u48 48),Z4041⟩,⟨(R Z894 u66 66),Z1731,Z2625,(R Z894 u66 66)⟩⟩,⟨⟨(R u1 Z370 1),(R u7 Z1120 7),(R u7 Z1967 7),(R u120 Z2904 120)⟩,⟨(R (R Z550 u44 44) u140 140),Z1334,(R Z2222 u105 105),Z3550⟩,⟨(R u71 Z726 71),(R Z1502 u32 32),(R u128 (R u112 Z2480 112) 128),Z4067⟩,⟨Z929,(R Z1768 u3 3),(R u120 Z2686 120),Z929⟩⟩,⟨⟨Z424,(R u71 Z1156 71),Z2038,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z596,Z1371,(R (R Z2301 u61 61) u173 173),Z3696⟩,⟨(R u1 Z804 1),(R (R Z1582 u96 96) u127 127),(R u121 Z2525 121),(R (R Z4096 u32 32) u96 96)⟩,⟨(R (R Z975 u52 52) u148 148),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2745,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨Z460,(R u57 Z1235 57),Z2122,Z3352⟩,⟨(R Z630 u69 69),Z1409,(R Z2351 u48 48),Z4017⟩,⟨Z860,Z1695,Z2577,Z4153⟩,⟨Z1032,(R Z1874 u5 5),(R u120 Z2782 120),Z1032⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u70 Z1086 70),(R u6 Z1924 6),(R u120 Z2839 120)⟩,⟨Z507,(R (R Z1295 u58 58) u154 154),Z2188,Z3446⟩,⟨(R u7 Z694 7),(R Z1477 u125 125),(R u112 Z2413 112),Z4049⟩,⟨Z898,(R Z1742 u66 66),Z2642,Z898⟩⟩,⟨⟨(R u1 Z379 1),(R u7 Z1127 7),(R u7 Z1976 7),(R u57 Z2928 57)⟩,⟨Z554,(R (R Z1346 u59 59) u155 155),(R u112 Z2254 112),Z3613⟩,⟨(R u71 Z732 71),(R (R Z1530 u96 96) u126 126),(R u57 Z2493 57),(R (R Z4077 u32 32) u96 96)⟩,⟨Z937,Z1775,Z2700,Z937⟩⟩,⟨⟨Z434,(R u120 Z1196 120),(R u120 (R u112 Z2051 112) 120),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z607,Z1375,(R (R Z2323 u105 105) u125 125),Z3754⟩,⟨(R u65 Z821 65),Z1640,(R u121 Z2532 121),Z4106⟩,⟨Z986,Z1826,(R Z2751 u125 125),Z986⟩⟩,⟨⟨(R Z469 u66 66),(R u121 Z1252 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3376⟩,⟨(R u6 Z648 6),(R (R Z1426 u96 96) u124 124),Z2360,Z4021⟩,⟨(R Z870 u2 2),Z1707,(R Z2588 u122 122),(R Z870 u2 2)⟩,⟨Z1039,Z1883,(R u120 Z2791 120),Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1051 u69 69),Z1892,Z2818⟩,⟨Z480,(R u121 Z1261 121),Z2158,Z3385⟩,⟨(R u70 Z664 70),(R (R Z1450 u61 61) u157 157),Z2382,Z4032⟩,⟨Z878,Z1720,Z2594,Z878⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u70 Z1097 70),(R u70 Z1944 70),(R u120 Z2892 120)⟩,⟨Z519,(R Z1317 u122 122),(R (R Z2196 u59 59) u171 171),Z3501⟩,⟨(R u7 Z703 7),Z1486,(R u112 Z2463 112),Z4056⟩,⟨Z913,Z1748,(R u120 Z2674 120),Z913⟩⟩,⟨⟨(R u65 Z399 65),(R u71 Z1144 71),(R u71 Z1999 71),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨Z575,Z1358,Z2264,Z3644⟩,⟨(R u112 Z778 112),(R u63 Z1549 63),(R u57 Z2503 57),Z4084⟩,⟨(R Z948 u67 67),Z1784,(R (R Z2721 u61 61) u181 181),(R Z948 u67 67)⟩⟩,⟨⟨Z448,(R u57 Z1223 57),(R u57 Z2074 57),Z3319⟩,⟨Z616,(R u60 Z1385 60),(R (R Z2328 u105 105) u125 125),Z3823⟩,⟨Z840,(R u65 Z1673 65),Z2551,Z4117⟩,⟨Z1001,Z1841,Z2760,Z1001⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u6 Z1063 6),Z1905,(R u63 Z2823 63)⟩,⟨Z493,Z1277,(R (R Z2166 u105 105) u122 122),Z3412⟩,⟨(R u70 Z673 70),(R (R Z1454 u61 61) u157 157),(R u63 Z2398 63),Z4036⟩,⟨Z886,Z1725,(R (R (R Z2618 u52 52) u59 59) u179 179),Z886⟩⟩,⟨⟨(R u71 Z312 71),Z1105,Z1952,(R u128 (R u120 Z2900 120) 128)⟩,⟨Z527,(R Z1321 u122 122),(R Z2218 u105 105),Z3524⟩,⟨(R u71 Z717 71),(R u62 Z1491 62),(R u128 (R u112 Z2473 112) 128),(R (R Z4064 u32 32) u96 96)⟩,⟨Z925,Z1754,(R u120 Z2680 120),Z925⟩⟩,⟨⟨(R u65 Z411 65),(R u71 Z1152 71),(R u71 Z2004 71),(R (R Z3050 u124 124) u127 127)⟩,⟨Z579,Z1368,Z2283,Z3670⟩,⟨(R u1 Z798 1),(R Z1555 u32 32),(R u121 Z2519 121),(R (R Z4092 u32 32) u96 96)⟩,⟨Z954,(R Z1795 u67 67),Z2736,Z954⟩⟩,⟨⟨Z454,(R u57 Z1231 57),(R u57 Z2081 57),Z3325⟩,⟨Z625,(R u60 Z1395 60),(R u62 Z2339 62),Z3868⟩,⟨Z854,(R u65 Z1685 65),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4127⟩,⟨Z1019,Z1850,(R u62 Z2771 62),Z1019⟩⟩⟩,⟨⟨⟨Z187,(R u6 Z1074 6),(R u6 Z1918 6),(R u120 Z2835 120)⟩,⟨Z503,(R (R Z1292 u58 58) u154 154),Z2170,Z3427⟩,⟨Z682,Z1462,(R u112 Z2409 112),Z4042⟩,⟨(R Z895 u66 66),Z1733,Z2632,(R Z895 u66 66)⟩⟩,⟨⟨(R u1 Z373 1),(R u7 Z1122 7),(R u7 Z1968 7),(R u120 Z2908 120)⟩,⟨(R (R Z551 u44 44) u140 140),Z1339,(R u112 Z2250 112),Z3602⟩,⟨(R u71 Z727 71),Z1512,(R u112 Z2483 112),Z4070⟩,⟨Z931,(R Z1772 u3 3),Z2689,Z931⟩⟩,⟨⟨Z425,Z1158,(R u120 Z2043 120),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z599,Z1372,(R (R Z2302 u61 61) u173 173),Z3742⟩,⟨(R u1 Z806 1),(R (R Z1583 u96 96) u127 127),(R u121 Z2528 121),(R (R Z4097 u32 32) u96 96)⟩,⟨(R (R Z976 u52 52) u148 148),(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2747 u125 125),(R (R Z976 u52 52) u148 148)⟩⟩,⟨⟨Z463,(R u121 Z1246 121),Z2124,Z3372⟩,⟨Z633,Z1415,(R u112 Z2356 112),Z4018⟩,⟨Z863,Z1701,Z2579,Z863⟩,⟨Z1034,(R Z1875 u5 5),(R u120 Z2783 120),Z1034⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u70 Z1089 70),(R u6 Z1925 6),Z2844⟩,⟨Z510,Z1306,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3469⟩,⟨(R u7 Z695 7),(R Z1478 u125 125),(R u112 Z2415 112),(R (R Z4050 u32 32) u96 96)⟩,⟨Z900,(R Z1743 u66 66),Z2643,Z900⟩⟩,⟨⟨(R u1 Z382 1),(R u7 Z1129 7),(R u7 Z1977 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z556,(R (R Z1347 u59 59) u155 155),(R u112 Z2256 112),Z3633⟩,⟨Z735,(R (R Z1531 u96 96) u126 126),(R u57 Z2496 57),Z4078⟩,⟨Z939,Z1777,Z2704,Z939⟩⟩,⟨⟨Z437,(R u120 Z1202 120),(R u120 (R u112 Z2054 112) 120),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z609,Z1378,(R Z2324 u105 105),Z3756⟩,⟨(R u65 Z824 65),(R u1 Z1647 1),Z2537,Z4107⟩,⟨Z992,Z1828,(R Z2752 u125 125),Z992⟩⟩,⟨⟨(R Z472 u66 66),(R u121 Z1255 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3378⟩,⟨(R u6 Z650 6),(R (R Z1427 u96 96) u124 124),Z2362,Z4022⟩,⟨Z872,Z1710,(R Z2589 u122 122),Z872⟩,⟨Z1041,Z1884,(R u120 Z2792 120),Z1041⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2429189 ok2429189)
